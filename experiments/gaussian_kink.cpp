// Endpoint transport of Lebesgue measure under a scalar two-speed inclusion.
// On a time slice the two velocities are constant. Uniform segments map to
// uniform segments or atoms. Bulk translation is lazy to avoid quadratic work.
#include <algorithm>
#include <cmath>
#include <deque>
#include <vector>

struct Segment { double lo, hi, mass; };
struct Side {
    double offset=0.;
    std::deque<Segment> pieces;
    void prepend(double lo, double hi, double mass) {
        if (mass>0.) pieces.push_front({lo-offset,hi-offset,mass});
    }
    void append(double lo, double hi, double mass) {
        if (mass>0.) pieces.push_back({lo-offset,hi-offset,mass});
    }
    double abs_moment(int sign) const {
        long double ans=0.;
        for (const auto& s: pieces) ans += s.mass*(offset+0.5*(s.hi+s.lo));
        return sign*double(ans);
    }
};

struct Transport {
    Side minus, plus;
    double atom=0.;
    int ambiguous=0;
    explicit Transport(double bound) {
        minus.append(-bound,0.,bound);
        plus.append(0.,bound,bound);
    }
    void advance(double left, double right, int choice) {
        minus.offset += left;
        plus.offset += right;
        if (atom>0.) {
            if (left<0. && right>0.) {
                ++ambiguous;
                if (choice<0) { minus.append(left,left,atom); atom=0.; }
                if (choice>0) { plus.prepend(right,right,atom); atom=0.; }
            } else if (left>=0. && right>0.) {
                plus.prepend(right,right,atom); atom=0.;
            } else if (right<=0. && left<0.) {
                minus.append(left,left,atom); atom=0.;
            }
        }
        while (left>0. && !minus.pieces.empty()) {
            auto &s=minus.pieces.back();
            double hi=s.hi+minus.offset, lo=s.lo+minus.offset;
            if (hi<=0.) break;
            double mass=s.mass;
            if (lo<0.) {
                mass*=hi/(hi-lo);
                s.mass-=mass; s.hi=-minus.offset; lo=0.;
            } else minus.pieces.pop_back();
            if (right>0.) plus.prepend((lo/left)*right,(hi/left)*right,mass);
            else atom+=mass;
        }
        while (right<0. && !plus.pieces.empty()) {
            auto &s=plus.pieces.front();
            double hi=s.hi+plus.offset, lo=s.lo+plus.offset;
            if (lo>=0.) break;
            double mass=s.mass;
            if (hi>0.) {
                mass*= -lo/(hi-lo);
                s.mass-=mass; s.lo=-plus.offset; hi=0.;
            } else plus.pieces.pop_front();
            if (left<0.) minus.append((lo/right)*left,(hi/right)*left,mass);
            else atom+=mass;
        }
    }
    double moment() const { return minus.abs_moment(-1)+plus.abs_moment(1); }
};

// An exponential polynomial factored by its slowest exponential has
// one fewer exponential in its derivative. Recursing isolates all
// monotonicity intervals, including pairs of zeros inside one time slice.
std::vector<double> roots(const double* lam,const double* a,int n,double end) {
    while(n>0 && *a==0.) { ++lam; ++a; --n; }
    if(n<=1) return {};
    std::vector<double> d(n-1);
    for(int k=1;k<n;k++) d[k-1]=-a[k]*(lam[k]-lam[0]);
    std::vector<double> cuts=roots(lam+1,d.data(),n-1,end);
    cuts.push_back(end);
    auto value=[&](double t) {
        double y=a[0];
        for(int i=1;i<n;i++) y+=a[i]*std::exp(-(lam[i]-lam[0])*t);
        return y;
    };
    std::vector<double> found;
    double lo=0., ylo=value(lo);
    for(double hi: cuts) {
        double yhi=value(hi);
        if(yhi==0. && hi<end) found.push_back(hi);
        else if((ylo<0 && yhi>0)||(ylo>0 && yhi<0)) {
            double l=lo,h=hi;
            for(int k=0;k<55;k++) {
                double mid=l+(h-l)/2;
                if((value(mid)>0.)==(ylo>0.)) l=mid; else h=mid;
            }
            found.push_back(l+(h-l)/2);
        }
        lo=hi; ylo=yhi;
    }
    return found;
}

struct Forcing {
    int modes;
    const double *lambda, *coeff;
    double sum(const double *basis) const {
        double v=0.;
        for (int i=0;i<modes;i++) v+=coeff[i]*basis[i];
        return v;
    }
    double integral(double t,double h) const {
        double v=0.;
        for(int i=0;i<modes;i++)
            v+=coeff[i]*std::exp(-lambda[i]*t)*(-std::expm1(-lambda[i]*h))/lambda[i];
        return v;
    }

};

// Velocities at z<0,z>0 are exponential sums. Split a step at bracketed
// velocity zeros, found recursively, before applying the mean displacement on each side.
// v0 and v1 are indexed by case and mode. The integrated basis is [step, mode].
extern "C" void endpoint_defect(int count,int modes,int steps,const double* lambda,
    const double* time,const double* integrated,const double* v0,
    const double* v1,int choice,double* out,int* ambiguities) {
    for(int c=0;c<count;c++) {
        Forcing u{modes,lambda,v0+c*modes},v{modes,lambda,v1+c*modes};
        double bound=0.;
        for(int k=0;k<modes;k++) bound+=std::max(std::abs(u.coeff[k]),std::abs(v.coeff[k]))/lambda[k];
        Transport pos(bound),neg(bound);
        double self=0.;
        auto breaks=roots(lambda,u.coeff,modes,time[steps]);
        auto other=roots(lambda,v.coeff,modes,time[steps]);
        breaks.insert(breaks.end(),other.begin(),other.end());
        std::sort(breaks.begin(),breaks.end());
        // Merge roots indistinguishable at binary64 precision.
        breaks.erase(std::unique(breaks.begin(),breaks.end(),[](double x,double y) {
            return std::abs(x-y)<=1.e-12*(1.+std::abs(x));
        }),breaks.end());
        size_t next=0;
        auto update=[&](double l,double r) {
            self+=r-l;
            pos.advance(l,r,choice);
            neg.advance(-l,-r,choice);
        };
        for(int j=0;j<steps;j++) {
            if(next==breaks.size() || breaks[next]>=time[j+1])
                update(u.sum(integrated+j*modes),v.sum(integrated+j*modes));
            else {
                double t=time[j];
                while(next<breaks.size() && breaks[next]<time[j+1]) {
                    double e=breaks[next++];
                    if(e>t) update(u.integral(t,e-t),v.integral(t,e-t));
                    t=std::max(t,e);
                }
                update(u.integral(t,time[j+1]-t),v.integral(t,time[j+1]-t));
            }
        }
        out[c]=bound*self-.5*(pos.moment()-neg.moment());
        ambiguities[c]=pos.ambiguous+neg.ambiguous;
    }
}
