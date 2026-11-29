// Frozen gates partition the plane into at most 2N initial sectors.
// A common 3x3 map T advances every neuron in a sector, exactly for Heun.
#include <algorithm>
#include <array>
#include <cmath>
#include <vector>

using V = std::array<double,3>;
using M = std::array<V,3>;
constexpr M identity{{{1,0,0},{0,1,0},{0,0,1}}};
static double form(const V &left, const M &mom, const V &right) {
    double value=0;
    for (int i=0;i<3;++i)
        for (int j=0;j<3;++j) value+=left[i]*mom[i][j]*right[j];
    return value;
}
struct Sector {
    std::vector<int> active;
    std::vector<int> members;
    M gram{}, popx{}, popy{};
    M transform=identity, trial{}, deriv{};
};
static std::vector<Sector> sectors(int n, int m, const double *init, const double *x) {
    std::vector<int> lookup(1<<n,-1);
    std::vector<Sector> groups;
    for (int j=0;j<m;++j) {
        const double *v=init+3*j;
        int mask=0;
        for(int i=0;i<n;++i) mask |= int(v[1]*x[2*i]+v[2]*x[2*i+1]>0)<<i;
        if(lookup[mask]<0) {
            lookup[mask]=int(groups.size());
            groups.emplace_back();
            for(int i=0;i<n;++i) if(mask&(1<<i)) groups.back().active.push_back(i);
        }
        auto &s=groups[lookup[mask]];
        s.members.push_back(j);
        const double r=std::hypot(v[1],v[2]);
        const double nx=r==0?0:v[1]/r, ny=r==0?0:v[2]/r;
        for(int p=0;p<3;++p) for(int q=0;q<3;++q) {
            const double moment=v[p]*v[q];
            s.gram[p][q]+=moment;
            s.popx[p][q]+=nx*moment;
            s.popy[p][q]+=ny*moment;
        }
    }
    return groups;
}
static void solve(int n,int m,const double *init,const double *x,
                              double tau,double step,int maxsteps,double tol,
                              double *output, double *shells) {
    auto groups=sectors(n,m,init,x);
    std::vector<double> resid(n);
    const double scale=std::sqrt(double(m));
    double rms=0, initial_x=0;
    int updates=0;
    for(;updates<=maxsteps;++updates) {
        for(int stage=0;stage<2;++stage) {
            for(int i=0;i<n;++i) resid[i]=1+x[2*i];
            for(const auto &s:groups) {
                const auto &t=stage?s.trial:s.transform;
                const double ax=form(t[0],s.gram,t[1])/scale;
                const double ay=form(t[0],s.gram,t[2])/scale;
                for(int i:s.active) resid[i]-=ax*x[2*i]+ay*x[2*i+1];
            }
            if(stage==0) {
                double ss=0;
                for(double r:resid) ss+=r*r;
                rms=std::sqrt(ss/n);
                if(updates==0) for(double r:resid) initial_x+=r/n;
                if(rms<=tol || updates==maxsteps) break;
            }
            for(auto &s:groups) {
                double gx=0,gy=0;
                for(int i:s.active) {
                    gx+=x[2*i]*resid[i]/(n*scale);
                    gy+=x[2*i+1]*resid[i]/(n*scale);
                }
                const auto &t=stage?s.trial:s.transform;
                for(int k=0;k<3;++k) {
                    const V dv{gx*t[1][k]+gy*t[2][k],tau*gx*t[0][k],tau*gy*t[0][k]};
                    for(int p=0;p<3;++p) {
                        if(stage==0) {
                            s.deriv[p][k]=dv[p];
                            s.trial[p][k]=t[p][k]+step*dv[p];
                        } else s.transform[p][k]+=step*(dv[p]+s.deriv[p][k])/2;
                    }
                }
            }
        }
        if(rms<=tol || updates==maxsteps) break;
    }
    double pop=0, live_pop=0;
    for(const auto &s:groups) {
        const auto &t=s.transform;
        pop+=form(t[0],s.popx,t[1])+form(t[0],s.popy,t[2]);
        for (int j:s.members) {
            V v{};
            for(int p=0;p<3;++p)
                for(int k=0;k<3;++k) v[p]+=t[p][k]*init[3*j+k];
            const double final_norm=std::hypot(v[1],v[2]);
            live_pop+=v[0]*final_norm;
            if(shells) {
                const double wx=init[3*j+1], wy=init[3*j+2], radius=std::hypot(wx,wy);
                // [0, 2^-8), [2^-8, 2^-7), ..., [1/2,1), [1,infinity).
                int exponent=0;
                std::frexp(radius,&exponent);
                int bin=radius==0 ? 0 : std::clamp(exponent+8,0,9);
                const double projection=radius==0 ? 0 : (wx*v[1]+wy*v[2])/radius;
                shells[bin]+=v[0]*(final_norm-projection)/(std::acos(-1.)*scale);
            }
        }
    }
    output[0]=initial_x;
    output[1]=pop/(std::acos(-1.)*scale);
    output[2]=rms;
    output[3]=updates;
    output[4]=live_pop/(std::acos(-1.)*scale);
}

extern "C" void simulate_frozen(int n,int m,const double *init,const double *x,
                                double tau,double step,int maxsteps,double tol,double *output) {
    solve(n,m,init,x,tau,step,maxsteps,tol,output,nullptr);
}
extern "C" void simulate_frozen_shells(int n,int m,const double *init,const double *x,
                                double tau,double step,int maxsteps,double tol,double *output,
                                double *shells) {
    std::fill(shells,shells+10,0.);
    solve(n,m,init,x,tau,step,maxsteps,tol,output,shells);
}
