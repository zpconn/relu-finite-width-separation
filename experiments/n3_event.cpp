// Empirical N=3 network: exact constant-drive particle flow and coupled midpoint stepping.
#include "nonlinear_particles.cpp"
#include <array>
#include <cstdint>
#include <utility>

namespace { namespace n3 {
using V=std::array<long double,3>;
using M=std::array<V,3>;
using Point=State<double>;
const M id{{{1,0,0},{0,1,0},{0,0,1}}};
struct Metrics {
    std::uint64_t arrivals=0,releases=0,origin_hits=0,origin_releases=0,repelling=0;
    double contact=0,origin_time=0,min_second=1e100;
};
struct Tag {unsigned char visited=0; bool origin=false;};

// At the origin the Clarke velocity set is the convex hull of the six sector
// velocities. For three equiangular nodes it contains zero iff the three drive
// weights share a weak sign or one is zero (each single-on sector exists).
int origin_piece(Point& p,const double* x,const double* v,double eps,double tau,double t,
                 int release,Metrics* stats,Tag* tag) {
    if(tag) {tag->visited=7;tag->origin=true;}
    const bool can_stick=(v[0]*v[1]*v[2]==0) ||
        (v[0]>=0 && v[1]>=0 && v[2]>=0) || (v[0]<=0 && v[1]<=0 && v[2]<=0);
    p.x=p.y=0; p.face=-2;
    if(p.a==0 || (can_stick && release==0)) {if(stats)stats->origin_time+=t;return 0;}
    // A positive maximum of a * sum_i v_i relu(d.x_i) over the unit circle
    // supplies a self-consistent departure ray (interior or admissible face).
    double best=0,dx=0,dy=0; int face=-1;
    const double sign=p.a>0 ? 1. : -1.;
    for(int mask=1;mask<7;++mask) {
        double gx=0,gy=0;
        for(int i=0;i<3;++i) if(mask&(1<<i)) {gx+=v[i]*x[2*i];gy+=v[i]*x[2*i+1];}
        const double mag=std::hypot(gx,gy);if(mag<=best)continue;
        const double ex=sign*gx/mag,ey=sign*gy/mag;
        if(sign_mask(3,x,ex,ey)==mask) {best=mag;dx=ex;dy=ey;face=-1;}
    }
    for(int i=0;i<3;++i) for(double side: {-1.,1.}) {
        const double nx=x[2*i],ny=x[2*i+1],ex=-side*ny,ey=side*nx;
        double gx=0,gy=0;
        for(int j=0;j<3;++j) if(j!=i && ex*x[2*j]+ey*x[2*j+1]>0) {gx+=v[j]*x[2*j];gy+=v[j]*x[2*j+1];}
        const double off=gx*nx+gy*ny,on=off+v[i]*(nx*nx+ny*ny),rad=sign*(gx*ex+gy*ey);
        if(off*on<=0 && rad>best) {best=rad;dx=ex;dy=ey;face=i;}
    }
    if(best==0) {if(!can_stick)return 8;if(stats)stats->origin_time+=t;return 0;}
    const double st=std::sqrt(tau);double sh,cm1;hyperbolic(eps*st*best*t,sh,cm1);
    const double r=std::abs(p.a)*st*sh;p.x=dx*r;p.y=dy*r;p.a+=p.a*cm1;p.face=face;
    if(stats && t>0)++stats->origin_releases;
    return 0;
}

int traced(double eps,double tau,double remaining,const double* grid,const double* v,Point& p,
           int release,Metrics* stats,Tag* tag) {
    using R=double; constexpr int n=3;
    if(p.face==-2) return origin_piece(p,grid,v,eps,tau,remaining,release,stats,tag);
    const R st = std::sqrt(tau), unit = std::numeric_limits<R>::epsilon();
    if (p.face < -1 || p.face >= n) return 5;
    for (int segment=0; remaining>0 && segment<128; ++segment) {
        const R radius = std::hypot(p.x,p.y);
        if (!std::isfinite(radius) || !std::isfinite(p.a)) return 4;
        if (radius==0) return origin_piece(p,grid,v,eps,tau,remaining,release,stats,tag); // Several grid hyperplanes meet at the hidden origin.
        R gx=0, gy=0;
        for (int i=0;i<n;++i) {
            if (i==p.face) continue;
            const R z=p.x*grid[2*i]+p.y*grid[2*i+1];
            if (z==0) {
                if (p.face>=0) return 2;
                p.face=i;
            } else if (z>0) {
                gx+=v[i]*grid[2*i]; gy+=v[i]*grid[2*i+1];
            }
        }
        const int start_face=p.face;
        bool sliding=false;
        if (start_face>=0) {
            const R nx=grid[2*start_face], ny=grid[2*start_face+1];
            const R norm2=nx*nx+ny*ny, z=p.x*nx+p.y*ny;
            if (std::abs(z)>R(256)*unit*radius) return 5;
            p.x-=z*nx/norm2; p.y-=z*ny/norm2;
            const R off=gx*nx+gy*ny;
            const R on=off+v[start_face]*norm2;
            // At a readout turning point, its outgoing sign follows a' = eps w.g.
            const R orient=p.a==0 ? p.x*gx+p.y*gy : p.a;
            if (orient==0) {if(stats)stats->contact+=remaining;return 0;} // stationary for this entire frozen-residual piece
            if(stats && orient*off<0 && orient*on>0) ++stats->repelling;
            if (orient*on>0 && !(release==2 && orient*off<0)) { // includes immediate positive-side release at a repeller
                gx+=v[start_face]*nx; gy+=v[start_face]*ny;
            } else if (!(orient*off<0)) {
                // Both normal velocities point inward (including neutral-sided contact).
                // Equivalent to g*=-off/(on-off). Projection also handles zero self-kick.
                gx-=off*nx/norm2; gy-=off*ny/norm2;
                sliding=true;
            }
        }
        const R magnitude=std::hypot(gx,gy);
        if (magnitude==0) {if(stats && sliding)stats->contact+=remaining;return 0;}
        const R dx=gx/magnitude, dy=gy/magnitude;
        const R u=p.x*dx+p.y*dy, q=st*p.a;
        const R rate=eps*st*magnitude;
        R duration=remaining;
        bool turn=false;
        if (u!=0 && q*u<0 && std::abs(q)<std::abs(u)) {
            const R turning=std::atanh(-q/u)/rate;
            if (turning>0 && turning<=duration) { duration=turning; turn=true; }
        }
        // Displacement along g is monotone until the next readout turning point.
        R du=displacement(u,q,rate*duration);
        if (!std::isfinite(du)) return 4;
        R fraction=1, at_face=0;
        int hit=-1;
        for (int i=0; i<n && du!=0; ++i) {
            if (i==start_face) continue;
            const R nx=grid[2*i], ny=grid[2*i+1];
            const R z=p.x*nx+p.y*ny, direction=dx*nx+dy*ny;
            if (z==0 || direction==0) continue;
            const R offset=-z/direction;
            if ((offset>0)!=(du>0) || std::abs(offset)>std::abs(du)) continue;
            const R f=offset/du;
            if (hit<0 || f<fraction) { hit=i; at_face=offset; fraction=f; }
        }
        if (hit>=0) {
            R lo=0,hi=duration;
            for (int it=0;it<std::numeric_limits<R>::digits+2;++it) {
                const R mid=(lo+hi)/2;
                if (mid==lo || mid==hi) break;
                if (std::abs(displacement(u,q,rate*mid))<std::abs(at_face)) lo=mid;
                else hi=mid;
            }
            duration=(lo+hi)/2; du=at_face; turn=false;
        }
        const R dq=displacement(q,u,rate*duration);
        p.a=turn ? R(0) : p.a+dq/st;
        p.x+=dx*du; p.y+=dy*du;
        if (!std::isfinite(p.a)||!std::isfinite(p.x)||!std::isfinite(p.y)) return 4;
        if(stats && sliding) stats->contact+=duration;
        if(start_face>=0 && !sliding && tag) tag->visited |= (1u<<start_face);
        if(stats && start_face>=0 && !sliding && duration>0) ++stats->releases;
        if(hit>=0 && tag) tag->visited|=(1u<<hit);
        if(hit>=0 && stats) {
            ++stats->arrivals;
            for(int i=0;i<n;++i) if(i!=hit)
                stats->min_second=std::min(stats->min_second,std::abs(p.x*grid[2*i]+p.y*grid[2*i+1]));
        }
        if((hit>=0 && sliding) || std::hypot(p.x,p.y)<=R(256)*unit*(radius+std::abs(du))) {
            if(stats)++stats->origin_hits;
            return origin_piece(p,grid,v,eps,tau,remaining-duration,release,stats,tag);
        }
        p.face=hit>=0 ? hit : (sliding ? start_face : -1);
        if (p.face>=0) {
            const R nx=grid[2*p.face], ny=grid[2*p.face+1];
            // The exact event point lies on the line perpendicular to this normal.
            const R t=(p.y*nx-p.x*ny)/(nx*nx+ny*ny);
            p.x=-t*ny; p.y=t*nx;
        }
        remaining-=duration;
    }
    return remaining>0 ? 3 : 0;
}

struct Group {M cov{};long double margin=2;};
struct Network {std::array<M,8> transforms;std::vector<Point> loose;};
M multiply(const M&a,const M&b) {
    M result{};
    for(int i=0;i<3;++i)for(int j=0;j<3;++j)for(int k=0;k<3;++k)result[i][j]+=a[i][k]*b[k][j];
    return result;
}
struct Simulation {
    const double *half,*grid,*target;
    int m,release;double tau,eps;
    std::array<Group,8> groups{};
    std::vector<unsigned char> indices;
    std::vector<Tag> tags;
    Metrics metrics{};
    V integrated_drive{};long double max_log_growth=0;
    double max_bulk_fraction=0;
    Simulation(const double* a,const double* x,const double* y,int m_,double tau_,int rel):
        half(a),grid(x),target(y),m(m_),release(rel),tau(tau_),eps(1/std::sqrt(double(m))) {}
    void prepare(Network& net,double band) {
        net.transforms.fill(id);
        indices.resize(m/2);
        for(int j=0;j<m/2;++j) {
            const double a=half[3*j],x=half[3*j+1],y=half[3*j+2];
            unsigned mask=0;double margin=1e100;
            for(int i=0;i<3;++i) {
                const double z=x*grid[2*i]+y*grid[2*i+1];mask|=unsigned(z>0)<<i;
                margin=std::min(margin,std::abs(z));
            }
            const double length=std::sqrt(a*a+x*x+y*y);
            if(margin<=band*eps*length) {
                indices[j]=8;net.loose.push_back({a,x,y,-1});net.loose.push_back({-a,x,y,-1});
            } else {
                indices[j]=mask;auto& g=groups[mask];
                g.margin=std::min(g.margin,(long double)(margin/length));
                g.cov[0][0]+=2.L*a*a; g.cov[1][1]+=2.L*x*x;
                g.cov[1][2]+=2.L*x*y;g.cov[2][2]+=2.L*y*y;
            }
        }
        for(auto& g:groups)g.cov[2][1]=g.cov[1][2];
        tags.resize(net.loose.size());
    }
    V deficit(const Network& net) const {
        V f{};
        for(int mask=1;mask<7;++mask){
            const auto& t=net.transforms[mask];const auto& c=groups[mask].cov;
            long double ax=0,ay=0;
            for(int j=0;j<3;++j)for(int k=0;k<3;++k){
                ax+=t[0][j]*c[j][k]*t[1][k]; ay+=t[0][j]*c[j][k]*t[2][k];}
            for(int i=0;i<3;++i)if(mask&(1<<i))f[i]+=ax*grid[2*i]+ay*grid[2*i+1];
        }
        for(const auto& p:net.loose)for(int i=0;i<3;++i)
            f[i]+=(long double)p.a*std::max(0.,p.x*grid[2*i]+p.y*grid[2*i+1]);
        for(int i=0;i<3;++i)f[i]=target[i]-eps*f[i];
        return f;
    }
    int step(const Network& start, Network& end,const V& residual,double dt,bool audit){
        double v[3];for(int i=0;i<3;++i)v[i]=double(residual[i])/3.;
        for(int mask=1;mask<7;++mask){
            const M&t=start.transforms[mask];const Group&g=groups[mask];
            if(g.margin>1) continue;
            long double gx=0,gy=0;
            for(int i=0;i<3;++i)if(mask&(1<<i)){gx+=v[i]*grid[2*i];gy+=v[i]*grid[2*i+1];}
            const long double mag=std::hypot(gx,gy),st=std::sqrt((long double)tau);
            if(mag==0) {end.transforms[mask]=t;continue;}
            const long double dx=gx/mag,dy=gy/mag;long double sh,cm;hyperbolic(dt*eps*st*mag,sh,cm);
            const M update{{{1+cm,sh*dx/st,sh*dy/st},{sh*st*dx,1+cm*dx*dx,cm*dx*dy},
                            {sh*st*dy,cm*dx*dy,1+cm*dy*dy}}};
            long double shift=0,norm=0;
            for(int i=0;i<3;++i)for(int j=0;j<3;++j){
                norm+=t[i][j]*t[i][j];if(i>0)shift+=(t[i][j]-id[i][j])*(t[i][j]-id[i][j]);}
            // Every intermediate hidden row perturbation is bounded, in operator norm,
            // by the initial hidden Frobenius shift plus the monotone hyperbolic increment.
            const long double bound=std::sqrt(shift)+(st*sh+cm)*std::sqrt(norm);
            if(bound+1e-14L>=g.margin)return 7;
            max_bulk_fraction=std::max(max_bulk_fraction,double(bound/g.margin));
            end.transforms[mask]=multiply(update,t);
        }
        if(audit) {
            long double absolute=0;
            for(int i=0;i<3;++i){integrated_drive[i]+=dt*v[i];absolute+=std::abs(v[i]);}
            max_log_growth+=dt*eps*std::max(1.,tau)*absolute;
        }
        std::vector<Map<double>> maps(8);
        const double st=std::sqrt(tau);
        for(size_t j=0;j<start.loose.size();++j){
            Point p=start.loose[j];
            if(p.face!=-1 || !sector_step(3,eps,st,dt,grid,v,maps,p)){
                int rc=traced(eps,tau,dt,grid,v,p,release,audit?&metrics:nullptr,audit?&tags[j]:nullptr);
                if(rc)return rc;
            }
            end.loose[j]=p;
        }
        return 0;
    }
    long double population(const Network& net) const {
        long double pop=0;
        for(int j=0;j<m/2;++j) {
            const unsigned mask=indices[j];if(mask==8)continue;
            const auto& t=net.transforms[mask];
            const double a=half[3*j],x=half[3*j+1],y=half[3*j+2];
            const long double wa=t[0][1]*x+t[0][2]*y,aw=t[0][0]*a;
            const long double bx=t[1][1]*x+t[1][2]*y,by=t[2][1]*x+t[2][2]*y;
            const long double px=t[1][0]*a,py=t[2][0]*a;
            const long double rp=std::sqrt((bx+px)*(bx+px)+(by+py)*(by+py));
            const long double rm=std::sqrt((bx-px)*(bx-px)+(by-py)*(by-py));
            pop+=wa*(rp+rm)+aw*4*(bx*px+by*py)/(rp+rm);
        }
        for(size_t j=0;j<net.loose.size();j+=2) {
            const auto& a=net.loose[j];const auto& b=net.loose[j+1];
            pop+=(long double)a.a*std::hypot(a.x,a.y)+(long double)b.a*std::hypot(b.x,b.y);
        }
        return pop*eps/std::acos(-1.L);
    }
};
} } // namespace n3, anonymous
static int solve(int m,const double* half,const double* grid,const double* target,double tau,
                        double h,double tol,double horizon,double band,int release,double* out,const double* projection,double* audit,int* ids=nullptr,int capacity=0) {
    using namespace n3;
    if(m<2 || m%2 || tau<=0 || h<=0 || tol<0 || horizon<=0 || band<=0 || release<0 || release>2)return 1;
    Simulation sim(half,grid,target,m,tau,release);Network net;sim.prepare(net,band);
    Network temp=net,next=net;
    double time=0,rms=0;int steps=0;V r{};
    while(true){
        r=sim.deficit(net);rms=double(std::sqrt((r[0]*r[0]+r[1]*r[1]+r[2]*r[2])/3));
        if(rms<tol || time>=horizon)break;
        double dt=std::min(h,horizon-time);int rc=sim.step(net,temp,r,dt/2.,false);if(rc)return rc;
        V mid=sim.deficit(temp);rc=sim.step(net,next,mid,dt,true);if(rc)return rc;
        std::swap(net,next);++steps;time+=dt;
    }
    unsigned long multi=0,visited=0;for(const auto& t:sim.tags){visited+=(t.visited!=0);multi+=__builtin_popcount(t.visited)>1;}
    const auto& d=sim.metrics;
    const double result[]={double(sim.population(net)),rms,time,double(steps),double(net.loose.size()),sim.max_bulk_fraction,
                         double(d.arrivals),double(d.releases),double(d.origin_hits),double(d.origin_releases),
                         double(d.repelling),d.contact,d.origin_time,double(visited),double(multi),d.min_second,
                         double(r[0]),double(r[1]),double(r[2])};
    std::copy(std::begin(result),std::end(result),out);
    if(audit) {
        // Per-neuron integral of -(delta q - p delta A) r, subtracting the
        // initial empirical Jacobian evaluated on the SAME integrated drive.
        // Only loose peers can have met two distinct faces, by the bulk certificate.
        const long double pi=std::acos(-1.L);
        long double multi_sum=0,multi_abs=0,origin_sum=0,origin_abs=0;
        long double theta2=0,pair_sum=0,pair_abs=0;size_t loose=0;int pairs=0;
        for(int j=0;j<m/2;++j) {
            const long double aa=half[3*j],wx=half[3*j+1],wy=half[3*j+2];
            theta2+=2*(aa*aa+wx*wx+wy*wy);
            if(sim.indices[j]!=8)continue;
            const long double rad=std::sqrt(wx*wx+wy*wy);
            const bool chosen=__builtin_popcount(sim.tags[loose].visited)>1 || __builtin_popcount(sim.tags[loose+1].visited)>1;
            if(ids && chosen){if(pairs>=capacity)return 9;ids[pairs++]=j;}
            for(int k=0;k<2;++k,++loose){
                const auto tag=sim.tags[loose];const bool multiple=__builtin_popcount(tag.visited)>1;
                if(!multiple && !(ids && chosen))continue;
                const long double a=k==0 ? aa : -aa;const auto& p=net.loose[loose];
                long double initial_q=rad/pi,final_q=std::hypot(p.x,p.y)/pi;
                long double px=0,py=0,force_x=0,force_y=0,readout=0;
                for(int i=0;i<3;++i){
                    long double z=wx*grid[2*i]+wy*grid[2*i+1];
                    final_q-=projection[i]*std::max(0.,p.x*grid[2*i]+p.y*grid[2*i+1]);
                    if(z<=0)continue;
                    initial_q-=projection[i]*z;
                    px+=projection[i]*grid[2*i];py+=projection[i]*grid[2*i+1];
                    force_x+=sim.integrated_drive[i]*grid[2*i];force_y+=sim.integrated_drive[i]*grid[2*i+1];
                    readout+=sim.integrated_drive[i]*z;
                }
                const long double linear=initial_q*readout+tau*a*a*((wx/(pi*rad)-px)*force_x+(wy/(pi*rad)-py)*force_y);
                const long double atom=9*(p.a*final_q-a*initial_q-sim.eps*linear);
                if(multiple){multi_sum+=atom;multi_abs+=std::abs(atom);}
                if(ids && chosen){pair_sum+=atom;pair_abs+=std::abs(atom);}
                if(tag.origin){origin_sum+=atom;origin_abs+=std::abs(atom);}
            }
        }
        // Integrated forcing bounds the parameter norm at the numerical endpoint via
        // each exact hyperbolic slab's operator norm. The path-length bound for
        // exact continuation from the computed endpoint uses squared-loss dissipation.
        audit[0]=double(multi_sum);audit[1]=double(multi_abs);audit[2]=double(origin_sum);audit[3]=double(origin_abs);
        audit[4]=std::sqrt(double(theta2))*std::exp(sim.max_log_growth);
        if(ids){audit[5]=double(pair_sum);audit[6]=double(pair_abs);audit[7]=pairs;}
    }
    return 0;
}

extern "C" int n3_solve(int m,const double* half,const double* grid,const double* target,double tau,
                        double h,double tol,double horizon,double band,int release,double* out) {
    return solve(m,half,grid,target,tau,h,tol,horizon,band,release,out,nullptr,nullptr);
}
extern "C" int n3_solve_audit(int m,const double* half,const double* grid,const double* target,double tau,
                              double h,double tol,double horizon,double band,int release,double* out,const double* row,double* audit) {
    return solve(m,half,grid,target,tau,h,tol,horizon,band,release,out,row,audit);
}

extern "C" int n3_solve_multiface(int m,const double* half,const double* grid,const double* target,double tau,
                                  double h,double tol,double horizon,double band,int release,double* out,
                                  const double* row,double* audit,int* ids,int capacity) {
    return solve(m,half,grid,target,tau,h,tol,horizon,band,release,out,row,audit,ids,capacity);
}
