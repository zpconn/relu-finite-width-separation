// Exact frozen-residual pieces for continuum quadrature of the two-layer ReLU ODE.
// Arrays are row-major. On failure, earlier particles may already be advanced.
#include <algorithm>
#include <cmath>
#include <limits>
#include <vector>

namespace {
thread_local int failure_particle = -1;

template <typename R>
struct State { R a, x, y; int face; };

template <typename R>
void hyperbolic(R x, R& sh, R& cm1) {
    if (std::abs(x)<R(0.01)) {
        // First omitted relative term is < 6e-22 at this cutoff.
        const R x2=x*x;
        sh=x*(1+x2*(R(1)/6+x2*(R(1)/120+x2/R(5040))));
        cm1=x2*(R(1)/2+x2*(R(1)/24+x2*(R(1)/720+x2/R(40320))));
    } else {
        sh=std::sinh(x);
        const R half=std::sinh(x/2);
        cm1=2*half*half;
    }
}

template <typename R>
R displacement(R u, R q, R clock) {
    R sh, cm1; hyperbolic(clock,sh,cm1);
    return q*sh + u*cm1;
}

template <typename R>
int move_one(int n, R eps, R tau, R remaining, const R* grid, const R* v, State<R>& p) {
    const R st = std::sqrt(tau), unit = std::numeric_limits<R>::epsilon();
    if (p.face < -1 || p.face >= n) return 5;
    for (int segment=0; remaining>0 && segment<128; ++segment) {
        const R radius = std::hypot(p.x,p.y);
        if (!std::isfinite(radius) || !std::isfinite(p.a)) return 4;
        if (radius==0) return 2; // Several grid hyperplanes meet at the hidden origin.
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
            if (orient==0) return 0; // stationary for this entire frozen-residual piece
            if (orient*on>0) { // includes immediate positive-side release at a repeller
                gx+=v[start_face]*nx; gy+=v[start_face]*ny;
            } else if (!(orient*off<0)) {
                // Both normal velocities point inward (including neutral-sided contact).
                // Equivalent to g*=-off/(on-off). Projection also handles zero self-kick.
                gx-=off*nx/norm2; gy-=off*ny/norm2;
                sliding=true;
            }
        }
        const R magnitude=std::hypot(gx,gy);
        if (magnitude==0) return 0;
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
            if (sliding) return 2;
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
        if (std::hypot(p.x,p.y)<=R(256)*unit*(radius+std::abs(du))) return 2;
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

template <typename R>
struct Map {
    bool ready=false;
    R dx{}, dy{}, sh{}, cm1{};
};

template <typename R>
int sign_mask(int n,const R* grid,R x,R y) {
    unsigned mask=0;
    for (int i=0;i<n;++i) {
        const R z=x*grid[2*i]+y*grid[2*i+1];
        if(z==0) return -1;
        mask|=unsigned(z>0)<<i;
    }
    return int(mask);
}

template <typename R>
bool sector_step(int n,R eps,R st,R dt,const R* grid,const R* v,
                 std::vector<Map<R>>& maps,State<R>& p) {
    const int mask=sign_mask(n,grid,p.x,p.y);
    if(mask<0) return false;
    Map<R>& map=maps[mask];
    if(!map.ready) {
        R gx=0,gy=0;
        for(int i=0;i<n;++i) if(mask&(1<<i)) {gx+=v[i]*grid[2*i];gy+=v[i]*grid[2*i+1];}
        const R mag=std::hypot(gx,gy);
        if(mag!=0) {map.dx=gx/mag;map.dy=gy/mag;hyperbolic(dt*eps*st*mag,map.sh,map.cm1);}
        map.ready=true;
    }
    const R u=p.x*map.dx+p.y*map.dy, q=p.a*st;
    const R du=q*map.sh+u*map.cm1, a1=p.a+(u*map.sh+q*map.cm1)/st;
    if((p.a<0 && a1>=0) || (p.a>0 && a1<=0)) return false;
    const R x1=p.x+du*map.dx, y1=p.y+du*map.dy;
    if(!std::isfinite(a1) || !std::isfinite(x1) || !std::isfinite(y1)) return false;
    // a(t) has at most one zero. Fixed readout sign makes each projection
    // monotone under the candidate map, certifying the absence of crossings.
    if(sign_mask(n,grid,x1,y1)!=mask) return false;
    p.a=a1;p.x=x1;p.y=y1;
    return true;
}

template <typename R>
int advance(int n,int particles,R eps,R tau,R dt,const R* grid,const R* v,R* params,int* faces) {
    failure_particle=-1;
    if(n<3 || n%2==0 || particles<0 || !(eps>0) || !(tau>0) || !(dt>=0)) return 1;
    for(int i=0;i<n;++i) {
        if (!std::isfinite(v[i]) || !std::isfinite(grid[2*i]) || !std::isfinite(grid[2*i+1]) ||
            grid[2*i]*grid[2*i]+grid[2*i+1]*grid[2*i+1]==0) return 1;
    }
    const R st=std::sqrt(tau);
    std::vector<Map<R>> maps;
    if(n<=15 && particles>=64) maps.resize(1u<<n);
    for(int j=0;j<particles;++j) {
        State<R> p{params[3*j],params[3*j+1],params[3*j+2],faces[j]};
        const bool fast=p.face==-1 && !maps.empty() && sector_step(n,eps,st,dt,grid,v,maps,p);
        const int rc=fast ? 0 : move_one(n,eps,tau,dt,grid,v,p);
        if(rc) {failure_particle=j;return rc;}
        params[3*j]=p.a; params[3*j+1]=p.x; params[3*j+2]=p.y; faces[j]=p.face;
    }
    return 0;
}
} // namespace
extern "C" int particles_step(int n,int p,long double eps,long double tau,long double dt,
                             const long double* grid,const long double* v,long double* params,int* faces) {
    return advance(n,p,eps,tau,dt,grid,v,params,faces);
}
extern "C" int particles_step64(int n,int p,double eps,double tau,double dt,
                               const double* grid,const double* v,double* params,int* faces) {
    return advance(n,p,eps,tau,dt,grid,v,params,faces);
}
extern "C" int particles_error_index() {return failure_particle;}
