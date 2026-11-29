// Independent feasibility and semigroup checks for the empirical solver's origin rule.
#include "n3_event.cpp"
#include <cstdio>
int main() {
    using namespace n3;
    const double grid[]={1,0,-.5,std::sqrt(.75),-.5,-std::sqrt(.75)};
    int count=0;
    for(double a: {-1.,1.}) for(int bits=0;bits<8;++bits) for(int release: {0,1}) {
        double v[]={.31,.53,.71};for(int i=0;i<3;++i)if(bits&(1<<i))v[i]*=-1;
        Point p{a,0,0,-2},q=p; Metrics d{}; Tag tag{};
        if(origin_piece(p,grid,v,.125,2.,.75,release,&d,&tag)!=0) return 1;
        const double r=std::hypot(p.x,p.y);
        if(r==0) {
            if(bits!=0 && bits!=7) return 2;
            if(p.a!=a || p.face!=-2) return 3;
        } else {
            double gx=0,gy=0;
            for(int i=0;i<3;++i) if(i!=p.face && p.x*grid[2*i]+p.y*grid[2*i+1]>0) {
                gx+=v[i]*grid[2*i];gy+=v[i]*grid[2*i+1];
            }
            if(p.face>=0) {
                const int i=p.face;const double nx=grid[2*i],ny=grid[2*i+1];
                const double gate=-(gx*nx+gy*ny)/v[i];if(gate<0 || gate>1)return 4;
                gx+=gate*v[i]*nx;gy+=gate*v[i]*ny;
            }
            if(std::abs(gx*p.y-gy*p.x)>1e-13 || a*(gx*p.x+gy*p.y)<=0)return 5;
            if(std::abs(p.a*p.a-r*r/2-a*a)>1e-14) return 6;
        }
        if(traced(.125,2.,.5,grid,v,q,release,nullptr,nullptr) ||
           traced(.125,2.,.25,grid,v,q,release,nullptr,nullptr))return 7;
        if(std::abs(p.x-q.x)+std::abs(p.y-q.y)+std::abs(p.a-q.a)>2e-14)return 8;
        ++count;
    }
    std::printf("%d origin continuation cases passed, including sticky and maximal outgoing ray selections.\n",count);
}
