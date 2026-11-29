// Observe the original grouped Heun recurrence at its native block endpoints.
#include "relu_flow.cpp"
#include <cstring>

extern "C" int critical_actual(int n,int m,const double* initial,const double* x,const double* y,double tau,
        double h,int cap,double tol,const int* samples,int num,double* states,int* observed) {
    Solver s; s.tau=tau;s.step=h;s.scale=std::sqrt(double(m));s.heun=true;s.diagnostic=false;
    s.target.assign(y,y+n);s.residual.resize(n);
    for(int j=0;j<m;++j)s.points.push_back({initial[3*j],initial[3*j+1],initial[3*j+2]});
    for(int i=0;i<n;++i)s.grid.push_back({0.,x[2*i],x[2*i+1]});
    auto save=[&](int k,int t){observed[k]=t;std::memcpy(states+size_t(k)*m*3,s.points.data(),size_t(m)*sizeof(Vec));};
    int t=0,length=16,index=0;
    double threshold=std::min(1.,5./s.scale);
    while(t<cap){
        int count=std::min(length,cap-t);
        while(index<num && samples[index]<t+count){
            Solver branch=s;double local=threshold;
            while(!branch.block(samples[index]-t,local))local=std::min(2.,std::max(2.*local,2.*branch.max_shift+1e-12));
            observed[index]=samples[index];std::memcpy(states+size_t(index)*m*3,branch.points.data(),size_t(m)*sizeof(Vec));
            ++index;
        }
        while(!s.block(count,threshold))threshold=std::min(2.,std::max(2.*threshold,2.*s.max_shift+1e-12));
        t+=count;
        if(index<num && t==samples[index])save(index++,t);
        if(s.grid_rms()<tol)break;
        threshold=std::min(1.,std::max(1e-12,2.*s.max_shift));length=std::min(1024,2*length);
    }
    save(num,t);return t;
}

// The prescribed drive is A(t)+B(t)cos(theta_i). Each sector has two
// constant vector coefficients, computed on the original floating grid.
struct Sector {double lo_x,lo_y,hi_x,hi_y,fx,fy,gx,gy;};
extern "C" int critical_prescribed(int n,int m,const double* initial,const double* x,double tau,double h,
        double lambda0,double lambda1,const int* times,int num,double* states){
    const double pi=std::acos(-1.),eps=1/std::sqrt(double(m));
    std::vector<Vec> atoms(m);std::vector<int> sectors(m);
    std::vector<Sector> cell(2*n);
    const auto locate=[&](const Vec&p){int i=int(std::floor(std::atan2(p[2],p[1])*n/pi+.5));return (i+2*n)%(2*n);};
    for(int k=0;k<2*n;++k){
        const double phi=k*pi/n,wx=std::cos(phi),wy=std::sin(phi);
        Sector c{std::cos(phi-pi/(2*n)),std::sin(phi-pi/(2*n)),std::cos(phi+pi/(2*n)),std::sin(phi+pi/(2*n)),0.,0.,0.,0.};
        for(int i=0;i<n;++i)if(wx*x[2*i]+wy*x[2*i+1]>0){
            c.fx+=x[2*i]/n;c.fy+=x[2*i+1]/n;c.gx+=x[2*i]*x[2*i]/n;c.gy+=x[2*i]*x[2*i+1]/n;
        }
        cell[k]=c;
    }
    std::memcpy(atoms.data(),initial,size_t(m)*sizeof(Vec));
    for(int j=0;j<m;++j)sectors[j]=locate(atoms[j]);
    auto velocity=[&](const Vec&p,int&k,double A,double B){
        const Sector& old=cell[k];
        if(old.lo_x*p[2]<old.lo_y*p[1] || old.hi_x*p[2]>old.hi_y*p[1])k=locate(p);
        const Sector& c=cell[k];double fx=eps*(A*c.fx+B*c.gx),fy=eps*(A*c.fy+B*c.gy);
        return Vec{p[1]*fx+p[2]*fy,tau*p[0]*fx,tau*p[0]*fy};
    };
    int time=0;
    for(int l=0;l<num;++l){
        while(time<times[l]){
            const double A=std::exp(-h*time*lambda0),B=std::exp(-h*time*lambda1);
            const double A2=std::exp(-h*(time+1)*lambda0),B2=std::exp(-h*(time+1)*lambda1);
            for(int j=0;j<m;++j){
                Vec&p=atoms[j];int&k=sectors[j];auto v=velocity(p,k,A,B);Vec pred{};
                for(int d=0;d<3;++d)pred[d]=p[d]+h*v[d];
                auto w=velocity(pred,k,A2,B2);
                for(int d=0;d<3;++d)p[d]+=(h/2)*(v[d]+w[d]);
            }
            ++time;
        }
        std::memcpy(states+size_t(l)*m*3,atoms.data(),size_t(m)*sizeof(Vec));
    }
    return time;
}
