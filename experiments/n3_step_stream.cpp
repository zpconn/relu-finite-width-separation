// Streaming wrapper; every certified Heun map and endpoint observation is
// shared with the in-memory implementation rather than re-derived here.
#include "n3_step_solver.cpp"
#include <memory>
#include <new>

namespace {
struct Endpoint {
  n3::Snapshot snap;
  std::size_t near_index=0;
  long double mean=0.;
  std::array<long double,n3::shells> radial{};
};
struct Stream {
  n3::Compressed base;
  std::int64_t loaded=0,replayed=0;
  bool sealed=false;
  std::vector<Endpoint> results;
  Stream(std::int64_t b,const double *x,double cutoff)
    :base(nullptr,b,x,x,1.,1.,cutoff/std::sqrt(2.*b)){}
};
}

extern "C" void *n3_stream_new(std::int64_t half,const double *x,double cutoff){
  if(half<=0||!x||cutoff<=0.)return nullptr;
  try { return new Stream(half,x,cutoff); }
  catch(const std::bad_alloc&){ return nullptr; }
}

extern "C" int n3_stream_add(void *handle,const double *raw,std::int64_t size){
  auto &v=*static_cast<Stream*>(handle);
  if(v.sealed||size<0||size>v.base.half-v.loaded)return -2;
  try { v.base.absorb(raw,size_t(size)); }
  catch(const std::bad_alloc&){ return -3; }
  v.loaded+=size;
  return 0;
}

extern "C" int n3_stream_fit(void *handle,const double *y,double tau,double step,
                             int cap,double rms){
  auto &v=*static_cast<Stream*>(handle);
  if(v.loaded!=v.base.half||v.sealed||cap<=0||rms<=0)return -2;
  try {
    n3::Compressed c=v.base;
    c.s.tau=tau;c.s.step=step;c.s.target.assign(y,y+3);
    if(!c.integrate(cap,rms,0))return -1;
    Endpoint e;e.snap=std::move(c.snaps.back());v.results.push_back(std::move(e));
  } catch(const std::bad_alloc&){return -3;}
  return 0;
}

extern "C" int n3_stream_seal(void *handle,std::int64_t *near_pairs){
  auto &v=*static_cast<Stream*>(handle);
  if(v.sealed||v.results.empty())return -2;
  *near_pairs=std::int64_t(v.base.s.points.size()/2);
  std::vector<Vec>().swap(v.base.s.points);
  v.sealed=true;
  return 0;
}

extern "C" int n3_stream_read(void *handle,const double *raw,std::int64_t size){
  auto &v=*static_cast<Stream*>(handle);
  if(!v.sealed||size<0||size>v.base.half-v.replayed)return -2;
  std::vector<unsigned char> labels;
  try{labels.resize(size_t(size));}catch(const std::bad_alloc&){return -3;}
  for(size_t j=0;j<size_t(size);++j){
    Vec p={raw[3*j],raw[3*j+1],raw[3*j+2]};
    double margin;
    int mask=v.base.s.gates(p,&margin);
    labels[j]=margin<=v.base.threshold?255:mask;
  }
  // A mismatch between the two draws invalidates all stored near-neuron indices.
  std::size_t near=std::count(labels.begin(),labels.end(),static_cast<unsigned char>(255));
  for(auto &e:v.results){
    if(e.near_index+2*near>e.snap.near.size())return -4;
    v.base.observe_chunk(e.snap,raw,size_t(size),labels.data(),e.near_index,e.mean,e.radial);
  }
  v.replayed+=size;
  return 0;
}

extern "C" int n3_stream_results(void *handle,double *output,std::int64_t count){
  auto &v=*static_cast<Stream*>(handle);
  if(v.replayed!=v.base.half||count!=std::int64_t(v.results.size()))return -2;
  for(std::size_t j=0;j<v.results.size();++j){
    auto &e=v.results[j];
    if(e.near_index!=e.snap.near.size())return -4;
    v.base.pack(e.snap,e.mean,e.radial,output+(6+n3::shells)*j);
  }
  return 0;
}

extern "C" void n3_stream_free(void *handle){delete static_cast<Stream*>(handle);}
