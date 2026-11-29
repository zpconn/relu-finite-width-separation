"""Independent algebra checks used in notes/proof-audit.md (NumPy only)."""
import math
import numpy as np

def compression():
    # Surrogate gradient identity for full-plane, ray, zero-rank strata;
    # arbitrary group masses and no symmetry assumption.
    rng = np.random.default_rng(52189)
    n,m,tau=5,91,2.
    grid=np.arange(n)*2*np.pi/n
    x=np.column_stack([np.cos(grid),np.sin(grid)])
    U=[np.eye(2),np.array([[0.],[1.]]),np.zeros((2,0))]
    masks=[[1,1,0,0,1],[0,1,1,0,0],[0,0,0,0,0]]
    B=[math.sqrt(tau)*np.diag(mask)@x@u for mask,u in zip(masks,U)]
    small=[[],[],[]]; large=[[],[],[]]
    for j in range(m):
        g=j%3
        point=rng.normal(size=1+B[g].shape[1])
        (small if abs(point[0])<1 else large)[g].append(point)
    f_large=np.zeros(n); grams=[]; V=[]
    for b,sm,lg in zip(B,small,large):
        if lg:
            a=np.asarray(lg)
            f_large+=b@(a[:,1:].T@a[:,0])/math.sqrt(m)
        p=np.asarray(sm)
        q=p.T@p/math.sqrt(m)
        eigen,u=np.linalg.eigh(q)
        grams.append(q);V.append((u*np.sqrt(eigen.clip(0)))@u.T)
    def output(V):
        return f_large+sum(b@(v@v.T)[1:,0] for b,v in zip(B,V))
    y=1+x[:,0]
    r=output(V)-y
    def energy(V):
        return np.sum((output(V)-y)**2)/(2*n)
    explicit=0.
    compressed=0.
    direction=[]
    expected=0.
    for b,sm,v in zip(B,small,V):
        h=b.T@r/n
        p=np.asarray(sm)
        T=np.zeros((len(h)+1,len(h)+1))
        T[0,1:]=T[1:,0]=h
        explicit+=np.sum((p@T)**2)/m
        compressed+=np.sum((T@v)**2)
        d=rng.normal(size=v.shape)
        direction.append(d)
        expected+=np.sum((T@v)*d)
    numeric=energy([v+1j*1e-24*d for v,d in zip(V,direction)]).imag/1e-24
    np.testing.assert_allclose(compressed,math.sqrt(m)*explicit,rtol=1e-13)
    np.testing.assert_allclose(numeric,expected,rtol=1e-13,atol=1e-14)
    print('compressed gradient and speed errors:',abs(expected-numeric),abs(compressed-math.sqrt(m)*explicit))

def face_projection():
    rng=np.random.default_rng(572)
    err=0.
    for n in [3,5,7,9,11,23]:
        angle=2*np.pi*np.arange(n)/n
        x=np.column_stack([np.cos(angle),np.sin(angle)])
        dot=x@x.T
        for i in range(n):
            w=np.array([-x[i,1],x[i,0]])
            for sign in (-1.,1.):
                r=rng.normal(size=n)
                g0=(x@(sign*w)>0).astype(float)
                g0[i]=int(rng.random()<.5)
                g=g0.copy(); g[i]=rng.random()
                K=(np.outer(g,g)-np.outer(g0,g0))*dot
                rest=g0.copy();rest[i]=0.
                s=-r[i]/n
                u=-(rest*dot[i])@r/n
                # Contraction of the FULL Gram difference with uniform row.
                predicted=n*((s/2-u)*(g[i]-g0[i])-s*(g[i]**2-g0[i]))
                err=max(err,abs(predicted-np.sum(K@r)))
                # Vector identity for Duhamel's anti-concentration test.
                actual=K@r
                row_i=-n*(g[i]*(u+s*g[i])-g0[i]*(u+s*g0[i]))
                off=-n*s*rest*dot[i]*(g[i]-g0[i])
                off[i]=row_i
                np.testing.assert_allclose(actual,off,atol=3e-14)
    assert err<3e-13
    print('projected full-face identity error:',err)

if __name__=='__main__':
    compression()
    face_projection()
