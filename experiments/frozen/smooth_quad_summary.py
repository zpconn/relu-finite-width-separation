"""Compare quadrature dynamic shifts to the mirrored Gaussian static coefficients."""
import csv
from sweep import ROOT
from analyze import save

R=ROOT/'results'

def read(name):
    with (R/name).open() as f:
        return list(csv.DictReader(f))

def main():
    static={(r['activation'],float(r['param']),int(r['n'])):float(r['paired_shortfall'])
            for r in read('static-mirror-smooth-prefactors.csv')}
    empirical={(r['activation'],float(r['param']),int(r['n']),int(r['m'])):r
               for r in read('static-mirror-smooth-exact-cells.csv')}
    data={}
    for file in ['coarse','medium','fine','refined','sharper','largest','largest5']:
        for r in read('smooth-quadrature-'+file+'.csv'):
            k=(r['activation'],float(r['param']),int(r['n']),r['rule'],float(r['step']),int(r['m']),float(r['tau']))
            if k in data:
                raise ValueError(f'duplicate quadrature endpoint: {k}')
            data[k]=float(r['scaled_motion'])
    table=[]
    for act,beta in [('softplus',2.),('softplus',5.),('gelu',0.)]:
        for n in (3,5,7):
            group=act,beta,n
            def dyn(rule,h,m):
                base=(*group,rule,h,m)
                return data[(*base,2.)]-data[(*base,.5)]
            m0,m1=131072,524288
            sharpen=beta==5
            rule='higher' if sharpen else 'fine'
            dynamic=dyn(rule,.125,m1)
            compared=dyn(rule,.125,m0)
            qchange=(abs(dyn('highest',.125,m0)-compared) if sharpen else
                     abs(dyn('fine',.25,m0)-dyn('medium',.25,m0)))
            tchange=abs(dyn('fine',.125,m0)-dyn('fine',.25,m0))
            coeff=static[group]
            e=empirical[(*group,m1)]
            table.append(dict(activation=act,param=beta,n=n,m=m1,rule=rule,
                dynamic_slow=data[(*group,rule,.125,m1,.5)],dynamic_fast=data[(*group,rule,.125,m1,2.)],
                dynamic_m=dynamic,static_prefactor=coeff,diagnostic_sum=coeff+dynamic,
                width_change=dynamic-compared,angular_radial_rule_change=qchange,
                step_change=tchange,empirical_mS=float(e['m_signed']),
                empirical_lo=m1*float(e['lo']),empirical_hi=m1*float(e['hi']),
                empirical_seeds=e['paired_seeds']))
    save(R/'smooth-quadrature-summary.csv',table)

if __name__=='__main__':
    main()
