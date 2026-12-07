"""Independent exact sanity checks for the uniform Bell construction.

The finite checks are not a proof of the universal result. Modular full
rank certifies a lower bound over Q; the displayed Bell equation gives
 the matching upper bound on the unprojected saturation span.
"""
from fractions import Fraction as F
from itertools import product
import json

def trace_product(h, v):
    return sum(v[i]*h[i][j]*v[j] for i in range(2) for j in range(2))/sum(x*x for x in v)

def coeffs(X,A):
    strings=list(product(range(A),repeat=X))
    if X==2:
        pairs=list(product(range(1,A),repeat=2))
        ell=lambda s:[-int(s[0]==i)+int(s[1]==j) for i,j in pairs]+[int(s[0]!=0)+int(s[1]!=0)-1]
        g=lambda s:1+(A-2)*int(s[0]!=0)-int(s[1]!=0)
        K=len(pairs)+1
    else:
        cells=[{j:int(j==(i-1)%X) for j in range(X) if j!=i} for i in range(X)]
        covered=[s for s in strings if any(all(s[j]==a for j,a in c.items()) for c in cells)]
        assert len(covered)==X*A
        cells += [dict(enumerate(s)) for s in strings if s not in covered]
        ell=lambda s:[sum(s[j]!=a for j,a in c.items())-1 for c in cells]
        g=lambda s:1
        K=len(cells)
    assert K==A**X-X*(A-1)
    rows=[]
    d=X*(A-1)
    for s in strings:
        ls=ell(s)
        assert g(s)+sum(min(0,l) for l in ls)==0
        a=[int(s[x]==k) for x in range(X) for k in range(1,A)]
        b=[int(l<0) for l in ls]
        def row(b):
            return [1]+a+[z*v for z in b for v in [1]+a]
        rows.append(row(b))
        for y,l in enumerate(ls):
            if l==0:
                c=b.copy(); c[y]=1; rows.append(row(c))
    return rows,d,K

def rank_mod(rows,p=101):
    basis={}
    for r in rows:
        r=[x%p for x in r]
        for j in range(len(r)):
            if not r[j]: continue
            if j in basis:
                v=r[j]; r=[(a-v*b)%p for a,b in zip(r,basis[j])]
            else:
                v=pow(r[j],-1,p); basis[j]=[(a*v)%p for a in r]; break
    return len(basis)

def main():
    h=[[F(1,2),F(-1,2)],[F(-1,2),F(-1,2)]]
    j=[[F(1,2),F(1,2)],[F(1,2),F(-1,2)]]
    assert trace_product(h,[2,-1])==F(7,10)
    assert trace_product(j,[2,1])==F(7,10)
    assert trace_product(j,[1,-2])==-F(7,10)
    assert F(1,2)+2*F(7,20)==F(6,5)
    assert F(1,2)-2*F(7,20)==F(-1,5)
    results=[]
    for X,A in [(2,2),(2,3),(2,4),(3,2),(3,3),(4,2)]:
        rows,d,K=coeffs(X,A)
        D=d+K*(d+1)
        r=rank_mod(rows)
        assert r==D
        # Any omitted block gives the full augmented affine rank.
        deletion_ranks=[]
        for y in range(K):
            i=1+d+y*(d+1)
            r=rank_mod([row[:i]+row[i+d+1:] for row in rows])
            assert r==1+d+(K-1)*(d+1)
            deletion_ranks.append(r)
        results.append(dict(X=X,A=A,K=K,augmented_facet_rank=D,all_deletions_rank=deletion_ranks[0]))
    print(json.dumps(results,indent=2))
if __name__=='__main__': main()
