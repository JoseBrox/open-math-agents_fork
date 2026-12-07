"""Exact variational certificate for the spin-1/2 pyrochlore antiferromagnet.
Python 3.12 standard library only. See README.md for the infinite-lattice proof.
"""
from fractions import Fraction
from itertools import combinations, product
import json

# A site (r1,r2,r3,j) is the diamond bond A(r)--B(r+E[j]).
E = ((0,0,0), (1,0,0), (0,1,0), (0,0,1))
CLUSTERS = (
    ((0, 0, 0, 0), (-1, 0, 0, 1), (-1, 0, 0, 2), (-1, 1, 0, 0), (-1, 1, 0, 1), (0, 0, 0, 2), (0, 0, -1, 0), (0, -1, -1, 2), (0, -1, -1, 3), (0, -1, 0, 0), (0, -1, 0, 2), (0, 0, -1, 3)),
    ((1, 0, 0, 0), (0, 0, 0, 1), (0, 0, 0, 3), (0, 0, 1, 0), (0, 0, 1, 1), (1, 0, 0, 3), (1, 0, -1, 0), (1, -1, -1, 2), (1, -1, -1, 3), (1, -1, 0, 0), (1, -1, 0, 2), (1, 0, -1, 3)),
    ((2, -1, 1, 0), (1, -1, 1, 1), (1, -1, 1, 2), (1, 0, 1, 0), (1, 0, 1, 1), (2, -1, 1, 2), (2, -1, 0, 1), (3, -2, 0, 2), (3, -2, 0, 3), (2, -2, 1, 1), (2, -2, 1, 2), (2, -1, 0, 3)),
    ((1, -1, 1, 0), (0, -1, 1, 1), (0, -1, 1, 3), (0, -1, 2, 0), (0, -1, 2, 1), (1, -1, 1, 3), (1, -1, 0, 1), (2, -2, 0, 2), (2, -2, 0, 3), (1, -2, 1, 1), (1, -2, 1, 2), (1, -1, 0, 3)),
    ((2, 1, -1, 0), (1, 1, -1, 1), (1, 1, -1, 2), (1, 2, -1, 0), (1, 2, -1, 1), (2, 1, -1, 2), (2, 1, -2, 1), (3, 0, -2, 2), (3, 0, -2, 3), (2, 0, -1, 1), (2, 0, -1, 2), (2, 1, -2, 3)),
    ((1, 1, -1, 0), (0, 1, -1, 1), (0, 1, -1, 3), (0, 1, 0, 0), (0, 1, 0, 1), (1, 1, -1, 3), (1, 1, -2, 1), (2, 0, -2, 2), (2, 0, -2, 3), (1, 0, -1, 1), (1, 0, -1, 2), (1, 1, -2, 3)),
    ((2, 0, 0, 0), (1, 0, 0, 1), (1, 0, 0, 2), (1, 1, 0, 0), (1, 1, 0, 1), (2, 0, 0, 2), (2, 0, -1, 0), (2, -1, -1, 2), (2, -1, -1, 3), (2, -1, 0, 0), (2, -1, 0, 2), (2, 0, -1, 3)),
    ((3, 0, 0, 0), (2, 0, 0, 1), (2, 0, 0, 3), (2, 0, 1, 0), (2, 0, 1, 1), (3, 0, 0, 3), (3, 0, -1, 0), (3, -1, -1, 2), (3, -1, -1, 3), (3, -1, 0, 0), (3, -1, 0, 2), (3, 0, -1, 3)),
    ((0, 1, 1, 2), (0, 2, 0, 3), (0, 2, 0, 0), (0, 1, 0, 2), (0, 1, 0, 3), (0, 1, 1, 0), (-1, 2, 1, 3), (-1, 2, 2, 0), (-1, 2, 2, 1), (0, 2, 1, 3), (0, 2, 1, 0), (-1, 2, 1, 1)),
    ((-1, 0, 2, 2), (-1, 1, 1, 3), (-1, 1, 1, 1), (0, 0, 1, 2), (0, 0, 1, 3), (-1, 0, 2, 1), (-2, 1, 2, 2), (-2, 2, 2, 0), (-2, 2, 2, 1), (-1, 1, 2, 2), (-1, 1, 2, 0), (-2, 1, 2, 1)),
    ((2, 0, 2, 2), (2, 1, 1, 3), (2, 1, 1, 1), (3, 0, 1, 2), (3, 0, 1, 3), (2, 0, 2, 1), (1, 1, 2, 3), (1, 1, 3, 0), (1, 1, 3, 1), (2, 1, 2, 3), (2, 1, 2, 0), (1, 1, 2, 1)),
    ((1, 1, 1, 2), (1, 2, 0, 3), (1, 2, 0, 0), (1, 1, 0, 2), (1, 1, 0, 3), (1, 1, 1, 0), (0, 2, 1, 2), (0, 3, 1, 0), (0, 3, 1, 1), (1, 2, 1, 2), (1, 2, 1, 0), (0, 2, 1, 1)),
    ((0, 0, 2, 2), (0, 1, 1, 3), (0, 1, 1, 1), (1, 0, 1, 2), (1, 0, 1, 3), (0, 0, 2, 1), (-1, 1, 2, 3), (-1, 1, 3, 0), (-1, 1, 3, 1), (0, 1, 2, 3), (0, 1, 2, 0), (-1, 1, 2, 1)),
    ((0, -1, 3, 2), (0, 0, 2, 3), (0, 0, 2, 0), (0, -1, 2, 2), (0, -1, 2, 3), (0, -1, 3, 0), (-1, 0, 3, 3), (-1, 0, 4, 0), (-1, 0, 4, 1), (0, 0, 3, 3), (0, 0, 3, 0), (-1, 0, 3, 1)),
    ((1, -1, 3, 2), (1, 0, 2, 3), (1, 0, 2, 0), (1, -1, 2, 2), (1, -1, 2, 3), (1, -1, 3, 0), (0, 0, 3, 2), (0, 1, 3, 0), (0, 1, 3, 1), (1, 0, 3, 2), (1, 0, 3, 0), (0, 0, 3, 1)),
    ((1, 0, 2, 2), (1, 1, 1, 3), (1, 1, 1, 1), (2, 0, 1, 2), (2, 0, 1, 3), (1, 0, 2, 1), (0, 1, 2, 2), (0, 2, 2, 0), (0, 2, 2, 1), (1, 1, 2, 2), (1, 1, 2, 0), (0, 1, 2, 1)),
)
EDGES = ((0,1),(0,5),(0,10),(0,11),(1,2),(1,10),(1,11),(2,3),
         (3,4),(4,5),(6,7),(6,11),(7,8),(8,9),(9,10),(10,11))
UPPER = Fraction("-0.4712161377")


def key(site):
    a,b,c,j = site
    return ((b+c)%6, (a+c)%4, (a+b)%4, j)


def endpoints(site):
    a,b,c,j = site
    u,v,w = E[j]
    return ((a,b,c), (a+u,b+v,c+w))


def adjacent(s,t):
    sa,sb = endpoints(s)
    ta,tb = endpoints(t)
    return sa == ta or sb == tb


def check_tiling():
    # Translation subgroup is the kernel of key on the primitive cell index.
    expected = {(x,y,z,j) for x,y,z,j in product(range(6),range(4),range(4),range(4))
                if (x+y+z)%2 == 0}
    sites = [s for c in CLUSTERS for s in c]
    assert len(CLUSTERS) == 16 and len(sites) == 192
    assert len(set(map(key,sites))) == len(sites)
    assert set(map(key,sites)) == expected
    for cluster in CLUSTERS:
        assert len(cluster) == 12
        actual = {(i,j) for i,j in combinations(range(12),2)
                  if adjacent(cluster[i],cluster[j])}
        assert actual == set(EDGES)


def enclosure():
    check_tiling()
    states = [sum(1<<j for j in c) for c in combinations(range(12),6)]
    index = {s:i for i,s in enumerate(states)}
    # Six unnormalised singlets on consecutive pairs of sites.
    v = [0 if any(((s>>i)&1)==((s>>(i+1))&1) for i in range(0,12,2))
         else (-1)**sum((s>>i)&1 for i in range(0,12,2)) for s in states]
    assert sum(a*a for a in v) == 64
    # 4 H = sum over edges of (2 P_ij - I), with P the spin swap.
    flips = [[index[s^(1<<i)^(1<<j)] for i,j in EDGES if ((s>>i)^(s>>j))&1]
             for s in states]
    diag = [len(EDGES)-2*len(f) for f in flips]
    def apply_h4(vec):
        return [d*a+2*sum(vec[j] for j in f) for d,a,f in zip(diag,vec,flips)]
    # Define a specific integer trial vector, not an approximate eigensolver.
    for _ in range(100):
        v = [16*a-b for a,b in zip(v,apply_h4(v))]
    norm = sum(a*a for a in v)
    assert norm > 0
    assert all(v[index[s^4095]] == a for s,a in zip(states,v))
    numerator = sum(a*b for a,b in zip(v,apply_h4(v)))
    # Independent exact check using the permutation matrix of each bond.
    check = 0
    for i,j in EDGES:
        check += 2*sum(a*v[index[s ^ ((1<<i)|(1<<j)) if ((s>>i)^(s>>j))&1 else s]]
                       for s,a in zip(states,v)) - norm
    assert check == numerator
    q = Fraction(numerator, 48*norm)  # energy per site = <4H>/(4*12)
    assert q <= UPPER < Fraction("-0.46713")
    # The elementary tetrahedron lower bound is -3/4 in the thermodynamic limit.
    return Fraction(-3,4), UPPER


if __name__ == "__main__":
    lo, hi = enclosure()
    print(json.dumps({"interval": [str(lo), str(hi)]}))
