"""Small exact checks for the two papers. Python 3.10+, no dependencies."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import exp, prod, factorial

def walecki(m):
    """Return the finite zigzags in the cycles on infinity and Z/(2m)."""
    for s in range(m):
        yield [s]+[(s+d)%(2*m) for i in range(1,m) for d in (-i,i)]+[s+m]

def edge(a,b):
    return (a,b) if a<b else (b,a)

def test_paths(n):
    m=(n+1)//2
    paths=[]
    for j,v in enumerate(walecki(m)):
        if n%2==0: v=[2*m]+v
        assert sorted(v)==list(range(n+1))
        E={edge(a,b) for a,b in zip(v,v[1:])}
        assert len(E)==n and all(E.isdisjoint(F) for F in paths)
        paths.extend([E]*(1 if j==0 and n%2 else 2))
    assert len(paths)==n
    freq=Counter(e for P in paths for e in P)
    assert max(freq.values())<=2
    good=sum(sum(bool(P & F) for F in paths) for P in paths)
    assert n*n-good == ((n-1)**2 if n%2 else n*n-2*n)

def score(rows):
    n=len(rows)
    hits={x:tuple(i for i,R in enumerate(rows) if x in R) for x in set().union(*rows)}
    D=Counter(places for places in hits.values() if len(places)==2)
    return sum(len(v)==1 for v in hits.values())+2*sum(d-1 for d in D.values())-n

def minimum_misses(rows):
    # Minimizing separately over each row gives the true minimum, since
    # no column-independence constraint is imposed on the arrangement.
    return sum(min(sum(x not in rows[j] for j,x in enumerate(pi))
                   for pi in permutations(row)) for row in rows)

def test_occupancy():
    rows=list(combinations(range(6),3))
    for R in product(rows,repeat=3):
        assert minimum_misses(R)>=score(R)
    return len(rows)**3

def test_moments():
    # Exact identities for independent uniform n-subsets of an m-set.
    # A factorial moment below counts ordered k-tuples of doubletons.
    def fall(n,k):return factorial(n)//factorial(n-k) if n>=k else 0
    samples=list(combinations(range(6),3))
    n=3;m=6
    stats=Counter(sum(1 for e in range(m) if e in a and e in b and e not in c)
                  for a,b,c in product(samples,repeat=n))
    for k in range(n+1):
        q=Q(fall(n,k),fall(m,k)); r=Q(fall(m-n,k),fall(m,k))
        lhs=Q(sum(fall(d,k)*v for d,v in stats.items()),len(samples)**n)
        assert lhs==fall(m,k)*q*q*r**(n-2)

def test_dominance():
    # Partition matroid with one choice from each of four independent pairs.
    p=[Q(1,4),Q(3,4),Q(1,2),Q(1,2),Q(4,5),Q(1,5),Q(2,3),Q(1,3)]
    weights={frozenset(2*i+t for i,t in enumerate(bits)):
             prod(p[2*i+t] for i,t in enumerate(bits)) for bits in product((0,1),repeat=4)}
    def mass(F):return sum(w for B,w in weights.items() if B.issuperset(F))
    def loss(F):return prod(p[i] for i in F)-mass(F)
    for i in range(len(p)):
        assert sum(loss((i,j)) for j in range(len(p)) if j!=i)==p[i]*(1-p[i])
    for k in range(9):
        for F in combinations(range(8),k):
            assert 0<=loss(F)<=sum(loss(ij) for ij in combinations(F,2))

def test_tilt(m):
    # Spread the correction across the entire good set with a linear tilt.
    # Orthogonality of the signs gives zero bias on each single bit.
    eta=Q(m,2**(m-1))
    assert eta<=Q(1,10)
    densities={x:Q(0) if sum(x)==m else 1+Q(1+2*sum(x)-m,2**m-m-1)
               for x in product((0,1),repeat=m)}
    assert sum(densities.values())==2**m
    for i in range(m):
        assert sum(w*x[i] for x,w in densities.items())==2**(m-1)
    assert all(1-4*eta<=w<=1+8*eta for x,w in densities.items() if sum(x)<m)

if __name__=='__main__':
    if not __debug__:raise SystemExit("Run without -O.")
    for n in range(2,101): test_paths(n)
    print('Walecki path construction, multiplicities and cell counts: ranks 2-100')
    print('Doubleton bound checked against exact optima on',test_occupancy(),'ordered lists')
    test_moments()
    print('Factorial moment identities: k=0,1,2,3')
    test_dominance()
    print('Joint inclusion and pair-deficit identities: 256 subsets')
    for m in range(8,14):test_tilt(m)
    print('Exact one-row marginals with the forbidden outcome removed: 8-13 binary rows')
    print('Complete-graph asymptotic lower bound:',3*exp(-2)-1+exp(-2*exp(-2)))
