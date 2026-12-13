"""Check the arithmetic of Theorem 1.1 for all sorted positive triples up to rank 300."""
from collections import Counter
from functools import lru_cache
from itertools import permutations

@lru_cache(None)
def branch(s):
    x,y,z=s
    n=sum(s)
    if x==0:
        return 'two kinds'
    if x==z:
        assert n==3*x
        assert x==1 or (x//2>=x%2 and 6*(x//2)+3*(x%2)==n)
        return 'equal'
    L,e=divmod(n,2)
    if e and x==y and z>L:
        assert z>2*x
        assert 2*x<n and z<n
        return 'reduce'
    triples=[(a,b,c) for a,b,c in permutations(s) if a<=c<=L and (not e or a<c)]
    assert triples, s
    for a,b,c in triples:
        I=V=0
        for j,sz in enumerate([b,c,a] if e else [n]):
            dI=L-c+(e and j==1)
            dV=L+e-a-(e and j<2)
            assert 0<=dI<=dV<=L and dI+dV+(e and j==0)==b
            I+=sz*dI
            V+=sz*dV
        assert I==L*(n-2*c) and V==L*(n-2*a)
        assert n-2*c+(c-a)==b
    return 'paired odd' if e else 'paired even'

if __name__=='__main__':
    out=Counter()
    for n in range(3,301):
        branch.cache_clear()
        for x in range(1,n//3+1):
            for y in range(x,(n-x)//2+1):out[branch((x,y,n-x-y))]+=1
    print(sum(out.values()),out)
