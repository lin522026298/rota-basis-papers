"""Finite check of the 12-occurrence selection in the rank-four lemma.
Colours are canonicalised by order of first occurrence.  Every possible
partition respecting distinct colours in each column and distinct colours
on copies of a direction is included, up to a permutation of colours.
"""
from collections import Counter
from itertools import product,combinations
# A=(a_1,a_2,a_3,a_4), C=(b_1,a_2,a_3,a_4), B=(a_1,b_2,b_3,b_4).
idx=[0,1,2,3,4,1,2,3,0,5,6,7]
def enumerate_colours(s):
    i=len(s)
    if i==12:
        yield s
        return
    for c in range(2+max(s)):
        if c in s[(i//4)*4:]:continue
        if idx[i]<4 and c==idx[i]:continue
        yield from enumerate_colours(s+[c])
options=[]
for j in [1,2,3]:
    for p in [h for h,i in enumerate(idx) if i in (0,j)]:
        for q in [h for h,i in enumerate(idx) if i<4 and i not in (0,j)]:
            options.append((4,8+j,p,q))
z=Counter()
for s in enumerate_colours([0,1,2,3]):
    needed={c for c,n in Counter(s).items() if n==3}
    assert any(len(S:={s[i]for i in opt})==4 and needed<=S for opt in options),s
    z[len(needed)]+=1
print('checked',sum(z.values()),dict(sorted(z.items())))
