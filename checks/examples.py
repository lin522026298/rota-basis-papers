"""Finite examples for papers 01, 02, 03 and 09. Python >=3.10, stdlib only."""
from itertools import combinations, product
from fractions import Fraction as F


def exchange_check():
    """Vámos V8: five forbidden pairs of blocks, each a circuit-hyperplane."""
    blocks = [{2*i, 2*i+1} for i in range(4)]
    forbidden = [blocks[i] | blocks[j] for i, j in combinations(range(4), 2)
                 if (i, j) != (2, 3)]
    def base(x):
        return len(set(x)) == 4 and set(x) not in forbidden
    rows = [(0, 2, 4, 6), (1, 3, 5, 7), (0, 1, 4, 7), (2, 3, 5, 6)]
    assert all(map(base, rows))
    rainbows = set(filter(base, product(*rows)))
    counts = []
    for i, row in enumerate(rows):
        edges = {tuple(sorted((a[i], b[i]))) for a, b in combinations(rainbows, 2)
                 if a[:i]+a[i+1:] == b[:i]+b[i+1:]}
        for j in range(1, 4):
            for side in combinations(row, j):
                assert any((x in side) != (y in side) for x, y in edges)
        counts.append(len(edges))
    print('01: Vamos rainbow bases and edge counts', len(rainbows), counts)


def estimates():
    """Worst-case inequalities used in the proof, with rational arithmetic."""
    h, t, lam, L = F(1, 10000), F(19, 1000), F(3, 100), 100
    assert (L*h + L*h*lam + h)/t < F(548, 1000)
    assert L*h/F(98, 100) < F(11, 1000)
    assert 8*(F(155, 10000) + lam + F(1, L)) < F(1, 2)
    k = F(100, 99) - 1 + h
    assert k < F(10203, 1000000)
    # A trimming step consumes an edge only at vertices in the other parts.
    assert min(1-k, 1-2*h, F(99,100)-2*h) > F(98,100)
    assert 1+k < F(1011,1000)
    assert F(1011,1000)-F(98,100) < F(98,100)/2
    assert F(98,100) == F(24,25) + F(1,50)
    print('02: rational bounds passed')


def partitions(left, r):
    if not left:
        yield ()
        return
    x = min(left)
    for other in combinations(sorted(left-{x}), r-1):
        group = frozenset((x,)+other)
        for tail in partitions(left-group, r):
            yield (group,)+tail


def common_check():
    """For Fano plus two free elements, try every capacity-one partition
    into three classes of size three on nine labels, using all 280 possible
    three-part decompositions as candidate common colourings.
    """
    parts = list(partitions(set(range(1, 10)), 3))
    assert len(parts) == 280
    def good(T):
        a, b, c = T
        return max(T) > 7 or (a ^ b ^ c) != 0
    paving = [p for p in parts if all(map(good, p))]
    counts = [sum(all(len(X & Y) == 1 for X in p for Y in q) for p in paving)
              for q in parts]
    assert min(counts) > 0
    print('03: Fano test, number of partners and minimum common partitions',
          len(parts), min(counts))
    opposite = [[(0, 1), (2, 3)], [(0, 2), (1, 3)], [(0, 3), (1, 2)]]
    assert not any(tree(X, 4) and tree(Y, 4)
                   for X in product(*opposite)
                   for Y in [[next(e for e in pair if e != x)
                              for pair, x in zip(opposite, X)]])
    print('03: two-colour obstruction passed')


def forest(edges, size):
    parent = list(range(size))
    def find(a):
        while a != parent[a]:
            a = parent[a]
        return a
    for a, b in edges:
        x, y = find(a), find(b)
        if x == y:
            return False
        parent[x] = y
    return True


def tree(edges, size):
    return len(edges) == size-1 and forest(edges, size)


def chow(n, b):
    # Internal path visits vertices 0,4,5,...,n. Match each edge to a
    # distinct label in its colour and in its ordinary tree.
    W = [0]+list(range(4, n+1))
    inside = list(zip(W, W[1:]))
    sets = [[(v, i) for v in W[:b-1]] + [ex]
            for i, ex in enumerate([(2, 3), (1, 3), (1, 2)], 1)]
    A, B, C = sets
    tags = inside*b
    colours = [A, C]
    offsets = [0]
    for j in range(n-2):
        length = b-1 if j < b else b
        start = offsets[-1]
        colours.append(tags[start:start+length]+([B[j]] if j < b else []))
        offsets.append(start+length)
    assert offsets[-1] == len(tags)
    assert all(len(p)==b and forest(p, n+1) for p in colours)
    parts = [[A[i], B[i], C[i]] for i in range(b-2)]
    parts += [[A[-1], A[-2], B[-2]], [B[-1], C[-1], C[-2]]]
    assert all(tree(inside+q, n+1) for q in parts)
    assert sorted(sum(colours, [])) == sorted(sum(parts, []) + tags)
    for q in product(*[[(0, i), row[-1]] for i,row in enumerate(sets, 1)]):
        if tree(q, 4):
            assert sum(0 not in e for e in q) % 2 == 0


if __name__ == '__main__':
    exchange_check()
    estimates()
    common_check()
    seen = 0
    for n in range(4, 51):
        for b in range(2, n-1):
            chow(n, b)
            seen += 1
    print('09: rank/width pairs checked', seen)
