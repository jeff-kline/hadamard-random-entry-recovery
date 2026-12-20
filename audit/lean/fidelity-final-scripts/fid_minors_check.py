"""Cross-check H(V) from the Z-kernel against the Pluecker formula sum(minors^2)/gcd(minors)^2,
and count strict / nontrivial cases of H(V^W)H(V+W) <= H(V)H(W) with V^W != 0, V,W incomparable."""
import random, sys
from itertools import combinations
from math import gcd
sys.argv = ['x', '7']
exec(open('fid_inputs_check.py').read().split('stats = dict')[0])
random.seed(7)
def plucker_H(M, m):
    d = len(M)
    mins = [int(det([[M[i][j] for j in cols] for i in range(d)])) for cols in combinations(range(m), d)]
    g = 0
    for x in mins: g = gcd(g, x)
    return F(sum(x*x for x in mins), g*g)
ok = strict = nontriv = 0
for _ in range(400):
    m = random.choice([3, 4])
    d = random.randint(1, m)
    V = rand_sub(m, d)
    assert H(V, m)[0] == plucker_H(V, m); ok += 1
    # V, W incomparable with nonzero intersection
    if m == 4:
        c = rand_vec(4)
        if not any(c): continue
        V2 = [c, rand_vec(4)]; W2 = [c, rand_vec(4)]
        if dimV(V2, 4) < 2 or dimV(W2, 4) < 2 or dimV(V2 + W2, 4) != 3: continue
        I = inter(V2, W2, 4); S = sup(V2, W2, 4)
        lhs = H(I, 4)[0] * H(S, 4)[0]; rhs = H(V2, 4)[0] * H(W2, 4)[0]
        assert lhs <= rhs; nontriv += 1; strict += lhs < rhs
print('plucker agreement', ok, 'nontrivial submod cases', nontriv, 'strict', strict)
