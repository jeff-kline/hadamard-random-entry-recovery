"""Exact checks of HeightData laws, QuotVol and DualVolIdentity in the model.

Model: H(V) = Gram determinant of a Z-basis of V cap Z^m.  All arithmetic in Fractions.
Single core, small sizes.
"""
import random
import sys
from fractions import Fraction as F
from itertools import combinations
from math import gcd

random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)


def det(M):
    n = len(M)
    if n == 0:
        return F(1)
    A = [[F(x) for x in r] for r in M]
    d = F(1)
    for c in range(n):
        p = next((r for r in range(c, n) if A[r][c] != 0), None)
        if p is None:
            return F(0)
        if p != c:
            A[c], A[p] = A[p], A[c]
            d = -d
        d *= A[c][c]
        for r in range(c + 1, n):
            f = A[r][c] / A[c][c]
            if f:
                A[r] = [a - f * b for a, b in zip(A[r], A[c])]
    return d


def dot(u, v):
    return sum(F(a) * F(b) for a, b in zip(u, v))


def gram(B):
    return det([[dot(u, v) for v in B] for u in B])


def rref_rank(rows, m):
    A = [[F(x) for x in r] for r in rows]
    rank = 0
    for c in range(m):
        p = next((r for r in range(rank, len(A)) if A[r][c] != 0), None)
        if p is None:
            continue
        A[rank], A[p] = A[p], A[rank]
        A[rank] = [x / A[rank][c] for x in A[rank]]
        for r in range(len(A)):
            if r != rank and A[r][c] != 0:
                f = A[r][c]
                A[r] = [a - f * b for a, b in zip(A[r], A[rank])]
        rank += 1
    return rank, A[:rank]


def nullspace(rows, m):
    """Rational basis of {x : r.x = 0 for r in rows}."""
    rank, R = rref_rank(rows, m) if rows else (0, [])
    piv = []
    for r in R:
        piv.append(next(i for i, x in enumerate(r) if x != 0))
    free = [i for i in range(m) if i not in piv]
    basis = []
    for f in free:
        x = [F(0)] * m
        x[f] = F(1)
        for r, p in zip(R, piv):
            x[p] = -r[f]
        basis.append(x)
    return basis


def int_row_basis(rows):
    """Z-basis of the Z-span of integer rows (row HNF by gcd steps)."""
    A = [list(map(int, r)) for r in rows if any(r)]
    if not A:
        return []
    m = len(A[0])
    out = []
    col = 0
    while A and col < m:
        nz = [r for r in A if r[col] != 0]
        z = [r for r in A if r[col] == 0]
        while len(nz) > 1:
            nz.sort(key=lambda r: abs(r[col]))
            p = nz[0]
            new = [p]
            for r in nz[1:]:
                q = r[col] // p[col]
                r2 = [a - q * b for a, b in zip(r, p)]
                (new if r2[col] != 0 else z).append(r2)
            nz = new
        if nz:
            out.append(nz[0])
        A = [r for r in z if any(r)]
        col += 1
    return out


def rat_row_basis(rows):
    """Z-basis of the Z-span of rational rows."""
    rows = [[F(x) for x in r] for r in rows]
    L = 1
    for r in rows:
        for x in r:
            L = L * x.denominator // gcd(L, x.denominator)
    B = int_row_basis([[int(x * L) for x in r] for r in rows])
    return [[F(x, L) for x in r] for r in B]


def int_kernel(K, m):
    """Z-basis of {x in Z^m : K x = 0}, via unimodular row ops on [K^T | I]."""
    k = len(K)
    rows = [[K[i][j] for i in range(k)] + [1 if t == j else 0 for t in range(m)] for j in range(m)]
    # reduce first k columns
    A = rows
    for col in range(k):
        nz = [r for r in A if r[col] != 0]
        z = [r for r in A if r[col] == 0]
        while len(nz) > 1:
            nz.sort(key=lambda r: abs(r[col]))
            p = nz[0]
            new = [p]
            for r in nz[1:]:
                q = r[col] // p[col]
                r2 = [a - q * b for a, b in zip(r, p)]
                (new if r2[col] != 0 else z).append(r2)
            nz = new
        # the pivot row (if any) is set aside; keep only rows with zero in this column
        A = z
    return [r[k:] for r in A]


def to_int_rows(rows):
    out = []
    for r in rows:
        r = [F(x) for x in r]
        L = 1
        for x in r:
            L = L * x.denominator // gcd(L, x.denominator)
        out.append([int(x * L) for x in r])
    return out


def Lam(Vbasis, m):
    """Z-basis of V cap Z^m, V = Q-span of Vbasis."""
    if not Vbasis:
        return []
    K = to_int_rows(nullspace(Vbasis, m))  # constraints cutting out V
    if not K:
        return [[1 if i == j else 0 for j in range(m)] for i in range(m)]
    return int_kernel(K, m)


def H(Vbasis, m):
    B = Lam(Vbasis, m)
    return gram(B), B


def dimV(B, m):
    return rref_rank(B, m)[0] if B else 0


def inter(V, W, m):
    cons = nullspace(V, m) + nullspace(W, m)
    return nullspace(cons, m) if cons else [[F(int(i == j)) for j in range(m)] for i in range(m)]


def sup(V, W, m):
    rows = V + W
    if not rows:
        return []
    return rref_rank(rows, m)[1]


def orth_basis(T, m):
    return nullspace(T, m) if T else [[F(int(i == j)) for j in range(m)] for i in range(m)]


def proj_away(T, x):
    """q_T x = x - p_T x, exact, T a list of independent rational vectors."""
    if not T:
        return [F(a) for a in x]
    G = [[dot(u, v) for v in T] for u in T]
    rhs = [dot(u, x) for u in T]
    n = len(T)
    A = [G[i] + [rhs[i]] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0)
        A[c], A[p] = A[p], A[c]
        A[c] = [v / A[c][c] for v in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]
                A[r] = [a - f * b for a, b in zip(A[r], A[c])]
    coef = [A[i][n] for i in range(n)]
    return [F(x[j]) - sum(coef[i] * T[i][j] for i in range(n)) for j in range(len(x))]


def rand_vec(m, b=3):
    return [random.randint(-b, b) for _ in range(m)]


def rand_sub(m, d):
    while True:
        B = [rand_vec(m) for _ in range(d)]
        if dimV(B, m) == d:
            return B


def inv(M):
    n = len(M)
    A = [[F(x) for x in M[i]] + [F(int(i == j)) for j in range(n)] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0)
        A[c], A[p] = A[p], A[c]
        A[c] = [v / A[c][c] for v in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]
                A[r] = [a - f * b for a, b in zip(A[r], A[c])]
    return [r[n:] for r in A]


def in_zspan(B, x):
    """Is x in the Z-span of independent rational rows B?"""
    n = len(B)
    if n == 0:
        return all(v == 0 for v in x)
    # solve c B = x by least squares on Gram (B independent)
    G = [[dot(u, v) for v in B] for u in B]
    rhs = [dot(u, x) for u in B]
    Gi = inv(G)
    c = [sum(Gi[i][j] * rhs[j] for j in range(n)) for i in range(n)]
    recon = [sum(c[i] * B[i][k] for i in range(n)) for k in range(len(x))]
    return recon == [F(v) for v in x] and all(ci.denominator == 1 for ci in c)


stats = dict(one_le=0, coord=0, submod=0, submod_eq=0, quot=0, dual=0, setchk=0)
for trial in range(250):
    m = random.choice([2, 3, 4])
    # (i) laws
    dV = random.randint(0, m)
    dW = random.randint(0, m)
    V = rand_sub(m, dV) if dV else []
    # make W share part of V half the time
    if V and random.random() < 0.5:
        k = random.randint(1, len(V))
        W = [list(map(int, v)) for v in V[:k]]
        extra = max(0, dW - k)
        W = W + [rand_vec(m) for _ in range(extra)]
        W = rref_rank(W, m)[1]
    else:
        W = rand_sub(m, dW) if dW else []
    HV, LV = H(V, m) if V else (F(1), [])
    HW, LW = H(W, m) if W else (F(1), [])
    assert HV.denominator == 1 and HV >= 1 and len(LV) == dimV(V, m) if V else True
    stats["one_le"] += 1
    I = inter(V, W, m) if (V and W) else []
    S = sup(V, W, m)
    HI = H(I, m)[0] if I else F(1)
    HS = H(S, m)[0] if S else F(1)
    assert HI * HS <= HV * HW, (m, V, W, HI, HS, HV, HW)
    stats["submod"] += 1
    if HI * HS == HV * HW:
        stats["submod_eq"] += 1
    # coordinate subspaces
    J = [j for j in range(m) if random.random() < 0.5]
    EJ = [[int(i == j) for i in range(m)] for j in J]
    assert (H(EJ, m)[0] if EJ else F(1)) == 1
    stats["coord"] += 1

    # (ii) QuotVol and (iv) DualVol: T <= V
    if not V:
        continue
    dT = random.randint(0, len(V))
    # T = span of random integer combinations of Lambda(V)
    while True:
        T = []
        for _ in range(dT):
            cf = [random.randint(-2, 2) for _ in LV]
            T.append([sum(cf[i] * LV[i][k] for i in range(len(LV))) for k in range(m)])
        if dimV(T, m) == dT:
            break
    HT = H(T, m)[0] if T else F(1)
    X = inter(V, orth_basis(T, m), m) if T else rref_rank(V, m)[1]
    dX = dimV(X, m) if X else 0
    assert dX == len(LV) - dT
    # Q(T,V) = q_T Lambda(V)
    imgs = [proj_away(T, b) for b in LV]
    QB = rat_row_basis(imgs)
    assert len(QB) == dX
    for q in QB:  # in V cap orth T
        assert all(dot(q, t) == 0 for t in T)
        assert dimV(rref_rank(V, m)[1] + [q], m) == len(LV)
    assert gram(QB) * HT == HV, (gram(QB), HV, HT)
    stats["quot"] += 1
    # Adual(V) cap X, computed independently: z = y X, need <z, b> in Z for b in Lambda(V)
    if dX == 0:
        # X = 0: Adual cap X = {0}; empty basis Gram 1; HT/HV must be 1
        assert HT == HV
        stats["dual"] += 1
        continue
    Gm = [[dot(b, x) for x in X] for b in LV]  # dimV x dX
    Br = rat_row_basis(Gm)  # Z-span of rows, a full-rank lattice in Q^dX
    assert len(Br) == dX
    Bi = inv(Br)  # columns: dual basis in y-coordinates
    Z = [[sum(Bi[i][j] * X[i][k] for i in range(dX)) for k in range(m)] for j in range(dX)]
    assert gram(Z) * HV == HT, (gram(Z), HT, HV)
    # set check: each z in Adual(V); random elements of Adual cap X lie in Z-span
    for z in Z:
        assert all(dot(z, b).denominator == 1 for b in LV)
    stats["dual"] += 1
    # set check for Q: random integer combination of Lambda(V), projected, lies in Z-span of QB
    cf = [random.randint(-3, 3) for _ in LV]
    x = [sum(cf[i] * LV[i][k] for i in range(len(LV))) for k in range(m)]
    assert in_zspan(QB, proj_away(T, x))
    stats["setchk"] += 1

print("seed", sys.argv[1] if len(sys.argv) > 1 else 1, stats)
