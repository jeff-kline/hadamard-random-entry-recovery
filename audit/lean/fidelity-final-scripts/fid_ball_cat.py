"""Low-dimensional sanity checks of BallEstimate and CatalogueEstimate (floating point for the
right-hand sides only; counts exact)."""
import math, itertools
c1 = 1 + 4 * (8 * math.pi * math.e + 12)
print('c1 =', c1)
# BallEstimate: G = D * Z^r inside Q^m (r = m), every rank-j sublattice has covolume >= D^j.
worst = None
for m in (1, 2, 3):
    for D in (1.0, 1.5, 2.0):
        for N in (0.1, 0.5, 1, 2, 4, 8):
            h = max(1.0, m / N)
            R = 2 * math.sqrt(N) / D  # radius in Z^m units
            b = int(R) + 1
            cnt = sum(1 for z in itertools.product(range(-b, b + 1), repeat=m)
                      if sum(x * x for x in z) * D * D <= 4 * N + 1e-12)
            lhs = math.log(max(1, cnt)); rhs = c1 * (N / D**2) * math.log(3 * h * D**2)
            assert lhs <= rhs
            ratio = lhs / rhs
            if worst is None or ratio > worst[0]: worst = (ratio, m, D, N, h, cnt)
print('ball: max lhs/rhs over grid', worst)
# hexagonal lattice scaled to D-weak stability: basis (1,0),(1/2, sqrt3/2) is irrational; use the
# rational lattice with basis (1,0),(1/2,1) (covol 1, shortest vector 1): D = 1.
B = [(1.0, 0.0), (0.5, 1.0)]
for N in (0.5, 1, 3, 10):
    h = max(1.0, 2 / N); r2 = 4 * N; b = int(2 * math.sqrt(N)) + 3
    cnt = 0
    for a in range(-3 * b, 3 * b + 1):
        for c in range(-3 * b, 3 * b + 1):
            x = a * B[0][0] + c * B[1][0]; y = a * B[0][1] + c * B[1][1]
            if x * x + y * y <= r2 + 1e-12: cnt += 1
    assert math.log(max(1, cnt)) <= c1 * N * math.log(3 * h)
print('ball: lattice (1,0),(1/2,1) ok')
# CatalogueEstimate: log dualBound at small parameters
def log_dualBound(n, k, w, R):
    s = 10 * (math.log(n) + 2); sr = 33 * math.exp(w) * math.sqrt(k)
    logC = math.log(1.5) + math.pi * s * s * sr * sr
    Nrow = math.ceil(R * math.sqrt(n)) + 1
    return math.log(k) + k * logC + k * math.log(4 * Nrow + 2)
for (n, k, w, R) in [(3, 1, 0, 1.01), (3, 2, 0, 1.01), (3, 4, 1, 2.0), (10, 3, 0.5, 5.0)]:
    tot = (2 * math.isqrt(n) + 1) ** n  # crude bound on all integer points of norm <= sqrt n
    print('catalogue', (n, k, w, R), 'log dualBound =', round(log_dualBound(n, k, w, R)),
          ' log(all points of Z^n, |z|^2<=n) <=', round(math.log(tot), 2))
