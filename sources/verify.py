"""Checks for the write-only / erase capacity laws of causal scalar-gated linear attention.
Exact and numerical checks of the identities, exponents and constants used in proof.md, plus seeded Monte
Carlo diagnostics of the two steering mechanisms. The theorems are asymptotic: these checks support the
proof and do not replace it."""
import itertools, math, sys
from fractions import Fraction as Fr
import numpy as np
fails = []
def check(name, ok, info=""):
    print(("PASS " if ok else "FAIL ") + name + (" | " + str(info) if info != "" else ""))
    if not ok: fails.append(name)
ln2 = math.log(2)

# 1. Write steering: E[(v^T G k) v k^T] = G/(rd), exactly, on a product of 2-designs (+-e_a)
def write_identity(r, d):
    G = [[Fr((3*a + 5*b*b + 1) % 11 - 5, 7) for b in range(d)] for a in range(r)]
    E = [[Fr(0)]*d for _ in range(r)]
    for a in range(r):
        for b in range(d):
            for s in (1, -1):
                for t in (1, -1): E[a][b] += (s*t*G[a][b])*s*t*Fr(1, 4*r*d)
    return all(E[a][b] == G[a][b]/(r*d) for a in range(r) for b in range(d))
check("write steering identity (exact)", all(write_identity(r, d) for r in (2, 3, 5) for d in (2, 4, 7)))

# 2. Erase steering: E[(d(d+2)/2 k^T K k - d/2 tr K) k k^T] = K, exactly, on the E8 roots (a spherical 7-design)
def e8():
    R = []
    for i, j in itertools.combinations(range(8), 2):
        for s in (2, -2):
            for t in (2, -2):
                x = [0]*8; x[i] = s; x[j] = t; R.append(x)
    R += [list(x) for x in itertools.product((1, -1), repeat=8) if np.prod(x) == 1]
    return R                                   # integer vectors of squared length 8
R8 = e8(); ok = len(R8) == 240 and all(sum(a*a for a in x) == 8 for x in R8)
for seed in (0, 1):
    g = np.random.default_rng(seed); B = g.integers(-5, 6, (8, 8)); K = (B + B.T).tolist(); d = 8
    tr = sum(K[a][a] for a in range(d)); E = [[Fr(0)]*d for _ in range(d)]
    for x in R8:
        b = Fr(d*(d+2), 2)*Fr(sum(x[a]*K[a][c]*x[c] for a in range(d) for c in range(d)), 8) - Fr(d*tr, 2)
        for a in range(d):
            for c in range(d): E[a][c] += b*Fr(x[a]*x[c], 8)/240
    ok &= all(E[a][c] == K[a][c] for a in range(d) for c in range(d))
check("erase steering identity (exact, E8 design)", ok)

# 3. The erase drift: A = (1-beta/d)(I-H)^(1/T) has A^T = (1-beta/d)^T (I-H), and |K'|_F <= 2|H|_F/T
g = np.random.default_rng(3); ok = True
for d, T, beta in ((12, 40, .1), (20, 300, .02)):
    B = g.standard_normal((d, d)); H = B + B.T; H *= .4/np.linalg.norm(H)
    w, U = np.linalg.eigh(H); A = (1 - beta/d)*(U*(1 - w)**(1/T))@U.T
    ok &= np.linalg.norm(np.linalg.matrix_power(A, T) - (1 - beta/d)**T*(np.eye(d) - H)) < 1e-10
    ok &= np.linalg.norm(np.eye(d) - A - beta/d*np.eye(d)) <= 2*np.linalg.norm(H)/T
check("matrix-root drift", ok)

# 4. Exponents (base Q) of every size estimate of Section 3.2, over aspect ratios, delta, both modes, all T
def sizes(rho, dl, mode):
    xr, xd = rho/(1 + rho), 1/(1 + rho); kap = min(xr, xd)
    c = min((dl/100)**2/2, kap/10); s = c/100
    mu = xr/2 if mode == "W" else max(xd, xr - xd)/2
    bad = []
    def neg(tag, x):
        if not x < -1e-12: bad.append((tag, x))
    T1, TE = 1 - c/8, mu + dl/6
    neg("T_E vs T_1", TE + 1/3 - T1); neg("epoch 1 is a write epoch", xr - mu - T1)
    neg("A_1", 1 + 1 - c/2 - 2*T1); neg("B^2 G errors", c/8 - c/2); neg("B^2/sqrt n", c/8 - kap/2); neg("B^4 vs m/n", c/4 - max(xr, xd))
    for T in np.linspace(TE, T1, 60):
        Tp = min(T + dl/24, T1); N = Tp - dl/2 - mu; N1 = max(0, N)   # exponents of N_e and 1+N_e
        neg("N/Q", N - 1)
        if mode == "W" or T >= xr - mu:
            A2 = 1 + s + N1 - 2*T
            neg("A^2 vs d", A2 - xd); neg("T A^2 vs m", T + A2 - 1); neg("Gamma^2 vs m", s + N1 - 1)
        else:
            neg("N/d", N - xd); neg("eta^2", s + N1 - xd); neg("a^2", xd + s + N1 - 2*T)
            neg("beta^2 T/d", s + N1 - T); neg("T/r", T - xr)
    neg("last epoch", TE - mu - dl/2)
    return bad
bad = []
for rho in np.concatenate([np.linspace(.05, 1, 20), np.linspace(1.02, 8, 60)]):
    for dl in (.005, .02, .1, .25, .5):
        bad += sizes(rho, dl, "W")
        if rho > 1: bad += sizes(rho, dl, "E")
check("Section 3 size exponents (both modes)", not bad, bad[:3])

# 5. Constants in the tail bounds of Section 3
ok = True
for dl in [Fr(k, 200) for k in range(1, 101)]:
    d1 = dl/100; D = math.ceil(20/dl)
    ok &= (1 - 11*d1)**2/(1 + d1)/(1 - dl) >= 1 + dl/2
    ok &= (1 - 11*d1)**2/(1 + 2*d1)/(1 - dl) >= 1 + dl/2
    ok &= 1 - dl*D/2 <= -9 and d1**2/(1 + d1) >= d1**2/2 and 1/Fr(math.ceil(24/dl)) <= dl/24
ok &= -5 + 25/10 == -2.5
check("Section 3 tail constants", ok)

# 6. Constants in the ceiling (Section 4)
ok = True
for dl in np.linspace(.005, 1, 200):
    eta = dl/100
    ok &= (1 + 7*eta)/(1 + dl/2) <= 1 - dl/4 and (1 + eta)*(1 + 3*eta) <= 1 + 6*eta and dl/8 - dl/16 > 0
for eta in np.linspace(1e-4, 1/12, 200):
    ok &= 1 + eta - 3*eta**2 >= 1 + .75*eta - 1e-15 and (1 + eta/16 + eta/8)**2 < 1 + .75*eta and 20*(1 - eta) - 1 > 9
ok &= math.sqrt(1.5) + .5 < 3 and 45*1.5 <= 70 and 70/1000 < 1/3 and 3/20 < 1/3 and math.log(5)/16 + 1/4 < 1
check("Section 4 constants", ok)

# 7. Phase diagram
lam = lambda p: p if p <= 1 else max(1, p - 1)
wr = lambda p: 1/(3*p + 2); up = lambda p: 1/(2*(1 + p) + min(p, 1)); lo = lambda p: 1/(2*(1 + p) + lam(p))
P = np.linspace(.01, 30, 3000); ok = True
for p in P:
    ok &= wr(p) <= lo(p) + 1e-15 <= up(p) + 2e-15
    ok &= (abs(lo(p) - up(p)) < 1e-15) == (p <= 2) and (lo(p) > wr(p) + 1e-15) == (p > 1)
    if 1 < p <= 2: ok &= abs(lo(p)/wr(p) - (3*p + 2)/(2*p + 3)) < 1e-12
    if p > 2: ok &= abs(lo(p)/wr(p) - (3*p + 2)/(3*p + 1)) < 1e-12
check("phase diagram; gain 8/7 at r = d^2", ok and abs(lo(2)/wr(2) - 8/7) < 1e-12)
check("M_write > (4/(3 log 2)) M_causal", abs(4/(3*ln2) - 1.9235) < 1e-4 and all(wr(p)*(1 + p)*4/ln2 > 4/(3*ln2) for p in P))

# 8. Sphere MGF bounds by quadrature
def quad(n, N=20001):
    x = np.linspace(-1, 1, N)[1:-1]; w = np.exp((n - 3)/2*np.log1p(-x*x)); return x, w/w.sum()
ok = True
for n in (4, 10, 50, 400):
    x, w = quad(n); Z = n*x*x
    ok &= all((w*np.exp(t*Z)).sum() <= (1 - 2*t)**-.5 + 1e-6 for t in (.05, .125, .25, .4))
    ok &= all((w*np.exp(-t*Z)).sum() <= math.exp(-t + 1.5*t*t) + 1e-6 for t in (.1, .5, 1, 3))
    ok &= all((w*np.exp(l*x)).sum() <= math.exp(l*l/2/n) + 1e-6 for l in (.5, 2, 10))
check("sphere MGF bounds", ok)

# 9. Monte Carlo: both steering mechanisms move the memory as predicted
def unit(g, n, p):
    x = g.standard_normal((n, p)); return x/np.linalg.norm(x, axis=1, keepdims=True)
r, d, T = 6, 8, 400000; g = np.random.default_rng(7); G = 2*np.outer(unit(g, 1, r)[0], unit(g, 1, d)[0])
v, k = unit(g, T, r), unit(g, T, d); fb = -(r*d/T)*np.einsum('ti,ij,tj->t', v, G, k)
e = np.linalg.norm((v*fb[:, None]).T@k + G); check("write feedback sums to -G up to sampling error", e < .1, round(float(e), 4))
def erase(seed, d=200, r=800, T=300, beta=.25, npairs=3):
    g = np.random.default_rng(seed); n = 5000; V, K = unit(g, n, r), unit(g, n, d); S = V.T@K; late = unit(g, 400, r)
    D = late@S@K.T; J, I = np.unravel_index(np.argsort(-D.ravel())[:npairs], D.shape); U = late@S; H = np.zeros((d, d))
    for j, i in zip(J, I):
        u = U[j]/(U[j]@U[j])*D[j, i]; H += np.outer(u, K[i]) + np.outer(K[i], u)
    w, Z = np.linalg.eigh(H); KK = np.eye(d) - (1 - beta/d)*(Z*(1 - w)**(1/T))@Z.T; Pm = np.eye(d)
    for x in unit(g, T, d):
        b = min(max(d*(d + 2)/2*(x@KK@x) - d/2*np.trace(KK), 0), 1); Pm -= b*np.outer(Pm@x, x)
    D2 = late@S@Pm@K.T; M = np.ones(D.shape, bool); M[J, I] = False
    return D[J, I].mean(), D2[J, I].mean(), np.abs(D2 - D)[M].std()
o = np.mean([erase(s) for s in range(3)], 0)
check("erase feedback removes targeted readouts, others barely move", o[1] < .45*o[0] and o[2] < .1,
      "targeted %.3f -> %.3f, spread of other changes %.3f" % tuple(o))
print("ALL CHECKS PASSED" if not fails else f"FAILED: {fails}"); sys.exit(bool(fails))
