"""Floating-point screening formulas shared by the all-conductor search.

All margins returned here are exploratory screens, not Arb certificates.
Call configure(m,d,X) before using the functions.
"""

from __future__ import annotations

import math
import numpy as np

from quadratic_characters import character_values, euler_phi

PI = math.pi
M_COND = 0
D_CHAR = 0
X = 0.0
K = 0
AM = 0.0
PHI = 0
H = 200000
LN = np.log(np.arange(1, H + 1, dtype=float))
CHI = np.zeros(1, dtype=np.int8)
C0 = 0.0


def configure(m: int, d: int, x: float, max_sum: int = H,
              max_character_index: int | None = None) -> None:
    global M_COND, D_CHAR, X, K, AM, PHI, H, LN, CHI, C0
    M_COND, D_CHAR, X = int(m), int(d), float(x)
    K = math.floor(math.sqrt(M_COND * X / (4 * PI)))
    AM = 0.002 + math.log(M_COND) / 3800
    PHI = euler_phi(M_COND)
    H = max(100, int(max_sum))
    if len(LN) < H:
        LN = np.log(np.arange(1, H + 1, dtype=float))
    if max_character_index is None:
        max_character_index = H
    # The initial region-(b) screen only convolves coefficients through
    # D*M_hi (D=6 for P=5). Computing a full character table of length m for
    # every conductor would dominate the all-conductor scan. Store exactly
    # the residue range this screen can index.
    chi_len = min(M_COND - 1, max(1, int(max_character_index)))
    CHI = np.zeros(chi_len + 1, dtype=np.int8)
    CHI[1:] = character_values(D_CHAR, chi_len)
    C0 = 3.33 * math.sqrt(M_COND)


def primes_at_most(limit: int) -> list[int]:
    out = []
    for n in range(2, limit + 1):
        if all(n % p for p in range(2, math.isqrt(n) + 1)):
            out.append(n)
    return out


def xm(n: int, t: float) -> float:
    return 4 * PI * n * n / M_COND - PI * t / 4


def params(t: float, y: float, lo: float):
    q = M_COND * lo / (4 * PI)
    sig = (1 + y) / 2 + t / 4 * math.log(q) - (3 + y) * t / (2 * lo * lo)
    g = math.exp(AM * y) * q ** (-y / 2)
    kap = t * y / (2 * (lo - 2))
    return sig, g, kap


def tail_sum(t: float, s: float, L: int, N: int) -> float:
    if N <= L:
        return 0.0
    a, b = math.log(L), math.log(N)
    ans = max(math.exp((1 - s) * a + t * a * a / 4),
              math.exp((1 - s) * b + t * b * b / 4)) * (b - a)
    if s < t * b / 2:
        ans += math.exp(-s * b + t * b * b / 4)
    return ans


def sum_bound(t: float, s: float, N: int, character: bool = False) -> float:
    k = min(N, H)
    logs = LN[:k]
    values = np.exp(t * logs * logs / 4 - s * logs)
    if character:
        values *= np.abs(CHI[np.arange(1, k + 1) % M_COND])
    return float(np.sum(values)) + tail_sum(t, s, k, N)


def product(t: float, y: float, P: int):
    primes = [p for p in primes_at_most(P) if M_COND % p]
    sig, _, _ = params(t, y, X)
    u = [math.exp(t / 4 * math.log(p) ** 2 - sig * math.log(p)) for p in primes]
    divs = [(1, 1.0)]
    for p in primes:
        bp = math.exp(t / 4 * math.log(p) ** 2)
        divs += [(d * p, -a * bp) for d, a in divs.copy()]
    return dict(L=math.prod(1 - v for v in u), U=math.prod(1 + v for v in u),
                angle=sum(math.asin(v) for v in u), divs=sorted(divs, reverse=True),
                D=math.prod(primes))


def c_error(t: float, y: float, lo: float, hi: float) -> float:
    qlo, qhi = M_COND * lo / (4 * PI), M_COND * hi / (4 * PI)
    a, b = math.log(qlo), math.log(qhi)
    Tp = lo / 2 + PI * t / 8
    D0 = lo / 2 - 1.25
    V = math.sqrt(Tp / 7.49) - 1.5
    ers = C0 * math.expm1(25 / (12 * (lo - 2.5)))
    ers += 167 * (2 * PHI / 5) / (8 * V) * math.exp(4 / (lo - 2.5))
    pref = (M_COND * Tp / (2 * PI)) ** (-(1 + y) / 4)
    pref *= math.exp(-t * a * a / 16 + (math.sqrt(b * b + PI * PI / 4) / 4 + 1.54) / (lo - 2.5))
    return pref * (2 * C0 + 2 * ers)


def analytic_error(t: float, y: float, lo: float, hi: float, N: int) -> float:
    sig, g, kap = params(t, y, lo)
    ell = max(math.log(M_COND * hi / (4 * PI)),
              abs(math.log(M_COND * lo / (4 * PI)) - 2 * math.log(N)))
    d = (t * t * ell * ell / 16 + math.log(M_COND) / 2250 + 1.3) / (lo - 2.5)
    ab = math.expm1(d) * (sum_bound(t, sig, N)
                          + g * math.exp(kap * math.log(N)) * sum_bound(t, sig - y, N))
    return ab + c_error(t, y, lo, hi)


def bottom(t: float, y: float, P: int, Mlo: int, Mhi: int, prod=None):
    prod = prod or product(t, y, P)
    lo, hi = max(X, xm(Mlo, t)), xm(Mhi + 1, t)
    sig, r, kap = params(t, y, lo)
    size = min(H, prod["D"] * Mhi)
    beta, alpha = np.zeros(size + 1), np.zeros(size + 1)
    for d, lam in prod["divs"]:
        k = np.arange(1, min(Mlo, size // d) + 1, dtype=np.int64)
        l = LN[:len(k)]
        v = CHI[(d * k) % M_COND] * lam * np.exp(t * l * l / 4)
        beta[d * k] += v
        alpha[d * k] += v * np.exp(y * l)
    c = (1 - r) / (1 + r)
    vmax = np.maximum(np.abs(beta - r * alpha), c * np.abs(beta + r * alpha))
    for d, lam in prod["divs"]:
        k = np.arange(Mlo + 1, min(Mhi, size // d) + 1, dtype=np.int64)
        if not len(k):
            continue
        l = LN[Mlo:Mlo + len(k)]
        idx = d * k
        v = CHI[idx % M_COND] * lam * np.exp(t * l * l / 4)
        beta[idx] += v
        alpha[idx] += v * np.exp(y * l)
        vmax[idx] = np.maximum(vmax[idx], np.maximum(np.abs(beta[idx] - r * alpha[idx]),
                                                     c * np.abs(beta[idx] + r * alpha[idx])))
    terms = float(np.sum(vmax[2:] * np.exp(-sig * LN[1:size])))
    rest = 0.0
    if size < prod["D"] * Mhi:
        for d, lam in prod["divs"]:
            L = size // d
            if L == 0:
                # The finite convolution table ends before the first multiple
                # of this large divisor. Bound its entire k=1..Mhi tail
                # directly; tail_sum uses log(L), so it is only defined for
                # a positive lower endpoint.
                rest += abs(lam) * d ** (-sig) * (
                    sum_bound(t, sig, Mhi) + r * sum_bound(t, sig - y, Mhi)
                )
            else:
                rest += abs(lam) * d ** (-sig) * (tail_sum(t, sig, L, Mhi)
                                                   + r * tail_sum(t, sig - y, L, Mhi))
    F = 1 - r - terms - rest
    Z = prod["U"] * r * math.expm1(kap * math.log(Mhi)) * sum_bound(t, sig - y, Mhi)
    eps = analytic_error(t, y, lo, hi, Mhi)
    return dict(F=F, Z=Z, error=eps, margin=F - Z - prod["U"] * eps,
                rest=rest, Mlo=Mlo, Mhi=Mhi, sigma=sig, r=r)


def sector(prod, Q):
    if not 0 <= Q < 1 or prod["angle"] + math.asin(Q) >= PI:
        return -1.0
    return prod["L"] * (1 - Q) * math.cos(max(0, prod["angle"] + math.asin(Q) - PI / 2))


def top(t: float, y: float, prod, Mlo: int, Mhi: int):
    lo, hi = max(X, xm(Mlo, t)), xm(Mhi + 1, t)
    sig, g, kap = params(t, 1, lo)
    nu = M_COND * t / 16
    Q = sum_bound(t, sig, Mhi, True) - 1
    Q += g * sum_bound(t, sig - 1 - kap, Mlo, True)
    Q += math.exp(AM) / math.sqrt(1 - nu / Mlo ** 2) * tail_sum(t, sig - kap, Mlo, Mhi)
    eps = analytic_error(t, 1, lo, hi, Mhi)
    return dict(Q=Q, margin=sector(prod, Q) - prod["U"] * eps, error=eps)


def far_tail(t: float, y: float, M: int, prod):
    x = xm(M, t)
    l, lk = math.log(M), math.log(K)
    rho = t / 4 * math.log1p(PI * t / (4 * x)) + 2 * t / x ** 2
    kap = t / (2 * (x - 2))
    G = math.exp(AM) * math.sqrt(1 + PI * t / (4 * x))
    sp = (1 + y) / 2 + t * l / 2 - rho
    sm = sp - y - kap
    logs = LN[:K]
    ap = float(np.sum(np.exp(t * logs * logs / 4 - sp * logs)))
    am = G * M ** (-y) * float(np.sum(np.exp(t * logs * logs / 4 - sm * logs)))
    bp, bm = tail_sum(t, sp, K, M), G * M ** (-y) * tail_sum(t, sm, K, M)
    Q = ap + am + bp + bm - 1
    monotone = rho + kap < (1 - y) / 2 and 1 / (l - lk) <= min(t * lk / 2, sm + y - 1)
    ell = math.log(M_COND * x / (4 * PI))
    d = (t * t * ell * ell / 16 + math.log(M_COND) / 2250 + 1.3) / (x - 2.5)
    eps = math.expm1(d) * (Q + 1) + c_error(t, y, x, x)
    return dict(M1=M, X1=x, Q=Q, errors=eps, monotone=bool(monotone),
                margin=sector(prod, Q) - prod["U"] * eps)


def choose_tail(t: float, y: float, prod, margin_target: float = 0.0):
    M = K * 2
    while M < 10 ** 16:
        v = far_tail(t, y, M, prod)
        if v["monotone"] and v["margin"] > margin_target:
            return v
        M = math.ceil(M * 1.3)
    return None
