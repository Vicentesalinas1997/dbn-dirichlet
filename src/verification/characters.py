"""Real primitive Dirichlet characters, indexed by fundamental discriminant."""

from __future__ import annotations

import math


def fundamental_discriminants(max_conductor: int):
    """Yield (conductor, d), where d is fundamental and |d| is the conductor.

    A conductor may occur twice (both signs of d) when d=+/-4q is
    fundamental.  The output is sorted by conductor and then discriminant.
    """
    if max_conductor < 3:
        return
    squarefree = bytearray(b"\x01") * (max_conductor + 1)
    # 0 is not squarefree, while 1 is squarefree.  Keeping index 1 set is
    # necessary to enumerate the fundamental discriminant d=-4 (m=4).
    squarefree[0] = 0
    for p in range(2, math.isqrt(max_conductor) + 1):
        if squarefree[p]:
            p2 = p * p
            squarefree[p2::p2] = b"\x00" * (((max_conductor - p2) // p2) + 1)

    for m in range(3, max_conductor + 1):
        if m & 1:
            if squarefree[m]:
                yield m, (m if m % 4 == 1 else -m)
            continue
        if m % 4:
            continue
        q = m // 4
        if q > max_conductor or not squarefree[q]:
            continue
        if q % 4 == 1:
            yield m, -m
        elif q % 4 == 2:
            yield m, m
            yield m, -m
        elif q % 4 == 3:
            yield m, m


def _factor_primes(n: int) -> list[int]:
    factors = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            factors.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        factors.append(n)
    return factors


def kronecker(d: int, n: int) -> int:
    """Kronecker symbol (d/n), implemented with quadratic reciprocity."""
    if n == 0:
        return 1 if abs(d) == 1 else 0
    if n == -1:
        return 1 if d >= 0 else -1
    if n < 0:
        return kronecker(d, -1) * kronecker(d, -n)
    if n == 1:
        return 1

    sign = 1
    if d < 0:
        # (-1/n), with the Kronecker convention at even n.
        odd = n
        while odd % 2 == 0:
            odd //= 2
        if odd % 4 == 3:
            sign = -sign
        d = -d

    # Factor powers of 2 in the denominator.
    k = 0
    odd_n = n
    while odd_n % 2 == 0:
        odd_n //= 2
        k += 1
    if k:
        if d % 2 == 0:
            return 0
        symbol_2 = 1 if d % 8 in (1, 7) else -1
        if k % 2:
            sign *= symbol_2
    if odd_n == 1:
        return sign

    # Jacobi(d, odd_n), using the standard reciprocity algorithm.
    a, b = d % odd_n, odd_n
    jacobi = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if b % 8 in (3, 5):
                jacobi = -jacobi
        a, b = b, a
        if a % 4 == 3 and b % 4 == 3:
            jacobi = -jacobi
        a %= b
    if b != 1:
        return 0
    return sign * jacobi


def character_values(d: int, nmax: int):
    """Vectorized values chi_d(n)=(d/n), for n=1,...,nmax (NumPy array)."""
    import numpy as np

    n = np.arange(1, nmax + 1, dtype=np.int64)
    odd_n = n.copy()
    twos = np.zeros(nmax, dtype=np.int8)
    even = (odd_n % 2 == 0)
    while np.any(even):
        twos[even] += 1
        odd_n[even] //= 2
        even = (odd_n % 2 == 0)

    value = np.ones(nmax, dtype=np.int8)
    abs_d = abs(d)
    if d < 0:
        value[(odd_n % 4) == 3] *= -1
    if abs_d % 2 == 0:
        # A fundamental discriminant divisible by 4 has exactly one factor 2
        # in its squarefree part; its Kronecker character vanishes on even n.
        value[twos > 0] = 0
        q = abs_d // 4
        if d < 0:
            q = -q
        if q % 2 == 0:
            # (2/n) for odd n is determined by n modulo 8.
            r = odd_n % 8
            value *= np.where(np.isin(r, [1, 7]), 1, -1).astype(np.int8)
            value[twos > 0] = 0
            q //= 2
    else:
        q = abs_d

    # For odd prime factors p of the numerator, apply reciprocity and then
    # evaluate the Legendre symbol (odd_n/p) by Euler's criterion.
    for p in _factor_primes(abs(q)):
        if p == 2:
            r = odd_n % 8
            value *= np.where(np.isin(r, [1, 7]), 1, -1).astype(np.int8)
            continue
        legendre_table = np.zeros(p, dtype=np.int8)
        for residue in range(1, p):
            legendre_table[residue] = 1 if pow(residue, (p - 1) // 2, p) == 1 else -1
        leg = legendre_table[odd_n % p]
        if p % 4 == 3:
            leg[(odd_n % 4) == 3] *= -1
        if np.any(twos):
            symbol_2 = 1 if p % 8 in (1, 7) else -1
            leg *= np.where((twos % 2) == 1, symbol_2, 1).astype(np.int8)
        value *= leg
    return value


def parity_a(d: int) -> int:
    """a=(1-chi_d(-1))/2; for a fundamental discriminant chi_d(-1)=sgn(d)."""
    return 0 if d > 0 else 1


def euler_phi(n: int) -> int:
    result = n
    p = 2
    x = n
    while p * p <= x:
        if x % p == 0:
            result -= result // p
            while x % p == 0:
                x //= p
        p += 1
    if x > 1:
        result -= result // x
    return result
