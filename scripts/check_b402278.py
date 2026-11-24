"""Recompute the continued fraction of C_Collatz in data/b402278.txt, exactly, in two independent ways.

C_Collatz = 1 - Sum_{n>=1} 2^(-floor(n log2 3)) = [0; 3, 2, 36, 2056, 70368878395648, 524288, ...] is OEIS A402278
(published 23 November 2026); data/b402278.txt holds the same terms a(0)..a(8) as the OEIS b-file.

1. From the series, with integers only. Summing the terms with exponent e <= K gives an upper bound for C, and the
   same minus a bound on the tail gives a lower bound; both are dyadic rationals. Two numbers whose expansions begin
   with the same partial quotients enclose only numbers that begin with them too, so a partial quotient counts only
   while both expansions agree (and the last agreed one is dropped).
2. From the formula of the entry (Adams and Davison 1977), a(n) = (2^p(n) - 2^p(n-2)) / (2^p(n-1) - 1) for n >= 2,
   p = A005663, the numerators 1, 2, 3, 8, 19, 65, 84, ... of the convergents to log2 3. The convergents are found
   here by comparing powers of 2 and 3, never by a logarithm, and every division must be exact.

a(9) has 7127 decimal digits; its size is checked too, though it is not in the file.

    python scripts/check_b402278.py
"""
import os
import sys

TERMS = 9
LAST_DIGITS = 7127            # of a(9), as the entry's comment says
K = 200000                    # enough to certify a(0)..a(9) from the series

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def bounds():
    """Lower and upper bound of C * 2^top, top one more than the first exponent above K."""
    exps, p = [], 1
    while True:
        p *= 3
        e = p.bit_length() - 1             # 2^e <= 3^n < 2^(e+1)
        if e > K:
            break
        exps.append(e)
    top = e + 1
    marks = bytearray(top // 8 + 1)        # the exponents are distinct: the sum is one bit per exponent
    for x in exps:
        b = top - x
        marks[b >> 3] |= 1 << (b & 7)
    hi = (1 << top) - int.from_bytes(marks, "little")
    return hi - 4, hi, 1 << top            # the tail is at most 2 * 2^-e = 4 * 2^-top


def expansion(num, den, count):
    out = []
    while den and len(out) < count:
        q, r = divmod(num, den)
        out.append(q)
        num, den = den, r
    return out


def from_series(count):
    lo, hi, den = bounds()
    a, b = expansion(lo, den, count + 3), expansion(hi, den, count + 3)
    k = 0
    while k < min(len(a), len(b)) and a[k] == b[k]:
        k += 1
    if k - 1 < count:
        sys.exit(f"only {max(0, k - 1)} partial quotients are certified; raise K")
    return a[:count]


def numerators(count):
    """The first `count` numerators of the convergents to log2 3, by the comparisons of the Euclidean algorithm on
    powers: a partial quotient is the largest c with u^c <= v, written with exponents of 2 and 3 only."""
    def below(p, q):                       # p/q < log2 3  <=>  2^p < 3^q (never equal for p, q > 0)
        return (1 << p) < 3 ** q
    p0, q0, p1, q1 = 0, 1, 1, 0            # the two fractions before the first convergent
    out, under = [], True                  # the convergents lie below, above, below, ... log2 3
    while len(out) < count:
        c = 0
        while True:                        # next convergent: the largest c that stays on the same side
            p, q = p0 + (c + 1) * p1, q0 + (c + 1) * q1
            if q == 0 or below(p, q) != under:
                break
            c += 1
        p0, q0, p1, q1 = p1, q1, p0 + c * p1, q0 + c * q1
        out.append(p1)
        under = not under
    return out


def from_formula(count):
    p = numerators(count)
    out = [0, 3]                           # a(0) and a(1); the formula starts at n = 2
    for n in range(2, count):
        q, r = divmod(2 ** p[n] - 2 ** p[n - 2], 2 ** p[n - 1] - 1)
        if r:
            sys.exit(f"the formula does not divide exactly at n = {n}")
        out.append(q)
    return out


def digits(v):
    """Number of decimal digits of v >= 1, without converting a large integer to a string."""
    d = max(1, (v.bit_length() - 1) * 30102 // 100000)
    while v >= 10 ** d:
        d += 1
    while d > 1 and v < 10 ** (d - 1):
        d -= 1
    return d


def main():
    series, formula = from_series(TERMS + 1), from_formula(TERMS + 1)
    if series != formula:
        n = next(i for i in range(TERMS + 1) if series[i] != formula[i])
        sys.exit(f"the series and the formula differ at a({n})")
    if digits(series[TERMS]) != LAST_DIGITS:
        sys.exit(f"a({TERMS}) has {digits(series[TERMS])} digits, not {LAST_DIGITS}")
    path = os.path.join(ROOT, "data", "b402278.txt")
    with open(path, encoding="utf-8") as fh:
        rows = [line.split() for line in fh if line.strip() and not line.startswith("#")]
    bad = [r for r in rows if len(r) != 2 or not r[0].isdigit() or not r[1].isdigit()]
    if bad:
        sys.exit(f"malformed lines in data/b402278.txt: {bad[:3]}")
    if [int(r[0]) for r in rows] != list(range(TERMS)):
        sys.exit(f"the indices must be 0..{TERMS - 1}, one per line")
    for r, want in zip(rows, series):
        if int(r[1]) != want:
            sys.exit(f"a({r[0]}) in the file is not the value recomputed exactly")
    print(f"ok  data/b402278.txt: a(0)..a({TERMS - 1}) recomputed from the series and from the formula; "
          f"a({TERMS}) has {LAST_DIGITS} digits")


if __name__ == "__main__":
    main()
