"""Run with Python 3. No dependencies. Checks A176187 for n = 0,...,999999."""
from collections import Counter
from functools import lru_cache
from math import isqrt


def factors(x):
    p = 2
    while p <= isqrt(x):
        if x % p == 0:
            yield p
            while x % p == 0:
                x //= p
        p = 3 if p == 2 else p + 2
    if x > 1:
        yield x


@lru_cache(maxsize=100000)
def step(n):
    if n == 0:
        return 1  # The trivial group modulo 1
    m = 2 * n + 1
    d = m
    for p in factors(m):
        d = d // p * (p - 1)
    # Euler's theorem gives an exponent. Strip every redundant factor.
    for p in factors(d):
        while d % p == 0 and pow(2, d // p, m) == 1:
            d //= p
    assert pow(2, d, m) == 1
    assert all(pow(2, d // p, m) != 1 for p in factors(d))
    return d


def census(limit):
    counts = Counter()
    peak = 0
    for start in range(limit):
        seen = {}
        n = start
        while n not in seen:
            seen[n] = len(seen)
            peak = max(peak, n)
            n = step(n)
        period = len(seen) - seen[n]
        if not counts[period]:
            print("First start:", start, "Cycle:", list(seen)[seen[n]:])
        counts[period] += 1
    print("Counts by period:", dict(sorted(counts.items())))
    print("Largest value visited:", peak)


if __name__ == "__main__":
    census(1_000_000)
