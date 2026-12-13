"""Numerical sanity check of the values transcribed from Bach (1990) and of the
numerical facts used in the Lean proof. This is a check, not a proof: it uses
mpmath floating point and a finite range of t.

Run: uv run --with mpmath python checks/bach_values.py
"""
import math
from mpmath import mp, mpf, digamma, zeta, euler, pi, log, sqrt, diff

mp.dps = 40

def sieve_psi(N):
    """Chebyshev psi(n) for n = 0..N as floats (sum of log p over prime powers <= n)."""
    lam = [0.0] * (N + 1)
    is_p = bytearray([1]) * (N + 1)
    is_p[0:2] = b"\x00\x00"
    for p in range(2, N + 1):
        if is_p[p]:
            for k in range(p * p, N + 1, p):
                is_p[k] = 0
            lp = math.log(p)
            q = p
            while q <= N:
                lam[q] = lp
                q *= p
    psi = [0.0] * (N + 1)
    s = 0.0
    for n in range(N + 1):
        s += lam[n]
        psi[n] = s
    return psi

ok = True
def report(name, cond, detail):
    global ok
    ok &= cond
    print(f"[{'ok' if cond else 'FAIL'}] {name}: {detail}")

# Lemma 6.3, A = 1.03883 (Rosser-Schoenfeld (3.35)): psi(t) <= A t for all t > 0.
# psi is constant on [n, n+1), so sup over t in [n, n+1) of psi(t)/t is psi(n)/n.
N = 10**7
psi = sieve_psi(N)
best = max(range(1, N + 1), key=lambda n: psi[n] / n)
report("A = 1.03883: max psi(n)/n, 1 <= n <= 1e7", psi[best] / best <= 1.03883,
       f"{psi[best] / best:.8f} at n = {best}")

# Lemma 6.3, B = 2.05282 (not assumed in Lean; transcribed only): psi(x) > x - B sqrt(x), x <= 1e8.
# Checked at the left limits psi(n-1) vs n - B sqrt(n) for 2 <= n <= 1e7 (the binding points).
worst = min(range(2, N + 1), key=lambda n: psi[n - 1] - (n - 2.05282 * math.sqrt(n)))
report("B = 2.05282 (informational): min psi(n-) - (n - B sqrt n), n <= 1e7",
       psi[worst - 1] - (worst - 2.05282 * math.sqrt(worst)) > 0,
       f"{psi[worst - 1] - (worst - 2.05282 * math.sqrt(worst)):.6f} at n = {worst}")

# Digamma values used in t(x) at a = 1/2: (a + beta + 1)/2 = 3/4 (beta = 0), 5/4 (beta = 1).
g = euler
psi34 = -g + pi / 2 - 3 * log(2)
psi54 = -g - pi / 2 - 3 * log(2) + 4
report("psi(3/4) = -gamma + pi/2 - 3 log 2", abs(digamma(mpf(3) / 4) - psi34) < mpf(10)**-30,
       f"{digamma(mpf(3)/4)}")
report("psi(5/4) = -gamma - pi/2 - 3 log 2 + 4", abs(digamma(mpf(5) / 4) - psi54) < mpf(10)**-30,
       f"{digamma(mpf(5)/4)}")

# zeta'/zeta(3/2) = -sum Lambda(n)/n^(3/2); the Lean proof uses only the terms n = 2, 3.
zz = diff(zeta, mpf(3) / 2) / zeta(mpf(3) / 2)
partial23 = log(2) / mpf(2)**1.5 + log(3) / mpf(3)**1.5
report("zeta'/zeta(3/2) <= -(log2/2^1.5 + log3/3^1.5)", zz <= -partial23,
       f"zeta'/zeta(3/2) = {zz}, -(partial) = {-partial23}")

# Constants used as rational bounds in the Lean proof (all from Mathlib, rechecked here).
report("gamma < 2/3", g < mpf(2) / 3, f"gamma = {g}")
report("pi > 3.14", pi > mpf("3.14"), "")
report("log 2 > 0.6931471803", log(2) > mpf("0.6931471803"), "")
report("e > 2.7182818283", mp.e > mpf("2.7182818283"), "")

# Theorem 2 at a = 1/2, m >= 1000: values at x0 = 2 (log 1000)^2, the smallest x used.
x0 = 2 * log(1000) ** 2
r = (mpf(5) / 2 * log(x0) + 1) / x0
s = r + 1 / ((mpf(3) / 2) ** 2 * x0 ** mpf(2.5))
tail_bound = 3 * mpf("1.03883") / sqrt(x0 - 1)
for beta, psiv in ((0, psi34), (1, psi54)):
    t = -log(pi) + psiv + 2 * (g + 2 - log(4 * pi)) + 2 * zz + 4 * tail_bound
    report(f"t(x0) <= 0 with Lemma 6.3-type tail bound (beta = {beta})", t <= 0, f"t <= {t}")
lhs = mpf(9) / 8 * (1 + r + 2 * s / log(1000))
report("(9/8)(1 + r(x0) + 2 s(x0)/log 1000) < sqrt 2", lhs < sqrt(2), f"{lhs} < {sqrt(2)}")
print(f"x0 = 2 (log 1000)^2 = {x0}")

print("ALL OK" if ok else "SOME CHECKS FAILED")
