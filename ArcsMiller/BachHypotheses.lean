/-
Copyright (c) 2026 Antonio Mennillo.
SPDX-License-Identifier: AGPL-3.0-or-later
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-!
# Two statements from Bach (1990): Lemma 6.1 and the constant `A`

Source: E. Bach, *Explicit bounds for primality testing and related problems*, Math. Comp. 55
(1990), no. 191, 355–380. Page numbers are those of the journal.

* `BachLemma61`: Lemma 6.1 (p. 370), at `a = 1/2`, for `x ≥ 2 (log 1000)²`, with ERH as an
  explicit antecedent.
* `BachConstants`: the constant `A = 1.03883` of Lemma 6.3 (p. 371), from Rosser–Schoenfeld.

Both are `Prop`-valued definitions, not axioms. `BachLemma61` is proved
(`ArcsMiller.bachLemma61`, in `ArcsMiller.Lemma61Proof`); `BachConstants` is a named hypothesis.

The functions `r`, `s`, `t` of Lemma 6.1 are written as in the paper, for a general `a`:

* `r(x) = ((a + 2) log x + 1) / x^(a + 1/2)`,
* `s(x) = ((5/2) log x + 1) / x^(a + 1/2) + β / ((a − 2)² x^(5/2))`,
* `t(x) = − log π + ψ((a + β + 1)/2) + (2a + 1)(γ + 2 − log(4π)) + 2 (ζ′/ζ)(1 + a)
  + 4 Σ_{n ≥ x} Λ(n)/n^(1+a)`,

with `β` the parity of `χ` (`0` if `χ(−1) = 1`, `1` otherwise, p. 369), `ψ` the digamma function
(`Complex.digamma`, real part at a real point), `γ` Euler's constant, `ζ` the Riemann zeta function.
-/

namespace ArcsMiller

open Real
open ArithmeticFunction hiding log

/-- The parity `β` of a Dirichlet character (Bach p. 369): `0` if `χ(−1) = 1`, `1` otherwise. -/
noncomputable def parity {m : ℕ} (χ : DirichletCharacter ℂ m) : ℝ := by
  classical exact if χ (-1) = 1 then 0 else 1

/-- `r(x)` of Lemma 6.1 (Bach p. 370). -/
noncomputable def bachR (a x : ℝ) : ℝ := ((a + 2) * log x + 1) / x ^ (a + 1 / 2)

/-- `s(x)` of Lemma 6.1 (Bach p. 370). -/
noncomputable def bachS (a β x : ℝ) : ℝ :=
  ((5 / 2) * log x + 1) / x ^ (a + 1 / 2) + β / ((a - 2) ^ 2 * x ^ (5 / 2 : ℝ))

/-- The tail `Σ_{n ≥ x} Λ(n) / n^(1 + a)` in `t(x)`. -/
noncomputable def vonMangoldtTail (a x : ℝ) : ℝ :=
  ∑' n : ℕ, if x ≤ n then Λ n / (n : ℝ) ^ (1 + a) else 0

/-- `t(x)` of Lemma 6.1 (Bach p. 370). `ψ` is `Complex.digamma` and `ζ′/ζ` is
`deriv riemannZeta / riemannZeta`, both taken at a real point and read as real numbers. -/
noncomputable def bachT (a β x : ℝ) : ℝ :=
  - log π + (Complex.digamma (((a + β + 1) / 2 : ℝ) : ℂ)).re
    + (2 * a + 1) * (eulerMascheroniConstant + 2 - log (4 * π))
    + 2 * (deriv riemannZeta ((1 + a : ℝ) : ℂ) / riemannZeta ((1 + a : ℝ) : ℂ)).re
    + 4 * vonMangoldtTail a x

/-- **Bach, Lemma 6.1** (p. 370), as a statement (proved: `ArcsMiller.bachLemma61`). The paper:

> *Let χ be a nonprincipal character on ℤ/(m)\* with χ(n) = 1 for all positive n < x. Then, if
> 0 < a < 1,* `√x/(a + 1)² ≤ (1/(2a + 1))(1 + r(x))[log m + t(x)] + s(x)`,

with `m > 2` (p. 369) and `r`, `s`, `t` as in `bachR`, `bachS`, `bachT`.

Three choices, each making this statement weaker than the printed lemma:

* `a = 1/2` only: the value used in the proof of Theorem 2 (p. 372).
* `x ≥ 2 (log 1000)²` only: the paper gives no range for `x`. Read for every real `x > 0` the
  printed inequality fails for small `x` and even `χ` (`β = 0`: `r(x), s(x) → −∞` as `x → 0⁺`
  while `log m + t(x)` stays positive), and its proof needs `x ≥ 1` (Lemma 5.1, p. 365). The proof of Theorem 2 uses the lemma only at
  `x = 2 (log m)²` with `m ≥ 1000`.
* ERH is an explicit antecedent. Lemma 6.1 carries no "(ERH)" label, but its proof uses
  Lemmas 5.4 and 5.6, which are (ERH); the antecedent is the Riemann hypothesis together with
  GRH for every Dirichlet character modulo `m` (zeros with `0 < Re s < 1` on `Re s = 1/2`),
  which covers whatever characters modulo `m` those lemmas are applied to. -/
def BachLemma61 : Prop :=
  ∀ (m : ℕ) [NeZero m], 2 < m → ∀ χ : DirichletCharacter ℂ m, χ ≠ 1 →
    (RiemannHypothesis ∧ ∀ (ψ : DirichletCharacter ℂ m) (s : ℂ),
      DirichletCharacter.LFunction ψ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2) →
    ∀ x : ℝ, 2 * log 1000 ^ 2 ≤ x → (∀ n : ℕ, 0 < n → (n : ℝ) < x → χ n = 1) →
      √x / ((1 / 2 : ℝ) + 1) ^ 2 ≤
        (1 / (2 * (1 / 2 : ℝ) + 1)) * (1 + bachR (1 / 2) x) *
            (log m + bachT (1 / 2) (parity χ) x)
          + bachS (1 / 2) (parity χ) x

/-- **Bach, Lemma 6.3, constant `A`** (p. 371), as a named hypothesis. Lemma 6.3 asks for
`A > 0` with `μ(t) ≤ A t` for all positive `t`, `μ(x) = Σ_{n ≤ x} Λ(n)` (here `Chebyshev.psi`), and
the paper takes `A = 1.03883` from Rosser–Schoenfeld [37], (3.35). Only this one-sided bound, for
all positive `t` as Lemma 6.3 states it, is assumed. The constant `B = 2.05282` of the same lemma
(the lower bound `μ(x) > x − B√x`, for `x ≤ 10⁸`) is not used by the proof here and is not
assumed. -/
def BachConstants : Prop :=
  ∀ t : ℝ, 0 < t → Chebyshev.psi t ≤ 1.03883 * t

end ArcsMiller
