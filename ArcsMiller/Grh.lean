/-
Copyright (c) 2026 Antonio Mennillo.
SPDX-License-Identifier: AGPL-3.0-or-later
-/
import ArcsBound.GrhTetti
import ArcsMiller.BachHypotheses

/-!
# ERH in the form used by Bach, from the premise of arcs-bound

From `ArcsBound.TettiPrimitivi` (Alpöge's bound, a named premise in arcs-bound):

* `erh_of_tetti`: the Riemann hypothesis and, for every modulus `m ≠ 0` and every Dirichlet
  character `ψ` modulo `m` (primitive or not, principal or not), every zero of `L(s, ψ)` with
  `0 < Re s < 1` has `Re s = 1/2`. This is exactly the antecedent of `BachLemma61`.
  It is `ArcsBound.GRH_dai_tetti`, which reaches imprimitive characters through
  `ArcsBound.zeri_striscia_primitivo` and `ArcsBound.LFunction_primitivo`, and the principal
  character through `ArcsBound.zeri_striscia_principale` and `ArcsBound.RH_dai_tetti`.
* `bachLemma61_of_tetti`: the conclusion of Lemma 6.1 with the ERH antecedent discharged.
-/

namespace ArcsMiller

open Real

/-- ERH for `ζ` and for every Dirichlet character modulo `m`, from `TettiPrimitivi`. -/
theorem erh_of_tetti (h : ArcsBound.TettiPrimitivi) (m : ℕ) [NeZero m] :
    RiemannHypothesis ∧ ∀ (ψ : DirichletCharacter ℂ m) (s : ℂ),
      DirichletCharacter.LFunction ψ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2 :=
  ⟨(ArcsBound.GRH_dai_tetti h).2, fun ψ s => (ArcsBound.GRH_dai_tetti h).1 m ψ s⟩

/-- Lemma 6.1 at `a = 1/2` with its ERH antecedent supplied by `TettiPrimitivi`.
`hL` can be supplied by `ArcsMiller.bachLemma61`; the parameter is kept so that the signature
does not change. -/
theorem bachLemma61_of_tetti (h : ArcsBound.TettiPrimitivi) (hL : BachLemma61) {m : ℕ}
    [NeZero m] (hm : 2 < m) {χ : DirichletCharacter ℂ m} (hχ : χ ≠ 1) {x : ℝ}
    (hx : 2 * log 1000 ^ 2 ≤ x) (hone : ∀ n : ℕ, 0 < n → (n : ℝ) < x → χ n = 1) :
    √x / ((1 / 2 : ℝ) + 1) ^ 2 ≤
      (1 / (2 * (1 / 2 : ℝ) + 1)) * (1 + bachR (1 / 2) x) * (log m + bachT (1 / 2) (parity χ) x)
        + bachS (1 / 2) (parity χ) x :=
  hL m hm χ hχ (erh_of_tetti h m) x hx hone

end ArcsMiller
