/-
Copyright (c) 2026 Antonio Mennillo.
SPDX-License-Identifier: AGPL-3.0-or-later
-/
import ArcsMiller.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# A prime has no strong witnesses

Classical (Miller 1976; Crandall–Pomerance, Theorem 3.5.1). In `ZMod p` the only square roots
of `1` are `±1`, and Fermat's little theorem (`ZMod.pow_card_sub_one_eq_one`) gives
`x ^ (2 ^ s * d) = 1`; walking down the chain of square roots gives the strong-liar condition.
-/

namespace ArcsMiller

/-- In a ring without zero divisors: if `x ^ (2 ^ j * d) = 1` then `x ^ d = 1` or
`x ^ (2 ^ r * d) = -1` for some `r < j`. -/
theorem liar_of_pow_eq_one {R : Type*} [CommRing R] [NoZeroDivisors R] (x : R) (d : ℕ) :
    ∀ j, x ^ (2 ^ j * d) = 1 → x ^ d = 1 ∨ ∃ r < j, x ^ (2 ^ r * d) = -1
  | 0, h => Or.inl (by simpa using h)
  | j + 1, h => by
    have hsq : x ^ (2 ^ j * d) * x ^ (2 ^ j * d) = 1 := by
      rw [← pow_add, ← h]; congr 1; ring
    rcases mul_self_eq_one_iff.mp hsq with h1 | h1
    · rcases liar_of_pow_eq_one x d j h1 with h2 | ⟨r, hr, h2⟩
      · exact Or.inl h2
      · exact Or.inr ⟨r, by omega, h2⟩
    · exact Or.inr ⟨j, by omega, h1⟩

/-- Every nonzero class modulo a prime `p` is a strong liar. -/
theorem isStrongLiar_of_prime {p : ℕ} (hp : p.Prime) {x : ZMod p} (hx : x ≠ 0) :
    IsStrongLiar p x := by
  have : Fact p.Prime := ⟨hp⟩
  have h := ZMod.pow_card_sub_one_eq_one hx
  rw [← two_pow_twoVal_mul_oddPart p] at h
  exact liar_of_pow_eq_one x (oddPart p) (twoVal p) h

/-- No `a` with `0 < a < p` is a strong witness for a prime `p`. -/
theorem not_strongWitness_of_prime {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (hap : a < p) :
    ¬ strongWitness p a := by
  rw [strongWitness_iff hp.two_le, not_not]
  refine isStrongLiar_of_prime hp fun h => ?_
  rw [ZMod.natCast_eq_zero_iff] at h
  exact absurd (Nat.le_of_dvd ha h) (by omega)

end ArcsMiller
