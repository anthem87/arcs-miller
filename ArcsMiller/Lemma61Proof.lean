/-
Copyright (c) 2026 Antonio Mennillo.
SPDX-License-Identifier: AGPL-3.0-or-later
-/
import ArcsMiller.Lemma61Bound
import ArcsMiller.Large

/-!
# Bach's Lemma 6.1 (`BachLemma61`)

From a character `χ ≠ 1` modulo `m` to the primitive character `χ*` modulo `N ∣ m` that induces
it (`DirichletCharacter.primitiveCharacter`):

* `χ* ≠ 1`, and `χ*(−1) = χ(−1)`, so the parities agree;
* if `χ(n) = 1` then `n` is prime to `m`, hence `χ*(n) = χ(n) = 1`;
* GRH for `χ*` follows from GRH for `χ`: `L(s, χ) = L(s, χ*) ∏_{p ∣ m} (1 − χ*(p) p^(−s))`
  (`DirichletCharacter.LFunction_changeLevel`), and a zero of `Λ(s, χ*)` is a zero of
  `L(s, χ*)` with `0 < Re s < 1`;
* `log N ≤ log m`, and the coefficient `(1/2)(1 + r(x))` of `log N` is non-negative.

Then `bach_lemma61_primitive` gives `BachLemma61`.
-/

namespace ArcsMiller

open Complex LeanBase.Classical DirichletCharacter

/-- GRH passes from a character `χ ≠ 1` to the primitive character `χ*` that induces it: if every
zero of `L(s, χ)` with `0 < Re s < 1` has `Re s = 1/2`, then every zero of `Λ(s, χ*)` has
`Re s = 1/2`. A zero of `Λ(s, χ*)` lies in the open strip, where the Gamma factor does not vanish,
so it is a zero of `L(s, χ*)`, and `L(s, χ) = L(s, χ*) ∏_{p ∣ m} (1 − χ*(p) p^(−s))`
(`DirichletCharacter.LFunction_changeLevel`). The Euler factors need not be nonzero. -/
theorem grh_primitiveCharacter_of_grh {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}
    [NeZero χ.conductor] (hχ : χ ≠ 1)
    (hGRH : ∀ s : ℂ, LFunction χ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2) :
    ∀ ρ : ℂ, completedLFunction χ.primitiveCharacter ρ = 0 → ρ.re = 1 / 2 := by
  set χ' := χ.primitiveCharacter
  have hlev : changeLevel χ.conductor_dvd_level χ' = χ := changeLevel_primitiveCharacter χ
  have hχ'p : χ'.IsPrimitive := primitiveCharacter_isPrimitive χ
  have hχ'1 : χ' ≠ 1 := by
    intro h1
    apply hχ
    rw [← hlev, h1, map_one]
  intro ρ hρ
  obtain ⟨h0, h1⟩ := re_mem_Ioo_of_zero hχ'p hχ'1 hρ
  have hL' : LFunction χ' ρ = 0 := by
    rw [completedLFunction_eq_mul χ' h0] at hρ
    exact (mul_eq_zero.mp hρ).resolve_right (gammaFactor_ne_zero_of_re_pos χ' h0)
  have hL : LFunction χ ρ = 0 := by
    rw [← hlev, LFunction_changeLevel _ χ' (Or.inl hχ'1), hL', zero_mul]
  exact hGRH ρ hL h0 h1

/-- **Bach, Lemma 6.1** (p. 370), at `a = 1/2`, for `x ≥ 2 (log 1000)²`, under RH and GRH for the
characters modulo `m`. -/
theorem bachLemma61 : BachLemma61 := by
  intro m _ _ χ hχ ⟨hRH, hGRH⟩ x hx h
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  set χ' := χ.primitiveCharacter with hχ'
  have hlev : changeLevel χ.conductor_dvd_level χ' = χ := changeLevel_primitiveCharacter χ
  have hχ'p : χ'.IsPrimitive := primitiveCharacter_isPrimitive χ
  have hχ'1 : χ' ≠ 1 := by
    intro h1
    apply hχ
    rw [← hlev, h1, map_one]
  -- GRH for `χ*`
  have hGRH' : ∀ ρ : ℂ, completedLFunction χ' ρ = 0 → ρ.re = 1 / 2 :=
    grh_primitiveCharacter_of_grh hχ (hGRH χ)
  -- `χ*(n) = 1` for `0 < n < x`
  have hval : ∀ n : ℕ, 0 < n → (n : ℝ) < x → χ' n = 1 := by
    intro n hn hnx
    have h1 := h n hn hnx
    have hu : IsUnit (n : ZMod m) := by
      by_contra hu
      rw [MulChar.map_nonunit χ hu] at h1
      exact zero_ne_one h1
    have hcop : IsCoprime (n : ℤ) (m : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr ((ZMod.isUnit_iff_coprime n m).mp hu)
    have := primitiveCharacter_apply_of_isCoprime χ hcop
    simp only [Int.cast_natCast] at this
    rw [this, h1]
  -- the parities agree
  have hpar : parity χ' = parity χ := by
    have hcop : IsCoprime (-1 : ℤ) (m : ℤ) := isCoprime_one_left.neg_left
    have := primitiveCharacter_apply_of_isCoprime χ hcop
    simp only [Int.cast_neg, Int.cast_one] at this
    unfold parity
    rw [hχ', this]
  -- the inequality for `χ*`, then `log N ≤ log m`
  have hx64 : 64 ≤ x := by linarith [two_log_thousand_sq_gt]
  have hx1 : 1 ≤ x := by linarith
  have hP := bach_lemma61_primitive hχ'p hχ'1 hRH hGRH' hx64 hval
  rw [hpar] at hP
  have hN : Real.log χ.conductor ≤ Real.log m := by
    have hN0 : (0 : ℝ) < χ.conductor := by exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero
    have hle : χ.conductor ≤ m :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne m)) χ.conductor_dvd_level
    exact Real.log_le_log hN0 (by exact_mod_cast hle)
  have hc : 0 ≤ (1 / (2 * (1 / 2 : ℝ) + 1)) * (1 + bachR (1 / 2) x) := by
    have := bachR_half_nonneg hx1; positivity
  have := mul_le_mul_of_nonneg_left
    (add_le_add_right hN (bachT (1 / 2) (parity χ) x)) hc
  linarith

end ArcsMiller
