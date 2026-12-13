/-
Copyright (c) 2026 Antonio Mennillo.
SPDX-License-Identifier: AGPL-3.0-or-later
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# `ψ(1/4)`, `ψ(3/4)`, `ψ(5/4)`

Gauss's values, from Mathlib's `digamma_one_half`, duplication (`digamma_two_mul` at `s = 1/4`),
reflection (`digamma_one_sub` at `s = 1/4`, `cot(π/4) = 1`) and the recurrence
(`digamma_apply_add_one`):

* `ψ(3/4) = −γ + π/2 − 3 log 2`,
* `ψ(5/4) = −γ − π/2 − 3 log 2 + 4`.

These are the values of `ψ((a + β + 1)/2)` in Bach's `t(x)` at `a = 1/2`, for `β = 0, 1`.
-/

namespace ArcsMiller

open Complex

private theorem cot_pi_div_four : Complex.cot ((Real.pi : ℂ) * (1 / 4)) = 1 := by
  have h : (Real.pi : ℂ) * (1 / 4) = ((Real.pi / 4 : ℝ) : ℂ) := by push_cast; ring
  rw [h, Complex.cot, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  have : (Real.sqrt 2 / 2 : ℝ) ≠ 0 := by positivity
  exact div_self (Complex.ofReal_ne_zero.mpr this)

private theorem digamma_quarter_pair :
    digamma (3 / 4) = digamma (1 / 4) + Real.pi ∧
      digamma (1 / 4) + digamma (3 / 4) = -6 * log 2 - 2 * Real.eulerMascheroniConstant := by
  have hs : ∀ n : ℤ, (1 / 4 : ℂ) ≠ n := by
    intro n h
    have := congrArg Complex.re h
    simp at this
    have h4 : (4 : ℝ) * n = 1 := by rw [← this]; norm_num
    have : (4 : ℤ) * n = 1 := by exact_mod_cast h4
    omega
  have hrefl := digamma_one_sub hs
  rw [cot_pi_div_four, mul_one] at hrefl
  have hdup := digamma_two_mul (s := 1 / 4) (by
    intro m h
    have := congrArg Complex.re h
    simp at this
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith)
  rw [show (2 : ℂ) * (1 / 4) = 1 / 2 by norm_num, show (1 / 4 : ℂ) + 1 / 2 = 3 / 4 by norm_num,
    digamma_one_half] at hdup
  rw [show (1 : ℂ) - 1 / 4 = 3 / 4 by norm_num] at hrefl
  exact ⟨hrefl, by linear_combination (-2 : ℂ) * hdup⟩

theorem digamma_three_quarters :
    digamma (3 / 4) = -Real.eulerMascheroniConstant + Real.pi / 2 - 3 * log 2 := by
  obtain ⟨h1, h2⟩ := digamma_quarter_pair
  linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * h2

theorem digamma_five_quarters :
    digamma (5 / 4) = -Real.eulerMascheroniConstant - Real.pi / 2 - 3 * log 2 + 4 := by
  obtain ⟨h1, h2⟩ := digamma_quarter_pair
  have hrec := digamma_apply_add_one (1 / 4) (by
    intro m h
    have := congrArg Complex.re h
    simp at this
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith)
  rw [show (1 / 4 : ℂ) + 1 = 5 / 4 by norm_num, show (1 / 4 : ℂ)⁻¹ = 4 by norm_num] at hrec
  linear_combination hrec - (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * h2

/-- Real parts, with `Real.log`. -/
theorem re_digamma_three_quarters :
    (digamma (((3 / 4 : ℝ)) : ℂ)).re =
      -Real.eulerMascheroniConstant + Real.pi / 2 - 3 * Real.log 2 := by
  rw [show (((3 / 4 : ℝ)) : ℂ) = 3 / 4 by push_cast; ring, digamma_three_quarters]
  simp [Complex.log_re]

theorem re_digamma_five_quarters :
    (digamma (((5 / 4 : ℝ)) : ℂ)).re =
      -Real.eulerMascheroniConstant - Real.pi / 2 - 3 * Real.log 2 + 4 := by
  rw [show (((5 / 4 : ℝ)) : ℂ) = 5 / 4 by push_cast; ring, digamma_five_quarters]
  simp [Complex.log_re]

end ArcsMiller
