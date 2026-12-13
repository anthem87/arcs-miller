/-
Copyright (c) 2026 Antonio Mennillo.
SPDX-License-Identifier: AGPL-3.0-or-later
-/
import ArcsMiller.Correctness
import ArcsMiller.Grh
import ArcsMiller.Character
import ArcsMiller.Numerics.Digamma
import ArcsMiller.Numerics.ZetaLogDeriv
import ArcsMiller.Numerics.Tail

/-!
# `BachBound` for `m ≥ 1000`

Bach, proof of Theorem 2 (p. 372), first case: "First assume m ≥ 1000, and take a = 1/2 in
Lemma 6.1. By Lemma 6.3, 0 ≤ log m + t(x) ≤ log m […]. Thus,
√x ≤ (9/8) log m [1 + r(x) + 2s(x)/log m] ≤ (9/8) log m [1 + r(x) + 2s(x)/log 1000].
But the right side is less than √2 log m, which proves the bound."

Here, at `x = 2 (log m)²`:

* `bachT_half_nonpos`: `t(x) ≤ 0` for `x ≥ 2 (log 1000)²`, from the exact values of `ψ(3/4)`,
  `ψ(5/4)`, the bound on `ζ′/ζ(3/2)`, the tail bound with `A`, and rational bounds on `π`, `γ`,
  `log 2`, `e` from Mathlib. Only `t ≤ 0` is used; the lower bound `0 ≤ log m + t(x)` of the paper
  is not needed.
* `bachR_half_le`, `bachS_half_le`: `0 ≤ r(x) ≤ 0.18` and `s(x) ≤ 0.186` for `x ≥ 2 (log 1000)²`.
* `bachBound_of_ge_1000`: the conclusion of `BachBound` at every `m ≥ 1000`.
-/

namespace ArcsMiller

open Real

/-- `log 1000 ≥ 9 log 2 > 6.2383`. -/
theorem log_thousand_gt : (6.2383 : ℝ) < log 1000 := by
  have h512 : log 512 ≤ log 1000 := Real.log_le_log (by norm_num) (by norm_num)
  have : log (512 : ℝ) = 9 * log 2 := by
    rw [show (512 : ℝ) = 2 ^ 9 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_gt_d9
  linarith

/-- `2 (log 1000)² > 77.83`. -/
theorem two_log_thousand_sq_gt : (77.83 : ℝ) < 2 * log 1000 ^ 2 := by
  have := log_thousand_gt
  nlinarith

theorem one_lt_log_pi : 1 < log π := by
  rw [Real.lt_log_iff_exp_lt Real.pi_pos]
  have := Real.exp_one_lt_d9
  have := Real.pi_gt_d2
  linarith

theorem one_le_log_three : 1 ≤ log 3 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

private theorem rpow_three_halves' {y : ℝ} (hy : 0 ≤ y) : y ^ ((1 : ℝ) + 1 / 2) = y * √y := by
  rw [Real.rpow_add' hy (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]

/-- `t(x) ≤ 0` at `a = 1/2`, `β ∈ {0, 1}`, `x ≥ 2 (log 1000)²`. -/
theorem bachT_half_nonpos (hRS : BachConstants) {β : ℝ} (hβ : β = 0 ∨ β = 1) {x : ℝ}
    (hx : 2 * log 1000 ^ 2 ≤ x) : bachT (1 / 2) β x ≤ 0 := by
  have hx78 : (77.83 : ℝ) ≤ x := two_log_thousand_sq_gt.le.trans hx
  -- the tail
  have htail := vonMangoldtTail_half_le hRS (x := x) (by linarith)
  have hsq : (8.765 : ℝ) ≤ √(x - 1) := Real.le_sqrt_of_sq_le (by nlinarith)
  have htail' : vonMangoldtTail (1 / 2) x ≤ 0.35557 := by
    refine htail.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  -- ζ′/ζ(3/2)
  have hZ := re_zeta_logDeriv_three_halves_le
  have hs2 : √(2 : ℝ) < 1.41422 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hs3 : √(3 : ℝ) < 1.73206 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hl2 := Real.log_two_gt_d9
  have hl3 := one_le_log_three
  have ht2 : (0.245 : ℝ) ≤ log 2 / (2 : ℝ) ^ ((1 : ℝ) + 1 / 2) := by
    rw [rpow_three_halves' (by norm_num), le_div_iff₀ (by positivity)]
    nlinarith
  have ht3 : (0.1924 : ℝ) ≤ log 3 / (3 : ℝ) ^ ((1 : ℝ) + 1 / 2) := by
    rw [rpow_three_halves' (by norm_num), le_div_iff₀ (by positivity)]
    nlinarith
  -- constants
  have hγ := Real.eulerMascheroniConstant_lt_two_thirds
  have hπ := Real.pi_gt_d2
  have hπ4 := Real.pi_le_four
  have hlogπ := one_lt_log_pi
  have hlog4π : log (4 * π) = 2 * log 2 + log π := by
    rw [Real.log_mul (by norm_num) Real.pi_ne_zero, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.log_pow]; push_cast; ring
  unfold bachT
  rw [hlog4π]
  rcases hβ with rfl | rfl
  · rw [show ((1 / 2 : ℝ) + 0 + 1) / 2 = 3 / 4 by norm_num, re_digamma_three_quarters]
    norm_num at hZ ⊢
    linarith
  · rw [show ((1 / 2 : ℝ) + 1 + 1) / 2 = 5 / 4 by norm_num, re_digamma_five_quarters]
    norm_num at hZ ⊢
    linarith

/-- `log x ≤ 4 x^(1/4) / e`, written with `u = √√x`. -/
private theorem log_le_four_mul_div_exp {x : ℝ} (hx : 0 < x) :
    log x ≤ 4 * √√x / exp 1 := by
  set u := √√x with hu
  have hu0 : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx)
  have hu4 : u ^ 4 = x := by
    rw [hu, show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg x),
      Real.sq_sqrt hx.le]
  have hlog : log x = 4 * log u := by rw [← hu4, Real.log_pow]; norm_num
  have h := Real.log_le_sub_one_of_pos (show 0 < u / exp 1 by positivity)
  rw [Real.log_div hu0.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  rw [hlog]
  have : 4 * (u / exp 1) = 4 * u / exp 1 := by ring
  linarith

theorem bachR_half_eq (x : ℝ) : bachR (1 / 2) x = ((5 / 2) * log x + 1) / x := by
  unfold bachR; norm_num

theorem bachR_half_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ bachR (1 / 2) x := by
  rw [bachR_half_eq]
  have := Real.log_nonneg hx
  positivity

theorem bachR_half_le {x : ℝ} (hx : 2 * log 1000 ^ 2 ≤ x) : bachR (1 / 2) x ≤ 0.18 := by
  have hx78 : (77.83 : ℝ) ≤ x := two_log_thousand_sq_gt.le.trans hx
  have hxpos : 0 < x := by linarith
  rw [bachR_half_eq, div_le_iff₀ hxpos]
  have hlog := log_le_four_mul_div_exp hxpos
  set u := √√x with hu
  have hu0 : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hxpos)
  have hu4 : u ^ 4 = x := by
    rw [hu, show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg x),
      Real.sq_sqrt hxpos.le]
  have he := Real.exp_one_gt_d9
  have hdiv : 4 * u / exp 1 ≤ 4 * u / 2.7182818283 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) he.le
  have hu297 : 2.97 ≤ u := by
    by_contra hlt
    push Not at hlt
    have : u ^ 4 < 2.97 ^ 4 := by gcongr
    nlinarith
  have h1 : log x ≤ (4 / 2.7182818283) * u := by
    have := hlog.trans hdiv
    linarith [show 4 * u / 2.7182818283 = (4 / 2.7182818283) * u by ring]
  have hu3 : (26.198 : ℝ) ≤ u ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.97) hu297 3
    norm_num at this ⊢
    linarith
  have hu4' : u ^ 4 = u ^ 3 * u := by ring
  have hpoly : 5 / 2 * ((4 / 2.7182818283) * u) + 1 ≤ 0.18 * u ^ 4 := by
    rw [hu4']
    nlinarith
  rw [hu4] at hpoly
  linarith

theorem bachS_half_le {β : ℝ} (hβ : β = 0 ∨ β = 1) {x : ℝ} (hx : 2 * log 1000 ^ 2 ≤ x) :
    bachS (1 / 2) β x ≤ 0.186 := by
  have hx78 : (77.83 : ℝ) ≤ x := two_log_thousand_sq_gt.le.trans hx
  have hr := bachR_half_le hx
  rw [bachR_half_eq] at hr
  have hpow : x ≤ x ^ (5 / 2 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one x]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hβ1 : β ≤ 1 := by rcases hβ with rfl | rfl <;> norm_num
  have hβ0 : 0 ≤ β := by rcases hβ with rfl | rfl <;> norm_num
  have h2 : β / ((1 / 2 - 2) ^ 2 * x ^ (5 / 2 : ℝ)) ≤ 0.006 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  unfold bachS
  norm_num at h2 hr ⊢
  linarith

/-- The parity of a character is `0` or `1`. -/
theorem parity_cases {m : ℕ} (χ : DirichletCharacter ℂ m) : parity χ = 0 ∨ parity χ = 1 := by
  unfold parity
  split_ifs <;> simp

/-- **Bach's Theorem 2 for `m ≥ 1000`**, from `TettiPrimitivi`, Lemma 6.1 (`hL`, supplied by the
theorem `bachLemma61` in `ArcsMiller.Final`) and the constant `A` (`BachConstants`). -/
theorem bachBound_of_ge_1000 (h : ArcsBound.TettiPrimitivi) (hL : BachLemma61)
    (hRS : BachConstants) {m : ℕ} (hm : 1000 ≤ m) {H : Subgroup (ZMod m)ˣ} (hH : H ≠ ⊤) :
    ∃ a : ℕ, 1 ≤ a ∧ (a : ℝ) < 2 * log m ^ 2 ∧
      (¬ a.Coprime m ∨ ∃ h : a.Coprime m, ZMod.unitOfCoprime a h ∉ H) := by
  have : NeZero m := ⟨by omega⟩
  by_contra hno
  push Not at hno
  set X : ℝ := 2 * log m ^ 2 with hX
  have hall : ∀ n : ℕ, 0 < n → (n : ℝ) < X → ∃ hc : n.Coprime m, ZMod.unitOfCoprime n hc ∈ H :=
    fun n hn hnX => ⟨(hno n hn hnX).1, (hno n hn hnX).2 _⟩
  obtain ⟨χ, hχ1, hχH⟩ := exists_dirichletCharacter_of_ne_top hH
  have hone := apply_eq_one_of_forall_mem hχH hall
  have hlogm : log 1000 ≤ log m := Real.log_le_log (by norm_num) (by exact_mod_cast hm)
  have hl1000 := log_thousand_gt
  have hXge : 2 * log 1000 ^ 2 ≤ X := by
    rw [hX]; nlinarith
  have key := bachLemma61_of_tetti h hL (by omega : 2 < m) hχ1 hXge hone
  have ht := bachT_half_nonpos hRS (parity_cases χ) hXge
  have hr := bachR_half_le hXge
  have hr0 := bachR_half_nonneg (x := X) (by linarith [two_log_thousand_sq_gt])
  have hs := bachS_half_le (parity_cases χ) hXge
  set L := log (m : ℝ) with hL_def
  have hLpos : 0 < L := by linarith
  have hsqX : √X = √2 * L := by
    rw [hX, Real.sqrt_mul (by norm_num), Real.sqrt_sq hLpos.le]
  have hs2 : (1.4142 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  rw [hsqX] at key
  -- (1 + r)(L + t) ≤ (1 + r) L
  have hprod : (1 + bachR (1 / 2) X) * (L + bachT (1 / 2) (parity χ) X) ≤
      (1 + bachR (1 / 2) X) * L := by
    have : 0 ≤ 1 + bachR (1 / 2) X := by linarith
    nlinarith
  norm_num at key
  nlinarith

end ArcsMiller
