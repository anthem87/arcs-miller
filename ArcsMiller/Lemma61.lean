/-
Copyright (c) 2026 Antonio Mennillo.
SPDX-License-Identifier: AGPL-3.0-or-later
-/
import ArcsMiller.ExplicitOdd
import ArcsMiller.BachHypotheses
import Mathlib.NumberTheory.LSeries.Linearity

/-!
# Bach's Lemma 6.1 for a primitive character

Let `χ` be a primitive character modulo `N`, `χ ≠ 1`, with `χ(n) = 1` for `0 < n < x`, and
`D(s) = Σ Λ(n)(1 − χ(n)) n^(−s) = −ζ'/ζ(s) + L'/L(s, χ)`. Then `J_x[D] = 0`, and on `Re s = 2`

`D(s) = D(2) + (1/(s − 1) − 1) + (T(s) − T(2)) − Σ_ζ m_ρ P_ρ(s) + Σ_L m_ρ P_ρ(s)`,

`P_ρ(s) = 1/(s − ρ) − 1/(2 − ρ)`, `T(s) = 1/s + Γℝ'/Γℝ(s) − Γ_χ'/Γ_χ(s)` (Bach, Lemmas 4.4 and 5.2,
with the expansion centred at `s = 2` as in Bach's proof of Lemma 5.4).
-/

namespace ArcsMiller

open Complex MeasureTheory LeanBase.Classical DirichletCharacter
open ArithmeticFunction hiding log
open scoped LSeries.notation

variable {N : ℕ} [NeZero N]

/-- The coefficients `Λ(n) (1 − χ(n))` of `D(s) = −ζ'/ζ(s) + L'/L(s, χ)`. -/
noncomputable def dcoef (χ : DirichletCharacter ℂ N) (n : ℕ) : ℂ := (Λ n : ℂ) * (1 - χ n)

omit [NeZero N] in
theorem dcoef_eq (χ : DirichletCharacter ℂ N) : dcoef χ = ↗Λ - ↗χ * ↗Λ := by
  funext n; simp [dcoef]; ring

omit [NeZero N] in
theorem LSeriesSummable_dcoef (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (dcoef χ) s := by
  rw [dcoef_eq]
  exact (LSeriesSummable_vonMangoldt hs).sub (LSeriesSummable_twist_vonMangoldt χ hs)

/-- `T(s) = 1/s + Γℝ'/Γℝ(s) − Γ_χ'/Γ_χ(s)`. -/
noncomputable def archT (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  1 / s + logDeriv Gammaℝ s - logDeriv (gammaFactor χ) s

theorem LSeries_twist_vonMangoldt_eq_logDeriv (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) : L (↗χ * ↗Λ) s = -logDeriv (LFunction χ) s := by
  rw [LSeries_twist_vonMangoldt_eq χ hs, logDeriv_apply, neg_div]
  have hev : L ↗χ =ᶠ[nhds s] LFunction χ := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show s ∈ {b : ℂ | (1 : ℝ) < b.re} from hs)] with z hz
    exact (LFunction_eq_LSeries χ hz).symm
  rw [hev.deriv_eq, hev.eq_of_nhds]

/-- **`D(s) = −ξ'/ξ(s) + Λ'/Λ(s, χ) + 1/(s − 1) + T(s)`** on `Re s > 1`. -/
theorem LSeries_dcoef_eq {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    LSeries (dcoef χ) s = -logDeriv xi s + logDeriv (completedLFunction χ) s + 1 / (s - 1) +
      archT χ s := by
  rw [dcoef_eq, LSeries_sub (LSeriesSummable_vonMangoldt hs)
    (LSeriesSummable_twist_vonMangoldt χ hs), LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs,
    LSeries_twist_vonMangoldt_eq_logDeriv χ hs, logDeriv_xi_eq hs,
    logDeriv_completedLFunction_eq hχ hs, archT, neg_div, ← logDeriv_apply]
  ring

theorem hasSum_pairs_xi {s : ℂ} (hs : xi s ≠ 0) :
    HasSum (fun ρ : {ρ : ℂ // xi ρ = 0} =>
        (analyticOrderNatAt xi ρ : ℂ) * (1 / (s - ρ) - 1 / (((2 : ℝ) : ℂ) - ρ)))
      (logDeriv xi s - logDeriv xi ((2 : ℝ) : ℂ)) := by
  have h2 : xi ((2 : ℝ) : ℂ) ≠ 0 := xi_ne_zero_of_one_le_re (by simp)
  have := (hasSum_logDeriv_xi hs).sub (hasSum_logDeriv_xi h2)
  convert this using 1
  · funext ρ; ring
  · ring

theorem hasSum_pairs_completedLFunction {χ : DirichletCharacter ℂ N} (hχp : χ.IsPrimitive)
    (hχ : χ ≠ 1) {s : ℂ} (hs : completedLFunction χ s ≠ 0) :
    HasSum (fun ρ : {ρ : ℂ // completedLFunction χ ρ = 0} =>
        (analyticOrderNatAt (completedLFunction χ) ρ : ℂ) * (1 / (s - ρ) - 1 / (((2 : ℝ) : ℂ) - ρ)))
      (logDeriv (completedLFunction χ) s - logDeriv (completedLFunction χ) ((2 : ℝ) : ℂ)) := by
  have h2 : completedLFunction χ ((2 : ℝ) : ℂ) ≠ 0 :=
    completedLFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp)
  have := (hasSum_logDeriv_completedLFunction hχp hχ hs).sub
    (hasSum_logDeriv_completedLFunction hχp hχ h2)
  convert this using 1
  · funext ρ; ring
  · ring

omit [NeZero N] in
/-- **`J_x[D] = 0`** when `χ(n) = 1` for `0 < n < x`. -/
theorem J_dcoef_eq_zero (χ : DirichletCharacter ℂ N) {x : ℝ} (hx : 0 < x)
    (h : ∀ n : ℕ, 0 < n → (n : ℝ) < x → χ n = 1) :
    Integrable (fun t => bk x t * LSeries (dcoef χ) (vl t)) ∧ J x (LSeries (dcoef χ)) = 0 := by
  obtain ⟨hI, hJ⟩ := J_LSeries hx (LSeriesSummable_dcoef χ (s := 2) (by norm_num))
  refine ⟨hI, ?_⟩
  rw [hJ]
  refine (tsum_congr fun n => ?_).trans tsum_zero
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [dcoef]
  rcases lt_or_ge (n : ℝ) x with hnx | hnx
  · simp [dcoef, h n hn hnx]
  · have hK : perronK (x / n) = 0 := by
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hle : x / n ≤ 1 := (div_le_one hn0).mpr hnx
      unfold perronK
      split_ifs with h1
      · have : x / n = 1 := le_antisymm hle h1
        rw [this, Real.log_one, mul_zero]
      · rfl
    simp [hK]

theorem xi_vl_ne_zero (t : ℝ) : xi (vl t) ≠ 0 :=
  xi_ne_zero_of_one_le_re (by simp [vl])

theorem completedLFunction_vl_ne_zero {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (t : ℝ) :
    completedLFunction χ (vl t) ≠ 0 :=
  completedLFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp [vl])

theorem summable_zeros_xi_three_halves :
    Summable fun ρ : {ρ : ℂ // xi ρ = 0} =>
      (analyticOrderNatAt xi ρ : ℝ) / ‖(ρ : ℂ)‖ ^ (3 / 2 : ℝ) :=
  summable_zeros_rpow xi_entireOfOrderAtMost_one (by rw [xi_zero]; norm_num) (by norm_num)

theorem summable_zeros_L_three_halves {χ : DirichletCharacter ℂ N} (hχp : χ.IsPrimitive)
    (hχ : χ ≠ 1) :
    Summable fun ρ : {ρ : ℂ // completedLFunction χ ρ = 0} =>
      (analyticOrderNatAt (completedLFunction χ) ρ : ℝ) / ‖(ρ : ℂ)‖ ^ (3 / 2 : ℝ) :=
  summable_zeros_rpow (completedLFunction_entireOfOrderAtMost_one hχ)
    (completedLFunction_zero_ne_zero hχp hχ) (by norm_num)

/-- **The explicit formula** (Bach, Lemma 4.4 with `S = ∅`, `a = 1/2`): for `x ≥ 1` with
`χ(n) = 1` for `0 < n < x`,
`0 = D(2) K(x) + Jpair(x, 1) + J_x[T − T(2)] − Σ_ζ m_ρ Jpair(x, ρ) + Σ_L m_ρ Jpair(x, ρ)`. -/
theorem explicit_formula {χ : DirichletCharacter ℂ N} (hχp : χ.IsPrimitive) (hχ : χ ≠ 1)
    {x : ℝ} (hx : 1 ≤ x) (h : ∀ n : ℕ, 0 < n → (n : ℝ) < x → χ n = 1) :
    Integrable (fun t => bk x t * (archT χ (vl t) - archT χ ((2 : ℝ) : ℂ))) ∧
    0 = LSeries (dcoef χ) ((2 : ℝ) : ℂ) * perronK x + Jpair x 1 +
      J x (fun s => archT χ s - archT χ ((2 : ℝ) : ℂ)) -
      (∑' ρ : {ρ : ℂ // xi ρ = 0}, (analyticOrderNatAt xi ρ : ℂ) * Jpair x ρ) +
      (∑' ρ : {ρ : ℂ // completedLFunction χ ρ = 0},
        (analyticOrderNatAt (completedLFunction χ) ρ : ℂ) * Jpair x ρ) := by
  have hx0 : 0 < x := by linarith
  set D2 := LSeries (dcoef χ) ((2 : ℝ) : ℂ) with hD2
  set Zξ : ℂ → ℂ := fun s => logDeriv xi s - logDeriv xi ((2 : ℝ) : ℂ) with hZξ
  set ZL : ℂ → ℂ := fun s => logDeriv (completedLFunction χ) s -
    logDeriv (completedLFunction χ) ((2 : ℝ) : ℂ) with hZL
  set TT : ℂ → ℂ := fun s => archT χ s - archT χ ((2 : ℝ) : ℂ) with hTT
  -- the zero sums
  have : Countable {ρ : ℂ // xi ρ = 0} :=
    countable_zeros differentiable_xi (z₀ := 0) (by rw [xi_zero]; norm_num)
  have : Countable {ρ : ℂ // completedLFunction χ ρ = 0} :=
    countable_zeros (differentiable_completedLFunction hχ) (completedLFunction_zero_ne_zero hχp hχ)
  obtain ⟨hIξ, hJξ⟩ := J_zeroSum hx (fun ρ : {ρ : ℂ // xi ρ = 0} => analyticOrderNatAt xi ρ)
    (fun ρ => (ρ : ℂ)) (fun ρ => re_mem_Ioo_of_xi_eq_zero ρ.2) summable_zeros_xi_three_halves
    (Z := Zξ) (fun t => hasSum_pairs_xi (xi_vl_ne_zero t))
  obtain ⟨hIL, hJL⟩ := J_zeroSum hx
    (fun ρ : {ρ : ℂ // completedLFunction χ ρ = 0} => analyticOrderNatAt (completedLFunction χ) ρ)
    (fun ρ => (ρ : ℂ)) (fun ρ => re_mem_Ioo_of_zero hχp hχ ρ.2)
    (summable_zeros_L_three_halves hχp hχ)
    (Z := ZL) (fun t => hasSum_pairs_completedLFunction hχp hχ (completedLFunction_vl_ne_zero hχ t))
  obtain ⟨hID, hJD⟩ := J_dcoef_eq_zero χ hx0 h
  have hP1 := (integral_norm_pairQ_le.choose_spec.2 x 2 (1 / 2) hx0 (by norm_num) 1
    (by norm_num)).1
  -- the decomposition on the line
  have hdec : ∀ t, bk x t * LSeries (dcoef χ) (vl t) = D2 * bk x t + pairQ x 2 (1 / 2) 1 t +
      bk x t * TT (vl t) - bk x t * Zξ (vl t) + bk x t * ZL (vl t) := by
    intro t
    have hs : 1 < (vl t).re := by simp [vl]
    have h2 : 1 < (((2 : ℝ) : ℂ)).re := by simp
    have e1 := LSeries_dcoef_eq hχ hs
    have e2 := LSeries_dcoef_eq hχ h2
    rw [← bk_mul_pair]
    simp only [hD2, hTT, hZξ, hZL]
    rw [e1, e2]
    push_cast
    ring
  have hIT : Integrable (fun t => bk x t * TT (vl t)) := by
    have := (((hID.sub ((integrable_bk hx0).const_mul D2)).sub hP1).add hIξ).sub hIL
    refine this.congr (Filter.Eventually.of_forall fun t => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [hdec t]
    ring
  refine ⟨hIT, ?_⟩
  have hint : ∫ t, bk x t * LSeries (dcoef χ) (vl t) = D2 * (∫ t, bk x t) +
      (∫ t, pairQ x 2 (1 / 2) 1 t) + (∫ t, bk x t * TT (vl t)) - (∫ t, bk x t * Zξ (vl t)) +
      (∫ t, bk x t * ZL (vl t)) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hdec)]
    rw [integral_add _ hIL, integral_sub _ hIξ, integral_add _ hIT, integral_add _ hP1,
      integral_const_mul]
    · exact (integrable_bk hx0).const_mul _
    · exact ((integrable_bk hx0).const_mul _).add hP1
    · exact (((integrable_bk hx0).const_mul _).add hP1).add hIT
    · exact ((((integrable_bk hx0).const_mul _).add hP1).add hIT).sub hIξ
  have hK : (1 / (2 * Real.pi) : ℂ) * ∫ t, bk x t = perronK x := by
    have := J_const_one hx0
    simpa [J] using this
  have hP : (1 / (2 * Real.pi) : ℂ) * ∫ t, pairQ x 2 (1 / 2) 1 t = Jpair x 1 :=
    integral_pairQ hx (by norm_num) (by norm_num)
  have h0 : J x (LSeries (dcoef χ)) =
      D2 * ((1 / (2 * Real.pi) : ℂ) * ∫ t, bk x t) +
      (1 / (2 * Real.pi) : ℂ) * (∫ t, pairQ x 2 (1 / 2) 1 t) + J x TT - J x Zξ + J x ZL := by
    rw [J, hint]
    simp only [J]
    ring
  rw [hJD, hK, hP, hJξ, hJL] at h0
  exact h0

/-! ### The terms of the explicit formula -/

omit [NeZero N] in
theorem re_term_dcoef (χ : DirichletCharacter ℂ N) (σ : ℝ) (n : ℕ) :
    (LSeries.term (dcoef χ) (σ : ℂ) n).re =
      if n = 0 then 0 else Λ n * (1 - (χ n).re) / (n : ℝ) ^ σ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, dcoef]
    simp only [hn, ↓reduceIte]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [show ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) by
      rw [Complex.ofReal_cpow hn0]; push_cast; rfl]
    rw [Complex.div_ofReal_re]
    simp [Complex.mul_re]

omit [NeZero N] in
theorem re_chi_le_one (χ : DirichletCharacter ℂ N) (n : ℕ) : (χ n).re ≤ 1 :=
  (Complex.re_le_norm _).trans (χ.norm_le_one _)

omit [NeZero N] in
/-- `Re D(σ) ≥ 0` for `σ > 1`. -/
theorem re_LSeries_dcoef_nonneg (χ : DirichletCharacter ℂ N) {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (LSeries (dcoef χ) σ).re := by
  have h := Complex.hasSum_re (LSeriesSummable_dcoef χ (s := σ) (by simpa using hσ)).hasSum
  refine h.nonneg fun n => ?_
  rw [re_term_dcoef]
  split_ifs
  · exact le_rfl
  · have := re_chi_le_one χ n
    exact div_nonneg (mul_nonneg vonMangoldt_nonneg (by linarith))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem summable_vonMangoldtTail_terms (x : ℝ) :
    Summable fun n : ℕ => if x ≤ n then Λ n / (n : ℝ) ^ (1 + 1 / 2 : ℝ) else 0 := by
  have hs := LSeriesSummable_vonMangoldt (s := ((3 / 2 : ℝ) : ℂ)) (by norm_num)
  have hn := hs.norm
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hn
  · split_ifs
    · exact div_nonneg vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · exact le_rfl
  · rw [LSeries.norm_term_eq]
    split_ifs with h1 h2 h2
    · subst h2; simp
    · rw [Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
      simp only [Complex.ofReal_re]; norm_num
    · simp
    · exact div_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

omit [NeZero N] in
/-- `Re D(3/2) ≤ 2 Σ_{n ≥ x} Λ(n)/n^(3/2)` when `χ(n) = 1` for `0 < n < x`. -/
theorem re_LSeries_dcoef_le_tail (χ : DirichletCharacter ℂ N) {x : ℝ}
    (h : ∀ n : ℕ, 0 < n → (n : ℝ) < x → χ n = 1) :
    (LSeries (dcoef χ) ((3 / 2 : ℝ) : ℂ)).re ≤ 2 * vonMangoldtTail (1 / 2) x := by
  have h1 := Complex.hasSum_re (LSeriesSummable_dcoef χ (s := ((3 / 2 : ℝ) : ℂ))
    (by norm_num)).hasSum
  have h2 := ((summable_vonMangoldtTail_terms x).hasSum).mul_left 2
  rw [vonMangoldtTail]
  refine hasSum_le (fun n => ?_) h1 h2
  rw [re_term_dcoef]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  simp only [hn, ↓reduceIte]
  rcases lt_or_ge (n : ℝ) x with hnx | hnx
  · rw [h n (Nat.pos_of_ne_zero hn) hnx]
    simp [not_le.mpr hnx]
  · simp only [hnx, ↓reduceIte]
    rw [show (1 + 1 / 2 : ℝ) = 3 / 2 by norm_num]
    have hc : -1 ≤ (χ n).re := by
      have := Complex.abs_re_le_norm (χ n)
      have := χ.norm_le_one n
      have := neg_abs_le (χ n).re
      linarith
    have hp : 0 < (n : ℝ) ^ (3 / 2 : ℝ) :=
      Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) _
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hp]
    nlinarith [vonMangoldt_nonneg (n := n)]

/-- `g(x) = x^(−1/2) log x`. -/
noncomputable def gx (x : ℝ) : ℝ := x ^ (-(1 / 2 : ℝ)) * Real.log x

theorem re_Jpair_one (x : ℝ) :
    (Jpair x 1).re = x / (9 / 4) - (2 / 3) * gx x - (4 / 9) * x ^ (-(1 / 2 : ℝ)) - gx x := by
  have : Jpair x 1 = ((x / (9 / 4) - (2 / 3) * gx x - (4 / 9) * x ^ (-(1 / 2 : ℝ)) - gx x : ℝ) :
      ℂ) := by
    rw [Jpair, cpow_one, gx]; push_cast; ring
  rw [this, Complex.ofReal_re]

theorem re_Jpair_zero (x : ℝ) :
    (Jpair x 0).re = 4 - 2 * gx x - 4 * x ^ (-(1 / 2 : ℝ)) - gx x / 2 := by
  have : Jpair x 0 = ((4 - 2 * gx x - 4 * x ^ (-(1 / 2 : ℝ)) - gx x / 2 : ℝ) : ℂ) := by
    rw [Jpair, cpow_zero, gx]; push_cast; ring
  rw [this, Complex.ofReal_re]

theorem gx_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ gx x :=
  mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.log_nonneg hx)

/-- **`|Jpair(x, ρ)| ≤ (√x + (5/2) g(x) + x^(−1/2))/|ρ + 1/2|²`** for `Re ρ = 1/2` (Bach, proof of
Lemma 5.4: `|2 − ρ| ≥ |ρ + a|` on the critical line). -/
theorem norm_Jpair_le {x : ℝ} (hx : 1 ≤ x) {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    ‖Jpair x ρ‖ ≤ (√x + (5 / 2) * gx x + x ^ (-(1 / 2 : ℝ))) / ‖ρ + ((1 / 2 : ℝ) : ℂ)‖ ^ 2 := by
  have hx0 : 0 < x := by linarith
  set u := ρ + ((1 / 2 : ℝ) : ℂ) with hu
  set v := ((2 : ℝ) : ℂ) - ρ with hv
  have hu2 : ‖u‖ ^ 2 = 1 + ρ.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hu]; simp [hρ]; ring
  have hv2 : ‖v‖ ^ 2 = 9 / 4 + ρ.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hv]; simp [hρ]; ring
  have hu0 : 0 < ‖u‖ := by
    have : 0 < ‖u‖ ^ 2 := by rw [hu2]; positivity
    rcases (norm_nonneg u).eq_or_lt with h' | h'
    · rw [← h'] at this; simp at this
    · exact h'
  have huv : ‖u‖ ≤ ‖v‖ := by
    have : ‖u‖ ^ 2 ≤ ‖v‖ ^ 2 := by rw [hu2, hv2]; linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this
  have hu0' : u ≠ 0 := norm_pos_iff.mp hu0
  have hv0 : v ≠ 0 := norm_pos_iff.mp (hu0.trans_le huv)
  have hsum : 1 / u + 1 / v = ((5 / 2 : ℝ) : ℂ) / (u * v) := by
    rw [div_add_div _ _ hu0' hv0, hu, hv]; push_cast; ring
  have hJ : Jpair x ρ = (x : ℂ) ^ ρ / u ^ 2 -
      ((gx x : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) / (u * v)) - ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) / u ^ 2 := by
    rw [← hsum, Jpair, gx]; rw [← hu, ← hv]; push_cast; ring
  have hxρ : ‖(x : ℂ) ^ ρ‖ = √x := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, hρ, Real.sqrt_eq_rpow]
  have hg0 := gx_nonneg hx
  have h1 : ‖(x : ℂ) ^ ρ / u ^ 2‖ = √x / ‖u‖ ^ 2 := by rw [norm_div, norm_pow, hxρ]
  have h2 : ‖((gx x : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) / (u * v))‖ ≤ (5 / 2) * gx x / ‖u‖ ^ 2 := by
    rw [norm_mul, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hg0, Real.norm_of_nonneg (by norm_num)]
    have : ‖u‖ ^ 2 ≤ ‖u‖ * ‖v‖ := by rw [sq]; exact mul_le_mul_of_nonneg_left huv hu0.le
    rw [mul_div_assoc', mul_comm (gx x)]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) this
  have h3 : ‖((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) / u ^ 2‖ = x ^ (-(1 / 2 : ℝ)) / ‖u‖ ^ 2 := by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)]
  rw [hJ]
  calc ‖(x : ℂ) ^ ρ / u ^ 2 - ((gx x : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) / (u * v)) -
        ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) / u ^ 2‖
      ≤ ‖(x : ℂ) ^ ρ / u ^ 2‖ + ‖((gx x : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) / (u * v))‖ +
          ‖((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) / u ^ 2‖ :=
        (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ ≤ √x / ‖u‖ ^ 2 + (5 / 2) * gx x / ‖u‖ ^ 2 + x ^ (-(1 / 2 : ℝ)) / ‖u‖ ^ 2 := by
        rw [h1, h3]; gcongr
    _ = _ := by ring

end ArcsMiller
