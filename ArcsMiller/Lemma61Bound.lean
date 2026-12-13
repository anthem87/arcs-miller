/-
Copyright (c) 2026 Antonio Mennillo.
SPDX-License-Identifier: AGPL-3.0-or-later
-/
import ArcsMiller.Lemma61

/-!
# Bach's Lemma 6.1 for a primitive character: the inequality

From the explicit formula (`ArcsMiller.explicit_formula`) to the inequality of Lemma 6.1 at
`a = 1/2`, for a primitive character `χ ≠ 1` modulo `N`, under RH and GRH for `χ`.

* The archimedean term: for even `χ` it is `Jpair(x, 0)` (`J_archT_even`); for odd `χ` its real
  part is at least `−g(x)/3` (`re_J_archT_odd_ge`), from `J_x[∫₀¹ u^s/(1 + u) du] ≥ 0`.
* The zero sums: `‖Σ m_ρ Jpair(x, ρ)‖ ≤ C(x) Σ m_ρ/(1 + γ²)` on the critical line
  (`norm_tsum_Jpair_le`); `Σ_ζ ≤ γ + 2 − log 4π` (from `Σ m_ρ/|ρ|²`), and `Σ_L` from
  `LeanBase.Classical.hasSum_zeros_of_grh_one_even`/`_odd` (the case `β = 1` of the sum over
  zeros, Bach's Lemma 5.4).
* `bach_lemma61_primitive`: the inequality of Lemma 6.1 with `log N`.
-/

namespace ArcsMiller

open Complex MeasureTheory LeanBase.Classical DirichletCharacter
open ArithmeticFunction hiding log
open scoped LSeries.notation

variable {N : ℕ} [NeZero N]

/-! ### The archimedean term -/

omit [NeZero N] in
theorem archT_of_even {χ : DirichletCharacter ℂ N} (hev : χ.Even) (s : ℂ) :
    archT χ s = 1 / s := by
  have : gammaFactor χ = Gammaℝ := funext hev.gammaFactor_def
  simp [archT, this]

omit [NeZero N] in
theorem archT_of_odd {χ : DirichletCharacter ℂ N} (hod : χ.Odd) {s : ℂ} (hs : 0 < s.re) :
    archT χ s = mellin gammaRatioKernel s := by
  have : gammaFactor χ = Gammaℝ ∘ fun w => w + 1 := funext hod.gammaFactor_def
  have hs1 : 0 < (s + 1).re := by simp; linarith
  rw [archT, this, logDeriv_comp (f := Gammaℝ) (g := fun w : ℂ => w + 1) (x := s)
    (differentiableAt_Gammaℝ hs1) (differentiableAt_id.add_const 1), deriv_add_const,
    deriv_id'', mul_one, one_div_add_logDeriv_Gammaℝ_sub hs]

omit [NeZero N] in
/-- **Even `χ`**: `J_x[T − T(2)] = Jpair(x, 0)`, since `T(s) = 1/s`. -/
theorem J_archT_even {χ : DirichletCharacter ℂ N} (hev : χ.Even) {x : ℝ} (hx : 1 ≤ x) :
    J x (fun s => archT χ s - archT χ ((2 : ℝ) : ℂ)) = Jpair x 0 := by
  have h := integral_pairQ hx (w := 0) (by norm_num) (by norm_num)
  have e : ∀ t, bk x t * (archT χ (vl t) - archT χ ((2 : ℝ) : ℂ)) = pairQ x 2 (1 / 2) 0 t := by
    intro t
    rw [archT_of_even hev, archT_of_even hev, ← bk_mul_pair, sub_zero, sub_zero]
  simp only [J]
  simp only [e]
  exact h

theorem perronK_of_one_le {x : ℝ} (hx : 1 ≤ x) : perronK x = gx x := by
  simp [perronK, gx, hx]

omit [NeZero N] in
/-- **Odd `χ`**: `−Re J_x[T − T(2)] ≤ g(x)/3`, since `T(s) = M(s) = ∫₀¹ u^s/(1 + u) du`,
`Re J_x[M] ≥ 0` and `0 ≤ M(2) ≤ 1/3`. -/
theorem re_J_archT_odd_ge {χ : DirichletCharacter ℂ N} (hod : χ.Odd) {x : ℝ} (hx : 1 ≤ x) :
    -(J x (fun s => archT χ s - archT χ ((2 : ℝ) : ℂ))).re ≤ gx x / 3 := by
  have hx0 : 0 < x := by linarith
  obtain ⟨hIM, r, hr0, hJM⟩ := J_gammaRatio hx0
  obtain ⟨M2, hM2, hM20, hM21⟩ := mellin_gammaRatioKernel_ofReal (y := 2) (by norm_num)
  have h2 : archT χ ((2 : ℝ) : ℂ) = (M2 : ℂ) := by
    rw [archT_of_odd hod (by simp), hM2]
  have hpt : ∀ t, bk x t * (archT χ (vl t) - archT χ ((2 : ℝ) : ℂ)) =
      bk x t * mellin gammaRatioKernel (vl t) - (M2 : ℂ) * bk x t := by
    intro t
    rw [archT_of_odd hod (by simp [vl]), h2]
    ring
  have hJ : J x (fun s => archT χ s - archT χ ((2 : ℝ) : ℂ)) = (r : ℂ) - (M2 : ℂ) * gx x := by
    rw [J, integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_sub hIM ((integrable_bk hx0).const_mul _), integral_const_mul, mul_sub,
      mul_left_comm]
    have hK : (1 / (2 * Real.pi) : ℂ) * ∫ t, bk x t = perronK x := by
      have := J_const_one hx0
      simpa [J] using this
    rw [hK, perronK_of_one_le hx, ← hJM, J]
  rw [hJ]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
    sub_zero]
  have hg := gx_nonneg hx
  have : M2 ≤ 1 / 3 := by linarith [show (1 : ℝ) / (2 + 1) = 1 / 3 by norm_num]
  nlinarith

/-! ### The sums over zeros -/

theorem normSq_add_half {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    ‖ρ + ((1 / 2 : ℝ) : ℂ)‖ ^ 2 = 1 + ρ.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [hρ]; ring

/-- `C(x) = √x + (5/2) g(x) + x^(−1/2)`. -/
noncomputable def cx (x : ℝ) : ℝ := √x + (5 / 2) * gx x + x ^ (-(1 / 2 : ℝ))

theorem cx_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ cx x := by
  have := gx_nonneg hx
  have : 0 ≤ x ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
  unfold cx; positivity

/-- **The sum over zeros on the critical line**: if `Re ρ_i = 1/2` and
`Σ m_i/(1 + (Im ρ_i)²) = S`, then `‖Σ m_i Jpair(x, ρ_i)‖ ≤ C(x) S`. -/
theorem norm_tsum_Jpair_le {ι : Type*} {x : ℝ} (hx : 1 ≤ x) (m : ι → ℕ) (ρ : ι → ℂ)
    (hρ : ∀ i, (ρ i).re = 1 / 2) {S : ℝ}
    (hS : HasSum (fun i => (m i : ℝ) * (1 / (1 + (ρ i).im ^ 2))) S) :
    ‖∑' i, (m i : ℂ) * Jpair x (ρ i)‖ ≤ cx x * S := by
  refine tsum_of_norm_bounded (hS.mul_left (cx x)) fun i => ?_
  rw [norm_mul, Complex.norm_natCast]
  have h := norm_Jpair_le hx (hρ i)
  rw [normSq_add_half (hρ i)] at h
  calc (m i : ℝ) * ‖Jpair x (ρ i)‖ ≤ (m i : ℝ) * (cx x / (1 + (ρ i).im ^ 2)) :=
        mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    _ = cx x * ((m i : ℝ) * (1 / (1 + (ρ i).im ^ 2))) := by ring

/-- `Σ_ζ m_ρ/(1 + γ²) ≤ γ + 2 − log 4π` under RH, from `Σ m_ρ/|ρ|²` (Bach (3.13)). -/
theorem hasSum_xi_zeros_le (hRH : RiemannHypothesis) :
    ∃ S, HasSum (fun ρ : {ρ : ℂ // xi ρ = 0} =>
        (analyticOrderNatAt xi ρ : ℝ) * (1 / (1 + (ρ : ℂ).im ^ 2))) S ∧
      S ≤ Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi) := by
  have h := hasSum_inv_normSq_xi_zeros hRH
  have hle : ∀ ρ : {ρ : ℂ // xi ρ = 0},
      (analyticOrderNatAt xi ρ : ℝ) * (1 / (1 + (ρ : ℂ).im ^ 2)) ≤
        (analyticOrderNatAt xi ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2 := by
    intro ρ
    have hr := re_eq_half_of_xi_eq_zero hRH ρ.2
    have hn : ‖(ρ : ℂ)‖ ^ 2 = 1 / 4 + (ρ : ℂ).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hr]; ring
    rw [hn, mul_one_div]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith)
  have hs : Summable fun ρ : {ρ : ℂ // xi ρ = 0} =>
      (analyticOrderNatAt xi ρ : ℝ) * (1 / (1 + (ρ : ℂ).im ^ 2)) :=
    Summable.of_nonneg_of_le (fun ρ => by positivity) hle h.summable
  exact ⟨_, hs.hasSum, hasSum_le hle hs.hasSum h⟩

/-! ### The inequality -/

theorem LSeries_dcoef_eq_logDeriv (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    LSeries (dcoef χ) s = -(deriv riemannZeta s / riemannZeta s) + logDeriv (LFunction χ) s := by
  rw [dcoef_eq, LSeries_sub (LSeriesSummable_vonMangoldt hs)
    (LSeriesSummable_twist_vonMangoldt χ hs), LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs,
    LSeries_twist_vonMangoldt_eq_logDeriv χ hs, neg_div]
  ring

/-- `Re L'/L(3/2, χ) ≤ Re ζ'/ζ(3/2) + 2 Σ_{n ≥ x} Λ(n)/n^(3/2)` when `χ(n) = 1` for `0 < n < x`. -/
theorem re_logDeriv_LFunction_le (χ : DirichletCharacter ℂ N) {x : ℝ}
    (h : ∀ n : ℕ, 0 < n → (n : ℝ) < x → χ n = 1) :
    (logDeriv (LFunction χ) (3 / 2)).re ≤
      (deriv riemannZeta (3 / 2) / riemannZeta (3 / 2)).re + 2 * vonMangoldtTail (1 / 2) x := by
  have h1 := re_LSeries_dcoef_le_tail χ h
  have e : (((3 / 2 : ℝ)) : ℂ) = 3 / 2 := by push_cast; ring
  rw [e, LSeries_dcoef_eq_logDeriv χ (by norm_num)] at h1
  simp only [Complex.add_re, Complex.neg_re] at h1
  linarith

omit [NeZero N] in
theorem parity_of_even {χ : DirichletCharacter ℂ N} (hev : χ.Even) : parity χ = 0 := by
  have h1 : χ (-1) = 1 := hev
  simp [parity, h1]

omit [NeZero N] in
theorem parity_of_odd {χ : DirichletCharacter ℂ N} (hod : χ.Odd) : parity χ = 1 := by
  have h1 : χ (-1) = -1 := hod
  have h2 : (-1 : ℂ) ≠ 1 := by norm_num
  simp [parity, h1, h2]

omit [NeZero N] in
theorem parity_nonneg (χ : DirichletCharacter ℂ N) : 0 ≤ parity χ := by
  unfold parity; split_ifs <;> norm_num

/-- **Bach, Lemma 6.1, for a primitive character** (`a = 1/2`, `x ≥ 64`): if `χ ≠ 1` is primitive
modulo `N`, RH holds, the zeros of `Λ(s, χ)` lie on `Re s = 1/2`, and `χ(n) = 1` for `0 < n < x`,
then `√x/(a + 1)² ≤ (1/(2a + 1))(1 + r(x))[log N + t(x)] + s(x)`. -/
theorem bach_lemma61_primitive {χ : DirichletCharacter ℂ N} (hχp : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hRH : RiemannHypothesis) (hGRH : ∀ ρ : ℂ, completedLFunction χ ρ = 0 → ρ.re = 1 / 2)
    {x : ℝ} (hx : 64 ≤ x) (h : ∀ n : ℕ, 0 < n → (n : ℝ) < x → χ n = 1) :
    √x / ((1 / 2 : ℝ) + 1) ^ 2 ≤
      (1 / (2 * (1 / 2 : ℝ) + 1)) * (1 + bachR (1 / 2) x) *
          (Real.log N + bachT (1 / 2) (parity χ) x)
        + bachS (1 / 2) (parity χ) x := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  obtain ⟨-, hEF⟩ := explicit_formula hχp hχ hx1 h
  -- the real parts
  set D2 := LSeries (dcoef χ) ((2 : ℝ) : ℂ) with hD2
  set JT := J x (fun s => archT χ s - archT χ ((2 : ℝ) : ℂ)) with hJT
  set Zζ := ∑' ρ : {ρ : ℂ // xi ρ = 0}, (analyticOrderNatAt xi ρ : ℂ) * Jpair x ρ with hZζ
  set ZL := ∑' ρ : {ρ : ℂ // completedLFunction χ ρ = 0},
    (analyticOrderNatAt (completedLFunction χ) ρ : ℂ) * Jpair x ρ with hZL
  have hre := congrArg Complex.re hEF
  simp only [Complex.zero_re, Complex.add_re, Complex.sub_re, Complex.re_mul_ofReal] at hre
  rw [re_Jpair_one x] at hre
  have hD0 : 0 ≤ D2.re := re_LSeries_dcoef_nonneg χ (σ := 2) (by norm_num)
  have hK0 := perronK_nonneg x
  -- the quantities in `√x`
  set q := √x with hq
  have hq0 : 0 < q := Real.sqrt_pos.mpr hx0
  have hq8 : 8 ≤ q := by
    rw [hq, show (8 : ℝ) = √64 by rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hx
  have hxq : x = q ^ 2 := (Real.sq_sqrt hx0.le).symm
  have hneg : x ^ (-(1 / 2 : ℝ)) = q⁻¹ := by
    rw [Real.rpow_neg hx0.le, ← Real.sqrt_eq_rpow]
  set lx := Real.log x with hlx
  have hlx0 : 0 ≤ lx := Real.log_nonneg hx1
  have hlx2 : lx ≤ 2 * q := by
    have := Real.log_le_rpow_div hx0.le (ε := 1 / 2) (by norm_num)
    rw [← Real.sqrt_eq_rpow] at this
    linarith
  have hg : gx x = lx / q := by rw [gx, hneg]; ring
  have hg2 : gx x ≤ 2 := by
    rw [hg, div_le_iff₀ hq0]; linarith
  have hg0 := gx_nonneg hx1
  set hh := x ^ (-(1 / 2 : ℝ)) with hhh
  have hh8 : hh ≤ 1 / 8 := by
    rw [hneg]; rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hq8
  have hh0 : 0 ≤ hh := by rw [hneg]; positivity
  -- the archimedean term, the sum over the zeros of `L`, and the parity
  obtain ⟨ψv, hSL, hψ, hT⟩ : ∃ ψv : ℝ,
      HasSum (fun ρ : {ρ : ℂ // completedLFunction χ ρ = 0} =>
        (analyticOrderNatAt (completedLFunction χ) ρ : ℝ) * (1 / (1 + (ρ : ℂ).im ^ 2)))
        ((logDeriv (LFunction χ) (3 / 2)).re - Real.log Real.pi / 2 + ψv / 2 + Real.log N / 2) ∧
      ψv = (Complex.digamma ((((1 / 2 : ℝ) + parity χ + 1) / 2 : ℝ) : ℂ)).re ∧
      (5 / 3) * gx x + (4 / 9) * hh - JT.re ≤ (5 / 2) * gx x + hh := by
    rcases χ.even_or_odd with hev | hod
    · refine ⟨_, hasSum_zeros_of_grh_one_even hχp hχ hev hGRH, ?_, ?_⟩
      · rw [parity_of_even hev]; norm_num
      · rw [hJT, J_archT_even hev hx1, re_Jpair_zero x]
        nlinarith
    · refine ⟨_, hasSum_zeros_of_grh_one_odd hχp hχ hod hGRH, ?_, ?_⟩
      · rw [parity_of_odd hod]; norm_num
      · have := re_J_archT_odd_ge hod hx1
        rw [← hJT] at this
        linarith
  -- the sums over zeros
  obtain ⟨Sζ, hSζ, hSζle⟩ := hasSum_xi_zeros_le hRH
  have hZζb : ‖Zζ‖ ≤ cx x * Sζ :=
    norm_tsum_Jpair_le hx1 (fun ρ : {ρ : ℂ // xi ρ = 0} => analyticOrderNatAt xi ρ)
      (fun ρ => (ρ : ℂ)) (fun ρ => re_eq_half_of_xi_eq_zero hRH ρ.2) hSζ
  have hZLb := norm_tsum_Jpair_le hx1
    (fun ρ : {ρ : ℂ // completedLFunction χ ρ = 0} => analyticOrderNatAt (completedLFunction χ) ρ)
    (fun ρ => (ρ : ℂ)) (fun ρ => hGRH ρ ρ.2) hSL
  rw [← hZL] at hZLb
  have hZζr := (Complex.abs_re_le_norm Zζ).trans hZζb
  have hZLr := (Complex.abs_re_le_norm ZL).trans hZLb
  have hLd := re_logDeriv_LFunction_le χ h
  -- `t(x)`
  set P := (Real.log N + bachT (1 / 2) (parity χ) x) / 2 with hP
  have hSP : Sζ + ((logDeriv (LFunction χ) (3 / 2)).re - Real.log Real.pi / 2 + ψv / 2 +
      Real.log N / 2) ≤ P := by
    have e1 : (((1 + 1 / 2 : ℝ)) : ℂ) = 3 / 2 := by push_cast; ring
    rw [hP, bachT, e1, ← hψ]
    linarith
  have hcx0 := cx_nonneg hx1
  have hmain : x / (9 / 4) ≤ ((5 / 2) * gx x + hh) + cx x * P := by
    have := abs_le.mp hZζr
    have := abs_le.mp hZLr
    have : 0 ≤ D2.re * perronK x := mul_nonneg hD0 hK0
    have : cx x * (Sζ + ((logDeriv (LFunction χ) (3 / 2)).re - Real.log Real.pi / 2 + ψv / 2 +
      Real.log N / 2)) ≤ cx x * P := mul_le_mul_of_nonneg_left hSP hcx0
    nlinarith
  -- division by `√x`
  set r := bachR (1 / 2) x with hr
  have hrq : r = ((5 / 2) * lx + 1) / q ^ 2 := by
    rw [hr, bachR, ← hxq, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one, ← hlx]; ring
  have hcxq : cx x = q * (1 + r) := by
    rw [cx, ← hhh, hneg, hrq, gx, ← hhh, hneg]
    field_simp
    ring
  have hWq : (5 / 2) * gx x + hh = q * r := by
    rw [hg, hneg, hrq]
    field_simp
  have hsr : r ≤ bachS (1 / 2) (parity χ) x := by
    rw [bachS, hr, bachR, show (1 / 2 : ℝ) + 2 = 5 / 2 by norm_num]
    have := parity_nonneg χ
    have : 0 < x ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hx0 _
    have : 0 ≤ parity χ / ((1 / 2 - 2) ^ 2 * x ^ (5 / 2 : ℝ)) := by positivity
    linarith
  rw [hWq, hcxq, hxq] at hmain
  have hdiv : q / (9 / 4) ≤ r + (1 + r) * P := by
    have h3 : q * (q / (9 / 4)) ≤ q * (r + (1 + r) * P) := by nlinarith
    exact le_of_mul_le_mul_left h3 hq0
  have e2 : (1 / (2 * (1 / 2 : ℝ) + 1)) * (1 + r) * (Real.log N + bachT (1 / 2) (parity χ) x) =
      (1 + r) * P := by rw [hP]; ring
  rw [e2, show ((1 / 2 : ℝ) + 1) ^ 2 = 9 / 4 by norm_num]
  linarith

end ArcsMiller
