/-
Copyright (c) 2026 Antonio Mennillo.
SPDX-License-Identifier: AGPL-3.0-or-later
-/
import LeanBase.Classical.Analytic.Perron
import LeanBase.Classical.Analytic.Xi
import LeanBase.Classical.Analytic.GammaRatio
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Bach's explicit formula (Lemma 4.4) at `a = 1/2`

Bach, *Explicit bounds for primality testing and related problems* (1990), §4: for the kernel
`x^s/(s + a)²` on the line `Re s = 2`,

`J_x[F] = (1/2πi) ∫_{(2)} x^s/(s + a)² F(s) ds`, here `a = 1/2`.

* `J_LSeries` : for a Dirichlet series, `J_x[Σ b(n) n^(−s)] = Σ_n b(n) K(x/n)`, with
  `K(y) = y^(−1/2) log y` for `y ≥ 1` and `0` for `y < 1` (Lemma 4.1, `LeanBase.Classical.perron_sq`).

This file sets up the line integral; the decomposition over the zeros is in `ArcsMiller.Lemma61`.
-/

namespace ArcsMiller

open Complex MeasureTheory LeanBase.Classical
open ArithmeticFunction hiding log

/-- The line `Re s = 2`. -/
noncomputable abbrev vl (t : ℝ) : ℂ := ((2 : ℝ) : ℂ) + t * I

/-- Bach's kernel `x^s/(s + 1/2)²` on the line `Re s = 2`. -/
noncomputable def bk (x t : ℝ) : ℂ := (x : ℂ) ^ vl t * (1 / (vl t + ((1 / 2 : ℝ) : ℂ)) ^ 2)

/-- `J_x[F] = (1/2π) ∫ x^s/(s + 1/2)² F(s) dt`, `s = 2 + it`. -/
noncomputable def J (x : ℝ) (F : ℂ → ℂ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, bk x t * F (vl t)

/-- `K(y) = y^(−1/2) log y` for `y ≥ 1`, `0` otherwise. -/
noncomputable def perronK (y : ℝ) : ℝ := if 1 ≤ y then y ^ (-(1 / 2 : ℝ)) * Real.log y else 0

theorem perronK_nonneg (y : ℝ) : 0 ≤ perronK y := by
  unfold perronK
  split_ifs with h
  · exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.log_nonneg h)
  · exact le_rfl

theorem integrable_bk {x : ℝ} (hx : 0 < x) : Integrable (bk x) :=
  integrable_cpow_mul (integrable_inv_sq (σ := 2) (b := ((1 / 2 : ℝ) : ℂ)) (by norm_num)) hx 2

theorem norm_bk {x : ℝ} (hx : 0 < x) (t : ℝ) :
    ‖bk x t‖ = x ^ (2 : ℝ) * ‖1 / (vl t + ((1 / 2 : ℝ) : ℂ)) ^ 2‖ := by
  rw [bk, norm_mul, norm_cpow_vertical hx]

/-- `J_x[1] = K(x)`. -/
theorem J_const_one {x : ℝ} (hx : 0 < x) : J x (fun _ => 1) = perronK x := by
  have := perron_sq (a := 1 / 2) (c := 2) (by norm_num) (by norm_num) hx
  simp only [J, bk, mul_one, vl]
  rw [this, perronK]
  split_ifs <;> simp

theorem bk_mul_term_natCast {x : ℝ} (hx : 0 < x) (b : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    bk x t * LSeries.term b (vl t) n =
      b n * (((x / n : ℝ) : ℂ) ^ vl t * (1 / (vl t + ((1 / 2 : ℝ) : ℂ)) ^ 2)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hsplit : (x : ℂ) ^ vl t = ((x / n : ℝ) : ℂ) ^ vl t * ((n : ℝ) : ℂ) ^ vl t := by
    rw [← mul_cpow_ofReal_nonneg (by positivity) hn0.le, ← Complex.ofReal_mul,
      div_mul_cancel₀ _ hn0.ne']
  have hnc : ((n : ℝ) : ℂ) ^ vl t ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; push_cast; exact fun h => hn (by exact_mod_cast h.1)
  rw [LSeries.term_of_ne_zero hn, bk, hsplit]
  push_cast at hnc ⊢
  field_simp

/-- **`J_x` of a Dirichlet series** absolutely convergent on `Re s = 2`:
`J_x[Σ b(n) n^(−s)] = Σ_n b(n) K(x/n)`, and the integrand is integrable. -/
theorem J_LSeries {x : ℝ} (hx : 0 < x) {b : ℕ → ℂ} (hb : LSeriesSummable b 2) :
    Integrable (fun t => bk x t * LSeries b (vl t)) ∧
      J x (LSeries b) = ∑' n, b n * perronK (x / n) := by
  set F : ℕ → ℝ → ℂ := fun n t => bk x t * LSeries.term b (vl t) n with hF
  set C₀ := ∫ t : ℝ, ‖1 / (vl t + ((1 / 2 : ℝ) : ℂ)) ^ 2‖ with hC₀
  have hint0 : Integrable fun t : ℝ => 1 / (vl t + ((1 / 2 : ℝ) : ℂ)) ^ 2 :=
    integrable_inv_sq (σ := 2) (b := ((1 / 2 : ℝ) : ℂ)) (by norm_num)
  have hFint : ∀ n, Integrable (F n) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hF, LSeries.term_zero]
    · have : F n = fun t => b n * (((x / n : ℝ) : ℂ) ^ vl t *
          (1 / (vl t + ((1 / 2 : ℝ) : ℂ)) ^ 2)) := by
        funext t; exact bk_mul_term_natCast hx b hn t
      rw [this]
      have hxn : 0 < x / n := by
        have : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
        positivity
      exact (integrable_cpow_mul hint0 hxn 2).const_mul _
  have hFnorm : ∀ n, ∫ t, ‖F n t‖ = ‖LSeries.term b 2 n‖ * (x ^ (2 : ℝ) * C₀) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hF, LSeries.term_zero]
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hpt : ∀ t, ‖F n t‖ = (‖b n‖ / (n : ℝ) ^ (2 : ℝ) * x ^ (2 : ℝ)) *
          ‖1 / (vl t + ((1 / 2 : ℝ) : ℂ)) ^ 2‖ := by
        intro t
        simp only [hF]
        rw [norm_mul, norm_bk hx, LSeries.term_of_ne_zero hn, norm_div (b n),
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
        simp only [vl, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, zero_mul, add_zero]
        ring
      rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
        LSeries.norm_term_eq]
      simp only [hn, ↓reduceIte]
      simp only [hC₀]
      norm_num
      ring
  have hsum : Summable fun n => ∫ t, ‖F n t‖ := by
    simp_rw [hFnorm]
    exact (summable_norm_iff.mpr hb).mul_right _
  have hInt := integrable_tsum_of_summable_integral_norm hFint hsum
  have hfun : (fun t => bk x t * LSeries b (vl t)) = fun t => ∑' n, F n t := by
    funext t
    simp only [hF, LSeries]
    exact (tsum_mul_left).symm
  refine ⟨hfun ▸ hInt, ?_⟩
  have hswap := integral_tsum_of_summable_integral_norm hFint hsum
  rw [J, hfun, ← hswap, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hF, LSeries.term_zero, perronK]
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hxn : 0 < x / n := by positivity
    have : F n = fun t => b n * (((x / n : ℝ) : ℂ) ^ vl t *
        (1 / (vl t + ((1 / 2 : ℝ) : ℂ)) ^ 2)) := by
      funext t; exact bk_mul_term_natCast hx b hn t
    rw [this, integral_const_mul]
    have hp := perron_sq (a := 1 / 2) (c := 2) (by norm_num) (by norm_num) hxn
    simp only [vl] at hp ⊢
    rw [mul_left_comm, hp, perronK]
    split_ifs <;> simp

/-- The value of `J_x` on a pair `1/(s − w) − 1/(2 − w)`, `Re w < 2`, `x ≥ 1`. -/
noncomputable def Jpair (x : ℝ) (w : ℂ) : ℂ :=
  (x : ℂ) ^ w / (w + ((1 / 2 : ℝ) : ℂ)) ^ 2 -
    ((x ^ (-(1 / 2 : ℝ)) * Real.log x : ℝ) : ℂ) / (w + ((1 / 2 : ℝ) : ℂ)) -
    ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) / (w + ((1 / 2 : ℝ) : ℂ)) ^ 2 -
    ((x ^ (-(1 / 2 : ℝ)) * Real.log x : ℝ) : ℂ) / (((2 : ℝ) : ℂ) - w)

theorem bk_mul_pair (x : ℝ) (w : ℂ) (t : ℝ) :
    bk x t * (1 / (vl t - w) - 1 / (((2 : ℝ) : ℂ) - w)) = pairQ x 2 (1 / 2) w t := by
  simp only [bk, pairQ, vl]

theorem integral_pairQ {x : ℝ} (hx : 1 ≤ x) {w : ℂ} (hw : w.re < 2)
    (hwa : w + ((1 / 2 : ℝ) : ℂ) ≠ 0) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, pairQ x 2 (1 / 2) w t = Jpair x w := by
  have hx0 : 0 < x := by linarith
  have h2w : ((2 : ℝ) : ℂ) - w ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hsplit : ∀ t, pairQ x 2 (1 / 2) w t =
      (x : ℂ) ^ vl t * (1 / ((vl t + ((1 / 2 : ℝ) : ℂ)) ^ 2 * (vl t - w))) -
      (1 / (((2 : ℝ) : ℂ) - w)) * bk x t := by
    intro t
    have h1 : vl t + ((1 / 2 : ℝ) : ℂ) ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp [vl] at this; linarith
    have h2 : vl t - w ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp [vl] at this; linarith
    rw [← bk_mul_pair, bk]
    field_simp
  have hI1 : Integrable fun t => (x : ℂ) ^ vl t *
      (1 / ((vl t + ((1 / 2 : ℝ) : ℂ)) ^ 2 * (vl t - w))) := by
    have hb : 0 < (2 : ℝ) + (-w).re := by simp; linarith
    have hd : 0 < (2 : ℝ) + (((1 / 2 : ℝ) : ℂ)).re := by norm_num
    have hI := (integrable_sub_inv hb hd).const_mul (1 / (w + ((1 / 2 : ℝ) : ℂ)) ^ 2) |>.sub
      ((integrable_inv_sq hd).const_mul (1 / (w + ((1 / 2 : ℝ) : ℂ))))
    refine (integrable_cpow_mul hI hx0 2).congr (Filter.Eventually.of_forall fun t => ?_)
    have h1 : vl t + ((1 / 2 : ℝ) : ℂ) ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp [vl] at this; linarith
    have h2 : vl t - w ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp [vl] at this; linarith
    have h2' : ((2 : ℝ) : ℂ) + t * I + -w ≠ 0 := by rw [← sub_eq_add_neg]; exact h2
    simp only [vl, Pi.sub_apply] at h1 h2 ⊢
    field_simp
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hsplit),
    integral_sub hI1 ((integrable_bk hx0).const_mul _), integral_const_mul, mul_sub]
  have hp : (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, (x : ℂ) ^ vl t *
      (1 / ((vl t + ((1 / 2 : ℝ) : ℂ)) ^ 2 * (vl t - w))) = _ :=
    perron_sq_pole (a := 1 / 2) (c := 2) (by norm_num) (by norm_num) (w := w) hw hwa hx0
  have hq : (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, bk x t = _ :=
    perron_sq (a := 1 / 2) (c := 2) (by norm_num) (by norm_num) hx0
  rw [hp, mul_left_comm, hq]
  simp only [hx, ↓reduceIte, Jpair]
  ring

/-- **`J_x` of a sum over zeros.** If `Z(s) = Σ_i m_i (1/(s − ρ_i) − 1/(2 − ρ_i))` on `Re s = 2`, with
`0 < Re ρ_i < 1` and `Σ m_i/|ρ_i|^(3/2) < ∞`, then `J_x[Z] = Σ_i m_i Jpair(x, ρ_i)`. -/
theorem J_zeroSum {ι : Type*} [Countable ι] {x : ℝ} (hx : 1 ≤ x) (m : ι → ℕ) (ρ : ι → ℂ)
    (hρ : ∀ i, 0 < (ρ i).re ∧ (ρ i).re < 1)
    (hsum : Summable fun i => (m i : ℝ) / ‖ρ i‖ ^ (3 / 2 : ℝ))
    {Z : ℂ → ℂ}
    (hZ : ∀ t : ℝ, HasSum (fun i => (m i : ℂ) * (1 / (vl t - ρ i) - 1 / (((2 : ℝ) : ℂ) - ρ i)))
      (Z (vl t))) :
    Integrable (fun t => bk x t * Z (vl t)) ∧ J x Z = ∑' i, (m i : ℂ) * Jpair x (ρ i) := by
  have hx0 : 0 < x := by linarith
  obtain ⟨K, hK0, hK⟩ := integral_norm_pairQ_le
  set F : ι → ℝ → ℂ := fun i t => (m i : ℂ) * pairQ x 2 (1 / 2) (ρ i) t with hF
  have hpair : ∀ i, Integrable (pairQ x 2 (1 / 2) (ρ i)) ∧
      ∫ t, ‖pairQ x 2 (1 / 2) (ρ i) t‖ ≤ K * x ^ (2 : ℝ) * ‖((2 : ℝ) : ℂ) - ρ i‖ ^ (-(3 / 2 : ℝ)) :=
    fun i => hK x 2 (1 / 2) hx0 (by norm_num) (ρ i) (by linarith [(hρ i).2])
  have hFint : ∀ i, Integrable (F i) := fun i => (hpair i).1.const_mul _
  have hρpos : ∀ i, 0 < ‖ρ i‖ := fun i =>
    norm_pos_iff.mpr fun h => by have := (hρ i).1; rw [h] at this; simp at this
  have h2ρ : ∀ i, ‖ρ i‖ / 3 ≤ ‖((2 : ℝ) : ℂ) - ρ i‖ := by
    intro i
    have h1 : 1 ≤ ‖((2 : ℝ) : ℂ) - ρ i‖ :=
      le_trans (by simp; linarith [(hρ i).2]) (Complex.re_le_norm _)
    have h2 : ‖ρ i‖ ≤ ‖((2 : ℝ) : ℂ) - ρ i‖ + 2 := by
      have := norm_sub_le (((2 : ℝ) : ℂ)) (((2 : ℝ) : ℂ) - ρ i)
      rw [sub_sub_cancel] at this
      have h22 : ‖((2 : ℝ) : ℂ)‖ = 2 := by simp
      linarith
    linarith
  have hbound : ∀ i, ∫ t, ‖F i t‖ ≤ (K * x ^ (2 : ℝ) * 3 ^ (3 / 2 : ℝ)) *
      ((m i : ℝ) / ‖ρ i‖ ^ (3 / 2 : ℝ)) := by
    intro i
    have e : ∫ t, ‖F i t‖ = (m i : ℝ) * ∫ t, ‖pairQ x 2 (1 / 2) (ρ i) t‖ := by
      simp only [hF, norm_mul, Complex.norm_natCast]
      exact integral_const_mul _ _
    rw [e]
    have hpow : ‖((2 : ℝ) : ℂ) - ρ i‖ ^ (-(3 / 2 : ℝ)) ≤ 3 ^ (3 / 2 : ℝ) / ‖ρ i‖ ^ (3 / 2 : ℝ) := by
      calc ‖((2 : ℝ) : ℂ) - ρ i‖ ^ (-(3 / 2 : ℝ)) ≤ (‖ρ i‖ / 3) ^ (-(3 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by have := hρpos i; positivity) (h2ρ i) (by norm_num)
        _ = 3 ^ (3 / 2 : ℝ) / ‖ρ i‖ ^ (3 / 2 : ℝ) := by
            rw [Real.div_rpow (hρpos i).le (by norm_num), Real.rpow_neg (by positivity),
              Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
            field_simp
    calc (m i : ℝ) * ∫ t, ‖pairQ x 2 (1 / 2) (ρ i) t‖
        ≤ (m i : ℝ) * (K * x ^ (2 : ℝ) * ‖((2 : ℝ) : ℂ) - ρ i‖ ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hpair i).2 (Nat.cast_nonneg _)
      _ ≤ (m i : ℝ) * (K * x ^ (2 : ℝ) * (3 ^ (3 / 2 : ℝ) / ‖ρ i‖ ^ (3 / 2 : ℝ))) := by
          gcongr
      _ = _ := by ring
  have hFsum : Summable fun i => ∫ t, ‖F i t‖ :=
    Summable.of_nonneg_of_le (fun i => integral_nonneg fun _ => norm_nonneg _) hbound
      (hsum.mul_left _)
  have hfun : (fun t => bk x t * Z (vl t)) = fun t => ∑' i, F i t := by
    funext t
    rw [← (hZ t).tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun i => ?_
    simp only [hF, ← bk_mul_pair]
    ring
  refine ⟨hfun ▸ integrable_tsum_of_summable_integral_norm hFint hFsum, ?_⟩
  rw [J, hfun, ← integral_tsum_of_summable_integral_norm hFint hFsum, ← tsum_mul_left]
  refine tsum_congr fun i => ?_
  have hw : (ρ i).re < 2 := by linarith [(hρ i).2]
  have hwa : ρ i + ((1 / 2 : ℝ) : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith [(hρ i).1]
  simp only [hF]
  rw [integral_const_mul, mul_left_comm, integral_pairQ hx hw hwa]

end ArcsMiller
