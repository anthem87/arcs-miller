/-
Copyright (c) 2026 Antonio Mennillo.
SPDX-License-Identifier: AGPL-3.0-or-later
-/
import ArcsMiller.Explicit

/-!
# The archimedean term of an odd character

For an odd character the difference between the archimedean parts of `−ζ'/ζ` and `−L'/L` is
`E(s) = 1/s + Γℝ'/Γℝ(s) − Γℝ'/Γℝ(s + 1) = ∫₀¹ u^s/(1 + u) du`
(`LeanBase.Classical.one_div_add_logDeriv_Gammaℝ_sub`). Exchanging the two integrals,
`J_x[E] = ∫₀¹ K(x u)/(1 + u) du ≥ 0` (`J_gammaRatio`). In Bach's proof (Lemma 5.4, case `β = 1`)
this is the contribution of the trivial zeros, bounded there through the digamma function.
-/

namespace ArcsMiller

open Complex MeasureTheory Set LeanBase.Classical

theorem bk_mul_cpow_smul {x u : ℝ} (hx : 0 < x) (hu : 0 < u) (t : ℝ) :
    bk x t * ((u : ℂ) ^ (vl t - 1) • gammaRatioKernel u) =
      (gammaRatioKernel u / u) * (((x * u : ℝ) : ℂ) ^ vl t *
        (1 / (vl t + ((1 / 2 : ℝ) : ℂ)) ^ 2)) := by
  have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  rw [bk, smul_eq_mul, cpow_sub _ _ hu0, cpow_one, Complex.ofReal_mul,
    mul_cpow_ofReal_nonneg hx.le hu.le]
  field_simp

/-- **`J_x[E]` is a non-negative real number**, and the integrand is integrable. -/
theorem J_gammaRatio {x : ℝ} (hx : 0 < x) :
    Integrable (fun t => bk x t * mellin gammaRatioKernel (vl t)) ∧
      ∃ r : ℝ, 0 ≤ r ∧ J x (mellin gammaRatioKernel) = r := by
  set μu : Measure ℝ := volume.restrict (Ioi (0 : ℝ)) with hμu
  set f : ℝ → ℝ → ℂ := fun t u => bk x t * ((u : ℂ) ^ (vl t - 1) • gammaRatioKernel u) with hf
  -- the dominating function
  have hind : Integrable ((Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ))) μu := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact integrableOn_const (by simp [hμu, Measure.restrict_apply measurableSet_Ioc])
  have hG := (integrable_bk hx).norm.mul_prod hind
  have hbound : ∀ t u,
      ‖f t u‖ ≤ ‖bk x t‖ * (Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) u := by
    intro t u
    simp only [hf, norm_mul, norm_smul]
    gcongr
    have hk := norm_gammaRatioKernel_le u
    by_cases h1 : u ∈ Ioc (0 : ℝ) 1
    · simp only [indicator_of_mem h1, id_eq] at hk ⊢
      rw [Complex.norm_cpow_eq_rpow_re_of_pos h1.1]
      have : (vl t - 1).re = 1 := by simp [vl]; norm_num
      rw [this, Real.rpow_one]
      nlinarith [h1.1, h1.2, norm_nonneg (gammaRatioKernel u)]
    · simp only [indicator_of_notMem h1] at hk ⊢
      have : ‖gammaRatioKernel u‖ = 0 := le_antisymm hk (norm_nonneg _)
      rw [this, mul_zero]
  have hmeas : AEStronglyMeasurable (Function.uncurry f) (volume.prod μu) := by
    have h1 : Measurable fun p : ℝ × ℝ => bk x p.1 := by
      unfold bk; fun_prop
    have h2 : Measurable fun p : ℝ × ℝ => ((p.2 : ℂ) ^ (vl p.1 - 1)) := by fun_prop
    have h3 : Measurable fun p : ℝ × ℝ => gammaRatioKernel p.2 := by
      unfold gammaRatioKernel
      exact (Measurable.indicator (by fun_prop) measurableSet_Ioc).comp measurable_snd
    exact (h1.mul (h2.smul h3)).aestronglyMeasurable
  have hInt : Integrable (Function.uncurry f) (volume.prod μu) := by
    exact hG.mono' hmeas (Filter.Eventually.of_forall fun p => hbound p.1 p.2)
  have hinner : ∀ t, bk x t * mellin gammaRatioKernel (vl t) = ∫ u, f t u ∂μu := by
    intro t
    simp only [hf, mellin, hμu]
    exact (integral_const_mul _ _).symm
  have hfun : (fun t => bk x t * mellin gammaRatioKernel (vl t)) = fun t => ∫ u, f t u ∂μu :=
    funext hinner
  refine ⟨hfun ▸ hInt.integral_prod_left, ?_⟩
  -- the inner integral in `t`
  set φ : ℝ → ℝ := fun u => (Ioc (0 : ℝ) 1).indicator (fun u => 1 / (1 + u)) u * perronK (x * u)
    with hφ
  have hφ0 : ∀ u, 0 ≤ φ u := fun u => mul_nonneg
    (indicator_nonneg (s := Ioc (0 : ℝ) 1) (f := fun u => 1 / (1 + u))
      (fun u (hu : u ∈ Ioc (0 : ℝ) 1) => by have := hu.1; positivity) u) (perronK_nonneg _)
  have hval : ∀ u ∈ Ioi (0 : ℝ), ∫ t, f t u = (2 * Real.pi : ℂ) * ((φ u : ℝ) : ℂ) := by
    intro u hu
    have hu0 : (0 : ℝ) < u := hu
    have hxu : 0 < x * u := mul_pos hx hu0
    have e1 : (fun t => f t u) = fun t => (gammaRatioKernel u / u) *
        (((x * u : ℝ) : ℂ) ^ vl t * (1 / (vl t + ((1 / 2 : ℝ) : ℂ)) ^ 2)) := by
      funext t; exact bk_mul_cpow_smul hx hu0 t
    have hp : (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, ((x * u : ℝ) : ℂ) ^ vl t *
        (1 / (vl t + ((1 / 2 : ℝ) : ℂ)) ^ 2) = _ :=
      perron_sq (a := 1 / 2) (c := 2) (by norm_num) (by norm_num) hxu
    have hI : ∫ t : ℝ, ((x * u : ℝ) : ℂ) ^ vl t * (1 / (vl t + ((1 / 2 : ℝ) : ℂ)) ^ 2) =
        (2 * Real.pi : ℂ) * ((perronK (x * u) : ℝ) : ℂ) := by
      have hπ : (2 * Real.pi : ℂ) ≠ 0 := by
        have := Real.pi_pos; exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
      rw [← mul_right_inj' (show (1 / (2 * Real.pi) : ℂ) ≠ 0 by simp), hp, perronK]
      split_ifs
      · field_simp
      · simp
    rw [e1, integral_const_mul, hI]
    have hk : gammaRatioKernel u / u = (((Ioc (0 : ℝ) 1).indicator (fun u => 1 / (1 + u)) u : ℝ) :
        ℂ) := by
      unfold gammaRatioKernel
      by_cases h1 : u ∈ Ioc (0 : ℝ) 1
      · rw [indicator_of_mem h1, indicator_of_mem h1]
        have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
        have h1u : (1 : ℂ) + u ≠ 0 := by
          rw [show (1 : ℂ) + u = ((1 + u : ℝ) : ℂ) by push_cast; rfl]
          exact_mod_cast (by linarith : (1 + u : ℝ) ≠ 0)
        push_cast
        field_simp
      · rw [indicator_of_notMem h1, indicator_of_notMem h1]; simp
    rw [hk, hφ]
    push_cast
    ring
  have hJ : J x (mellin gammaRatioKernel) = ∫ u, ((φ u : ℝ) : ℂ) ∂μu := by
    rw [J, hfun, integral_integral_swap hInt]
    rw [integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => hval u hu),
      integral_const_mul, ← mul_assoc]
    have hπ : (2 * Real.pi : ℂ) ≠ 0 := by
      have := Real.pi_pos; exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    rw [one_div, inv_mul_cancel₀ hπ, one_mul]
  refine ⟨∫ u, φ u ∂μu, integral_nonneg hφ0, ?_⟩
  rw [hJ, integral_complex_ofReal]

end ArcsMiller
