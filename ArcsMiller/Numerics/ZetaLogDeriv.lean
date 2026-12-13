/-
Copyright (c) 2026 Antonio Mennillo.
SPDX-License-Identifier: AGPL-3.0-or-later
-/
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# An upper bound for `ζ′/ζ(3/2)`

`−ζ′/ζ(s) = Σ Λ(n) n^(−s)` for `Re s > 1` (Mathlib, `LSeries_vonMangoldt_eq_deriv_riemannZeta_div`).
All terms are nonnegative at real `s`, so the sum is at least its terms `n = 2, 3`:

`ζ′/ζ(3/2) ≤ −(log 2 / 2^(3/2) + log 3 / 3^(3/2))`.
-/

namespace ArcsMiller

open ArithmeticFunction hiding log
open LSeries

theorem re_zeta_logDeriv_three_halves_le :
    (deriv riemannZeta ((1 + 1 / 2 : ℝ) : ℂ) / riemannZeta ((1 + 1 / 2 : ℝ) : ℂ)).re ≤
      -(Real.log 2 / (2 : ℝ) ^ ((1 : ℝ) + 1 / 2) + Real.log 3 / (3 : ℝ) ^ ((1 : ℝ) + 1 / 2)) := by
  set r : ℝ := 1 + 1 / 2 with hr
  have hs : 1 < ((r : ℝ) : ℂ).re := by simp [hr]
  have hL := LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  have hsum := LSeriesSummable_vonMangoldt hs
  have hval : (deriv riemannZeta (r : ℂ) / riemannZeta (r : ℂ)) = -LSeries (fun n => (Λ n : ℂ)) r := by
    rw [hL]; ring
  -- real part of each term
  have hterm : ∀ n : ℕ, (term (fun n => (Λ n : ℂ)) r n).re =
      if n = 0 then 0 else Λ n / (n : ℝ) ^ r := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [hn, ↓reduceIte]
      rw [term_of_ne_zero hn, ← Complex.ofReal_natCast,
        ← Complex.ofReal_cpow (Nat.cast_nonneg n), ← Complex.ofReal_div, Complex.ofReal_re]
  have hnonneg : ∀ n : ℕ, 0 ≤ (term (fun n => (Λ n : ℂ)) r n).re := by
    intro n
    rw [hterm]
    split_ifs
    · exact le_rfl
    · exact div_nonneg vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) r)
  have hre : (LSeries (fun n => (Λ n : ℂ)) r).re = ∑' n, (term (fun n => (Λ n : ℂ)) r n).re :=
    Complex.re_tsum hsum
  have hsumre : Summable fun n => (term (fun n => (Λ n : ℂ)) r n).re :=
    Complex.reCLM.summable hsum
  have hle : ∑ n ∈ ({2, 3} : Finset ℕ), (term (fun n => (Λ n : ℂ)) r n).re ≤
      ∑' n, (term (fun n => (Λ n : ℂ)) r n).re :=
    hsumre.sum_le_tsum _ (fun n _ => hnonneg n)
  rw [Finset.sum_pair (by norm_num), hterm, hterm] at hle
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte] at hle
  rw [vonMangoldt_apply_prime Nat.prime_two, vonMangoldt_apply_prime Nat.prime_three] at hle
  rw [hval, Complex.neg_re, hre]
  push_cast at hle ⊢
  linarith

end ArcsMiller
