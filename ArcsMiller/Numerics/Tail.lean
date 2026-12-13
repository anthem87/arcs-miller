/-
Copyright (c) 2026 Antonio Mennillo.
SPDX-License-Identifier: AGPL-3.0-or-later
-/
import ArcsMiller.BachHypotheses

/-!
# The tail `Σ_{n ≥ x} Λ(n)/n^(3/2)`

The upper half of Bach's Lemma 6.3 (p. 371) at `a = 1/2`, in discrete form: if `μ(t) ≤ A t` for
all positive `t` (`BachConstants`, `A = 1.03883`), then for `x ≥ 2`

`Σ_{n ≥ x} Λ(n)/n^(3/2) ≤ 3A / √(x − 1)`.

Bach integrates by parts against `dμ` and keeps the term `− μ(x)/x^(1+a)`, bounded with the
constant `B`; here that term is dropped (it is `≤ 0`), so `B` is not needed, at the price of
`√(x − 1)` instead of `√x`. Summation by parts (`K = ⌈x⌉ − 1`, `w(n) = n^(−3/2)`):

`Σ_{K < n ≤ M} Λ(n) w(n) ≤ A (K w(K) + Σ_{K < n ≤ M} w(n))`,

and `w(n) ≤ 2/√(n − 1) − 2/√n` telescopes to `Σ_{n > K} w(n) ≤ 2/√K`.
-/

namespace ArcsMiller

open Real Finset
open ArithmeticFunction hiding log

private theorem rpow_three_halves {y : ℝ} (hy : 0 ≤ y) : y ^ ((1 : ℝ) + 1 / 2) = y * √y := by
  rw [Real.rpow_add' hy (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]

/-- `w(n) = 1 / (n √n)`. -/
private noncomputable def w (n : ℕ) : ℝ := 1 / ((n : ℝ) * √(n : ℝ))

private theorem w_nonneg (n : ℕ) : 0 ≤ w n := by unfold w; positivity

private theorem w_succ_le (n : ℕ) (hn : 1 ≤ n) : w (n + 1) ≤ w n := by
  unfold w
  have h1 : (0 : ℝ) < n := by exact_mod_cast hn
  apply one_div_le_one_div_of_le (by positivity)
  push_cast
  have : √(n : ℝ) ≤ √((n : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  nlinarith [Real.sqrt_nonneg (n : ℝ)]

/-- `w(n + 1) ≤ 2/√n − 2/√(n + 1)`. -/
private theorem w_succ_le_telescope (n : ℕ) (hn : 1 ≤ n) :
    w (n + 1) ≤ 2 / √(n : ℝ) - 2 / √((n + 1 : ℕ) : ℝ) := by
  have h1 : (0 : ℝ) < n := by exact_mod_cast hn
  set a := √(n : ℝ) with ha_def
  set b := √((n + 1 : ℕ) : ℝ) with hb_def
  have ha : 0 < a := Real.sqrt_pos.mpr h1
  have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have ha2 : a ^ 2 = n := Real.sq_sqrt h1.le
  have hb2 : b ^ 2 = (n : ℝ) + 1 := by rw [hb_def, Real.sq_sqrt (by positivity)]; push_cast; ring
  have hab : a ≤ b := Real.sqrt_le_sqrt (by push_cast; linarith)
  have hba : (b - a) * (b + a) = 1 := by nlinarith
  have hdiff : 2 / a - 2 / b = 2 / (a * b * (a + b)) := by
    rw [div_sub_div _ _ ha.ne' hb.ne', div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (2 * a * b) * hba
  rw [hdiff]
  unfold w
  rw [show (((n + 1 : ℕ) : ℝ)) = b ^ 2 by rw [hb2]; push_cast; ring, Real.sqrt_sq hb.le]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos ha hb]

private theorem sum_w_le (K : ℕ) (hK : 1 ≤ K) (M : ℕ) (hM : K ≤ M) :
    ∑ n ∈ Ioc K M, w n ≤ 2 / √(K : ℝ) - 2 / √(M : ℝ) := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hKM ih =>
    rw [Finset.sum_Ioc_succ_top hKM]
    have := w_succ_le_telescope M (hK.trans hKM)
    linarith

private theorem psi_natCast_succ (M : ℕ) :
    Chebyshev.psi ((M + 1 : ℕ) : ℝ) = Chebyshev.psi (M : ℝ) + Λ (M + 1) := by
  simp only [Chebyshev.psi, Nat.floor_natCast]
  exact Finset.sum_Ioc_succ_top (Nat.zero_le M) _

/-- Bach's Lemma 6.3 (upper part, `a = 1/2`), with only the constant `A`. -/
theorem vonMangoldtTail_half_le (hRS : BachConstants) {x : ℝ} (hx : 2 ≤ x) :
    vonMangoldtTail (1 / 2) x ≤ 3 * 1.03883 / √(x - 1) := by
  set A : ℝ := 1.03883 with hA
  set N : ℕ := ⌈x⌉₊ with hN
  have hxN : x ≤ N := Nat.le_ceil x
  have hNx : (N : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  have hN2 : 2 ≤ N := by exact_mod_cast hx.trans hxN
  set K : ℕ := N - 1 with hK
  have hK1 : 1 ≤ K := by omega
  have hKN : K + 1 = N := by omega
  have hKx : (K : ℝ) < x := by
    have : ((K + 1 : ℕ) : ℝ) = N := by rw [hKN]
    push_cast at this; linarith
  have hKx' : x - 1 ≤ K := by
    have : ((K + 1 : ℕ) : ℝ) = N := by rw [hKN]
    push_cast at this; linarith
  -- the summand
  set f : ℕ → ℝ := fun n => if x ≤ n then Λ n / (n : ℝ) ^ (1 + 1 / 2 : ℝ) else 0 with hf
  have hf_nonneg : ∀ n, 0 ≤ f n := by
    intro n; simp only [hf]; split_ifs
    · exact div_nonneg vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    · exact le_rfl
  have hf_small : ∀ n, n ≤ K → f n = 0 := by
    intro n hn
    have : (n : ℝ) < x := lt_of_le_of_lt (by exact_mod_cast hn) hKx
    simp [hf, not_le.mpr this]
  have hf_big : ∀ n, K + 1 ≤ n → f n = Λ n * w n := by
    intro n hn
    have : x ≤ n := hxN.trans (by rw [← hKN]; exact_mod_cast hn)
    simp only [hf, this, ↓reduceIte, w, rpow_three_halves (Nat.cast_nonneg n)]
    ring
  -- summation by parts
  have hclaim : ∀ M, K ≤ M → (∑ n ∈ range (M + 1), f n) +
      (A * M - Chebyshev.psi M) * w M ≤ A * (K * w K + ∑ n ∈ Ioc K M, w n) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base =>
      have h0 : ∑ n ∈ range (K + 1), f n = 0 :=
        Finset.sum_eq_zero fun n hn => hf_small n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
      rw [h0, Finset.Ioc_self, Finset.sum_empty]
      have := Chebyshev.psi_nonneg (K : ℝ)
      have := w_nonneg K
      nlinarith
    | succ M hKM ih =>
      rw [Finset.sum_range_succ, Finset.sum_Ioc_succ_top hKM, hf_big (M + 1) (by omega),
        psi_natCast_succ]
      have hpsi : Chebyshev.psi (M : ℝ) ≤ A * M := by
        have := hRS M (by exact_mod_cast (show 0 < M by omega))
        rwa [← hA] at this
      have hw := w_succ_le M (by omega)
      push_cast
      nlinarith [w_nonneg (M + 1), w_nonneg M]
  -- partial sums are bounded
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK1
  have hsqK : 0 < √(K : ℝ) := Real.sqrt_pos.mpr hKpos
  have hKw : (K : ℝ) * w K = 1 / √(K : ℝ) := by
    unfold w
    field_simp
  have hbound : ∀ L, ∑ n ∈ range L, f n ≤ 3 * A / √(K : ℝ) := by
    intro L
    have hc : 0 ≤ 3 * A / √(K : ℝ) := by positivity
    rcases Nat.lt_or_ge K L with hL | hL
    · obtain ⟨M, rfl⟩ : ∃ M, L = M + 1 := ⟨L - 1, by omega⟩
      have h := hclaim M (by omega)
      have hpsi : Chebyshev.psi (M : ℝ) ≤ A * M := by
        rcases Nat.eq_zero_or_pos M with h0 | h0
        · subst h0; simp [Chebyshev.psi_eq_zero_of_le_one]
        · have := hRS M (by exact_mod_cast h0); rwa [← hA] at this
      have hrest : 0 ≤ (A * M - Chebyshev.psi M) * w M :=
        mul_nonneg (by linarith) (w_nonneg M)
      have hsum := sum_w_le K hK1 M (by omega)
      have : 0 ≤ 2 / √(M : ℝ) := by positivity
      calc ∑ n ∈ range (M + 1), f n ≤ A * (K * w K + ∑ n ∈ Ioc K M, w n) := by linarith
        _ ≤ A * (1 / √(K : ℝ) + 2 / √(K : ℝ)) := by
          rw [hKw]; gcongr; linarith
        _ = 3 * A / √(K : ℝ) := by ring
    · have : ∑ n ∈ range L, f n = 0 :=
        Finset.sum_eq_zero fun n hn => hf_small n (by have := Finset.mem_range.mp hn; omega)
      rw [this]; exact hc
  have htsum : vonMangoldtTail (1 / 2) x ≤ 3 * A / √(K : ℝ) := by
    unfold vonMangoldtTail
    exact Real.tsum_le_of_sum_range_le hf_nonneg hbound
  refine htsum.trans ?_
  apply div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by linarith))
  exact Real.sqrt_le_sqrt hKx'

end ArcsMiller
