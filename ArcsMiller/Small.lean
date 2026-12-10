/-
Copyright (c) 2026 Antonio Mennillo.
SPDX-License-Identifier: AGPL-3.0-or-later
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# `BachBound` for `3 ≤ m < 1000`, checked by the kernel

Bach, proof of Theorem 2 (p. 372), second case: "Now let m < 1000. If m < 3, there are no
nontrivial subgroups of ℤ/(m)\*, so there is nothing to prove. If m ≥ 3 is a prime, m has a
primitive root less than 1.7(log m)² [48]. Finally, if m is composite, it must have a divisor
that is at most √m, and √m < 2(log m)² for 6 ≤ m ≤ 1000, by a convexity argument."

Here the same two kinds of witnesses, found and checked by a Boolean certificate evaluated by the
kernel (`decide +kernel`, no `native_decide`):

* `m` composite: a divisor `d` of `m`, `2 ≤ d < m`, with `d < 2 (log m)²`; it is not prime to `m`.
  The paper's convexity argument (`√m < 2 (log m)²`) is replaced by the finite check.
* otherwise: a primitive root `g` modulo `m` with `g < 2 (log m)²` (`isPrimRoot`: `g^(m−1) ≡ 1` and
  `g^((m−1)/q) ≢ 1` for every `q ∈ [2, m − 1]` dividing `m − 1`); its class generates `(ZMod m)ˣ`,
  so it lies outside every proper subgroup.

The bound `a < 2 (log m)²` is certified through `2^k ≤ m` and `100 a < 96 k²`
(`goodBound`), using `log 2 > 0.6931471803` (Mathlib). The case `m = 3` uses `log 3 > 1`.
-/

namespace ArcsMiller

open Real

/-- `a < 2 (log n)²` certified by some `k ≤ 10` with `2^k ≤ n` and `100 a < 96 k²`. -/
def goodBound (n a : ℕ) : Bool :=
  (List.range 11).any fun k => decide (2 ^ k ≤ n) && decide (100 * a < 96 * k * k)

/-- `g` is a primitive root modulo `n`: `g^(n−1) ≡ 1` and `g^((n−1)/q) ≢ 1 (mod n)` for every
`q ∈ [2, n − 1]` dividing `n − 1`. -/
def isPrimRoot (n g : ℕ) : Bool :=
  g ^ (n - 1) % n == 1 &&
    (List.range' 2 (n - 2)).all fun q => (n - 1) % q != 0 || g ^ ((n - 1) / q) % n != 1

/-- The certificate for one modulus `n`: a small divisor, or a small primitive root. -/
def smallCert (n : ℕ) : Bool :=
  (List.range' 2 (n - 2)).any (fun d => n % d == 0 && goodBound n d) ||
    (List.range' 2 (n - 2)).any (fun g => goodBound n g && isPrimRoot n g)

/-- Kernel check of the certificate for every `n` with `4 ≤ n < 1000`. -/
theorem smallCert_all : (List.range' 4 996).all smallCert = true := by decide +kernel

theorem goodBound_sound {n a : ℕ} (h : goodBound n a = true) : (a : ℝ) < 2 * log n ^ 2 := by
  simp only [goodBound, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨k, -, hk, ha⟩ := h
  have hn : (0 : ℝ) < n := by
    have : 0 < n := lt_of_lt_of_le (Nat.two_pow_pos k) hk
    exact_mod_cast this
  have hlog : (k : ℝ) * log 2 ≤ log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hk)
  have hl2 := Real.log_two_gt_d9
  have ha' : (100 : ℝ) * a < 96 * k * k := by exact_mod_cast ha
  have hk0 : (0 : ℝ) ≤ k * log 2 := by positivity
  have h1 : (k * log 2) ^ 2 ≤ log n ^ 2 := pow_le_pow_left₀ hk0 hlog 2
  have hl2sq : (0.48 : ℝ) ≤ log 2 ^ 2 := by nlinarith
  have h2 : (0.48 : ℝ) * k ^ 2 ≤ (k * log 2) ^ 2 := by
    rw [mul_pow]; nlinarith [sq_nonneg (k : ℝ)]
  nlinarith

theorem isPrimRoot_sound {n g : ℕ} (hn : 2 ≤ n) (h : isPrimRoot n g = true) :
    ∃ hg : g.Coprime n, ∀ H : Subgroup (ZMod n)ˣ, H ≠ ⊤ → ZMod.unitOfCoprime g hg ∉ H := by
  simp only [isPrimRoot, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range'_1,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨hpow, hq⟩ := h
  have hcast : ∀ e : ℕ, (g : ZMod n) ^ e = 1 ↔ g ^ e % n = 1 := by
    intro e
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, ← Nat.cast_one,
      ZMod.natCast_eq_natCast_iff', Nat.mod_mod, Nat.mod_eq_of_lt (by omega : 1 < n)]
  have hpowZ : (g : ZMod n) ^ (n - 1) = 1 := (hcast _).mpr hpow
  have hunit : IsUnit (g : ZMod n) := IsUnit.of_pow_eq_one hpowZ (by omega)
  have hg : g.Coprime n := (ZMod.isUnit_iff_coprime g n).mp hunit
  refine ⟨hg, fun H hH hmem => hH ?_⟩
  set u := ZMod.unitOfCoprime g hg with hu
  have hu_coe : (u : ZMod n) = g := ZMod.coe_unitOfCoprime g hg
  have hupow : ∀ e : ℕ, u ^ e = 1 ↔ g ^ e % n = 1 := by
    intro e
    rw [← hcast, ← hu_coe, ← Units.val_pow_eq_pow_val, Units.val_eq_one]
  have : NeZero n := ⟨by omega⟩
  -- the order of `u` is `n − 1`
  have hord : orderOf u = n - 1 := by
    have hdvd : orderOf u ∣ n - 1 := orderOf_dvd_of_pow_eq_one ((hupow _).mpr hpow)
    obtain ⟨q, hq'⟩ := hdvd
    have hd0 : 0 < orderOf u := orderOf_pos u
    have hq0 : 0 < q := by
      rcases Nat.eq_zero_or_pos q with h0 | h0
      · rw [h0, mul_zero] at hq'; omega
      · exact h0
    by_contra hne
    have hq2 : 2 ≤ q := by
      by_contra hlt
      have : q = 1 := by omega
      rw [this, mul_one] at hq'
      exact hne hq'.symm
    have hqle : q < 2 + (n - 2) := by
      have : q ≤ n - 1 := by rw [hq']; exact Nat.le_mul_of_pos_left q hd0
      omega
    rcases hq q ⟨hq2, hqle⟩ with h1 | h1
    · exact h1 (by rw [hq']; exact Nat.mul_mod_left _ _)
    · apply h1
      rw [hq', Nat.mul_div_cancel _ hq0]
      exact (hupow _).mp (pow_orderOf_eq_one u)
  -- so `u` generates
  have hcard : Nat.card (ZMod n)ˣ ≤ Nat.card (Subgroup.zpowers u) := by
    rw [Nat.card_zpowers, hord, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    have := Nat.totient_lt n (by omega)
    omega
  have htop := Subgroup.eq_top_of_le_card _ hcard
  rw [eq_top_iff, ← htop]
  exact (Subgroup.zpowers_le).mpr hmem

/-- **Bach's Theorem 2 for `3 ≤ m < 1000`**, unconditionally. -/
theorem bachBound_of_lt_1000 {m : ℕ} (hm3 : 3 ≤ m) (hm : m < 1000) {H : Subgroup (ZMod m)ˣ}
    (hH : H ≠ ⊤) :
    ∃ a : ℕ, 1 ≤ a ∧ (a : ℝ) < 2 * log m ^ 2 ∧
      (¬ a.Coprime m ∨ ∃ h : a.Coprime m, ZMod.unitOfCoprime a h ∉ H) := by
  rcases Nat.eq_or_lt_of_le hm3 with rfl | hm4
  · -- `m = 3`: `a = 2`, a primitive root, and `2 < 2 (log 3)²` since `log 3 > 1`
    obtain ⟨hg, hgH⟩ := isPrimRoot_sound (n := 3) (g := 2) (by norm_num) (by decide)
    refine ⟨2, by norm_num, ?_, Or.inr ⟨hg, hgH H hH⟩⟩
    have : 1 < log (3 : ℝ) := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have := Real.exp_one_lt_d9
      linarith
    push_cast
    nlinarith
  · have hall := smallCert_all
    rw [List.all_eq_true] at hall
    have hc := hall m (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    simp only [smallCert, Bool.or_eq_true, List.any_eq_true, List.mem_range'_1,
      Bool.and_eq_true, beq_iff_eq] at hc
    rcases hc with ⟨d, ⟨hd2, hdm⟩, hdvd, hdb⟩ | ⟨g, ⟨hg2, hgm⟩, hgb, hgp⟩
    · refine ⟨d, by omega, goodBound_sound hdb, Or.inl fun hcop => ?_⟩
      have hd : d ∣ m := Nat.dvd_of_mod_eq_zero hdvd
      have : Nat.gcd d m = d := Nat.gcd_eq_left hd
      rw [hcop.gcd_eq_one] at this
      omega
    · obtain ⟨hg, hgH⟩ := isPrimRoot_sound (by omega) hgp
      exact ⟨g, by omega, goodBound_sound hgb, Or.inr ⟨hg, hgH H hH⟩⟩

end ArcsMiller
