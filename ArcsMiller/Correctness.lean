/-
Copyright (c) 2026 Antonio Mennillo.
SPDX-License-Identifier: AGPL-3.0-or-later
-/
import ArcsMiller.Prime
import ArcsMiller.Subgroup
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log

/-!
# Correctness of the Miller test under a named hypothesis

* `BachBound`: a named hypothesis in this file, in the form of Theorem 2 of Bach (1990,
  Math. Comp. 55, §6, p. 372): for every `n ≥ 3` and every proper subgroup `H < (ZMod n)ˣ` some
  positive integer `a < 2 (log n)²` is not in `H`, that is, either `gcd(a, n) > 1` or its class
  is a unit outside `H`. Under ERH it is Bach's theorem. It is proved in `ArcsMiller.Final`
  (`bachBound_of_tetti`) from `ArcsBound.TettiPrimitivi` and `BachConstants`.
* `millerTest_correct`: under `BachBound`, for odd `n ≥ 3`,
  `millerTest ⌊2 (log n)²⌋₊ n = true ↔ n.Prime`.
* `millerTest_of_prime`: the direction "prime ⇒ test passes" holds for every bound `B`, with no
  hypothesis.
* `millerBound n = (Nat.log 2 n + 1) ^ 2`: a computable bound with
  `⌊2 (log n)²⌋₊ ≤ millerBound n` (proved, from `log 2 < 0.6931471808`), so the test with this
  bound is correct under the same hypothesis and can be run with `#eval`.
-/

namespace ArcsMiller

open Real

/-- Named hypothesis, in the form of Theorem 2 of E. Bach, *Explicit bounds for primality testing
and related problems*, Math. Comp. 55 (1990), §6, p. 372 (under ERH): for every `n ≥ 3` and every
proper subgroup `H` of `(ZMod n)ˣ`, some positive integer `a < 2 (log n)²` is not in `H`: either
`a` is not prime to `n`, or its class is a unit outside `H`. Proved in `ArcsMiller.Final` as
`bachBound_of_tetti`, from `ArcsBound.TettiPrimitivi` and `BachConstants`. -/
def BachBound : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ H : Subgroup (ZMod n)ˣ, H ≠ ⊤ →
    ∃ a : ℕ, 1 ≤ a ∧ (a : ℝ) < 2 * Real.log n ^ 2 ∧
      (¬ a.Coprime n ∨ ∃ h : a.Coprime n, ZMod.unitOfCoprime a h ∉ H)

/-- No hypothesis: a prime `n` passes the test for every bound `B`. -/
theorem millerTest_of_prime {n : ℕ} (hp : n.Prime) (B : ℕ) : millerTest B n = true := by
  rw [millerTest_eq_true_iff]
  intro a h2 hle
  exact not_strongWitness_of_prime hp (by omega) (by have := hp.two_le; omega)

/-- Under `BachBound`, an odd composite `n ≥ 3` has a strong witness `a` with
`2 ≤ a ≤ min ⌊2 (log n)²⌋₊ (n - 1)`. The integer `a` given by `BachBound` is either prime to `n`
with class outside the subgroup of strong liars (reduced modulo `n`), or has `gcd(a, n) > 1`; in
the last case, if `a ≥ n` (possible only for small `n`), the whole range `[2, n - 1]` is tested
and the least prime factor of `n` is a witness. -/
theorem exists_strongWitness_le (h : BachBound) {n : ℕ} (hodd : Odd n) (hn3 : 3 ≤ n)
    (hnp : ¬ n.Prime) :
    ∃ a, 2 ≤ a ∧ a ≤ min ⌊2 * Real.log n ^ 2⌋₊ (n - 1) ∧ strongWitness n a := by
  obtain ⟨H, hH, hliar⟩ := exists_proper_subgroup_strongLiars hodd hn3 hnp
  obtain ⟨a, ha1, haB, hout⟩ := h n hn3 H hH
  have hn2 : 2 ≤ n := by omega
  have hafl : a ≤ ⌊2 * Real.log n ^ 2⌋₊ := Nat.le_floor haB.le
  rcases hout with hnc | ⟨ha, haH⟩
  · -- `gcd(a, n) > 1`
    have hg : 1 < Nat.gcd a n := by
      have : Nat.gcd a n ≠ 0 := (Nat.gcd_pos_of_pos_left n (by omega)).ne'
      rw [Nat.Coprime] at hnc
      omega
    by_cases han : a < n
    · have h2 : 2 ≤ a := by
        rcases Nat.lt_or_ge a 2 with h' | h'
        · exact absurd (by interval_cases a; simp) hnc
        · exact h'
      exact ⟨a, h2, le_min hafl (by omega), strongWitness_of_gcd hg h2 han⟩
    · -- `n ≤ a < 2 (log n)²`: the least prime factor of `n` is in range
      have hp := Nat.minFac_prime (by omega : n ≠ 1)
      have hple : n.minFac < n := (Nat.not_prime_iff_minFac_lt hn2).mp hnp
      have hg' : 1 < Nat.gcd n.minFac n := by
        rw [Nat.gcd_eq_left (Nat.minFac_dvd n)]
        exact hp.one_lt
      exact ⟨n.minFac, hp.two_le, le_min (by omega) (by omega),
        strongWitness_of_gcd hg' hp.two_le hple⟩
  · -- `a` prime to `n`, class outside `H`
    have hcoe : ((ZMod.unitOfCoprime a ha : (ZMod n)ˣ) : ZMod n) = (a : ZMod n) :=
      ZMod.coe_unitOfCoprime a ha
    have hwit : strongWitness n a := by
      rw [strongWitness_iff hn2]
      intro hl
      exact haH (hliar _ (hcoe ▸ hl))
    refine ⟨a % n, ?_, le_min ?_ ?_, (strongWitness_mod hn2 a).mpr hwit⟩
    · have h0 : a % n ≠ 0 := by
        intro h0
        have hdvd : n ∣ a := Nat.dvd_of_mod_eq_zero h0
        have : Nat.gcd a n = n := Nat.gcd_eq_right hdvd
        rw [ha.gcd_eq_one] at this
        omega
      have h1 : a % n ≠ 1 := by
        intro h1
        apply haH
        have : ZMod.unitOfCoprime a ha = 1 := by
          apply Units.ext
          rw [hcoe, Units.val_one, ← ZMod.natCast_mod, h1, Nat.cast_one]
        rw [this]
        exact H.one_mem
      omega
    · exact (Nat.mod_le a n).trans hafl
    · have := Nat.mod_lt a (by omega : 0 < n)
      omega

/-- Under `BachBound`, for odd `n ≥ 3` and every bound `B ≥ ⌊2 (log n)²⌋₊`, the Miller test
with bound `B` is correct. -/
theorem millerTest_correct_of_le (h : BachBound) {n B : ℕ} (hodd : Odd n) (hn3 : 3 ≤ n)
    (hB : ⌊2 * Real.log n ^ 2⌋₊ ≤ B) : millerTest B n = true ↔ n.Prime := by
  refine ⟨fun ht => ?_, fun hp => millerTest_of_prime hp B⟩
  by_contra hnp
  obtain ⟨a, h2, hle, hw⟩ := exists_strongWitness_le h hodd hn3 hnp
  rw [millerTest_eq_true_iff] at ht
  exact ht a h2 (le_min ((le_min_iff.mp hle).1.trans hB) (le_min_iff.mp hle).2) hw

/-- Under `BachBound`: for odd `n ≥ 3`, `millerTest ⌊2 (log n)²⌋₊ n = true ↔ n.Prime`. -/
theorem millerTest_correct (h : BachBound) {n : ℕ} (hodd : Odd n) (hn3 : 3 ≤ n) :
    millerTest ⌊2 * Real.log n ^ 2⌋₊ n = true ↔ n.Prime :=
  millerTest_correct_of_le h hodd hn3 le_rfl

/-! ## A computable bound -/

/-- A computable upper bound for `⌊2 (log n)²⌋₊`: `(Nat.log 2 n + 1) ^ 2`. -/
def millerBound (n : ℕ) : ℕ := (Nat.log 2 n + 1) ^ 2

theorem two_mul_log_sq_le_millerBound (n : ℕ) : 2 * Real.log n ^ 2 ≤ millerBound n := by
  obtain ⟨k, hk_def⟩ : ∃ k, k = Nat.log 2 n + 1 := ⟨_, rfl⟩
  have hk : n < 2 ^ k := hk_def ▸ Nat.lt_pow_succ_log_self (by norm_num) n
  rw [millerBound, ← hk_def]
  push_cast
  have h0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hL := Real.log_two_lt_d9
  have hLpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log n ≤ k * Real.log 2 := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp only [Nat.cast_zero, Real.log_zero]
      positivity
    · rw [← Real.log_pow]
      exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hk.le)
  have hsq : Real.log n * Real.log n ≤ (k * Real.log 2) * (k * Real.log 2) :=
    mul_le_mul hlog hlog h0 (by positivity)
  have hL2 : Real.log 2 * Real.log 2 ≤ 1 / 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hL2 (sq_nonneg (k : ℝ))]

theorem floor_le_millerBound (n : ℕ) : ⌊2 * Real.log n ^ 2⌋₊ ≤ millerBound n :=
  Nat.floor_le_of_le (two_mul_log_sq_le_millerBound n)

/-- Under `BachBound`: for odd `n ≥ 3`, `millerTest (millerBound n) n = true ↔ n.Prime`. -/
theorem millerTest_millerBound_correct (h : BachBound) {n : ℕ} (hodd : Odd n) (hn3 : 3 ≤ n) :
    millerTest (millerBound n) n = true ↔ n.Prime :=
  millerTest_correct_of_le h hodd hn3 (floor_le_millerBound n)

end ArcsMiller
