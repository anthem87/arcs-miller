/-
Copyright (c) 2026 Antonio Mennillo.
SPDX-License-Identifier: AGPL-3.0-or-later
-/
import Mathlib.Data.Nat.PadicValNat
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Strong witnesses and the deterministic Miller test

For `n ≥ 2` write `n - 1 = 2 ^ s * d` with `d` odd. Both numbers come from Mathlib:
`s = padicValNat 2 (n - 1)` and `d = Nat.divMaxPow (n - 1) 2`, which are computed by
`Nat.maxPowDvdDiv`.

* `strongWitness n a`: `a ^ d ≢ 1` and `a ^ (2 ^ r * d) ≢ -1 (mod n)` for every `r < s`,
  computed with `Nat.powMod`.
* `millerTest B n`: no `a` with `2 ≤ a ≤ min B (n - 1)` is a strong witness for `n`.
* `IsStrongLiar n x`: the same condition, negated, read in `ZMod n`.
* `strongWitness_iff`: for `n ≥ 2`, `a` is a strong witness iff its class is not a strong liar.
-/

namespace ArcsMiller

/-- The exponent `s` in `n - 1 = 2 ^ s * d`, `d` odd. -/
def twoVal (n : ℕ) : ℕ := padicValNat 2 (n - 1)

/-- The odd part `d` in `n - 1 = 2 ^ s * d`. -/
def oddPart (n : ℕ) : ℕ := Nat.divMaxPow (n - 1) 2

theorem two_pow_twoVal_mul_oddPart (n : ℕ) : 2 ^ twoVal n * oddPart n = n - 1 :=
  Nat.pow_padicValNat_mul_divMaxPow 2 (n - 1)

theorem oddPart_odd {n : ℕ} (hn : 2 ≤ n) : Odd (oddPart n) :=
  Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp (Nat.not_dvd_divMaxPow (by norm_num) (by omega)))

theorem one_le_twoVal {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) : 1 ≤ twoVal n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine one_le_padicValNat_of_dvd (by omega) ?_
  obtain ⟨k, rfl⟩ := hodd
  exact ⟨k, by omega⟩

/-- `a` is a strong witness for the compositeness of `n` (Miller–Rabin): with
`n - 1 = 2 ^ s * d`, `d` odd, `a ^ d ≢ 1 (mod n)` and `a ^ (2 ^ r * d) ≢ -1 (mod n)` for all
`r < s`. -/
def strongWitness (n a : ℕ) : Prop :=
  Nat.powMod a (oddPart n) n ≠ 1 ∧
    ∀ r < twoVal n, Nat.powMod a (2 ^ r * oddPart n) n ≠ n - 1

instance (n a : ℕ) : Decidable (strongWitness n a) := by
  unfold strongWitness; infer_instance

/-- Deterministic Miller test with search bound `B`: `true` iff no `a` with
`2 ≤ a ≤ min B (n - 1)` is a strong witness for `n`. -/
def millerTest (B n : ℕ) : Bool :=
  (List.range' 2 (min B (n - 1) - 1)).all fun a => !decide (strongWitness n a)

theorem millerTest_eq_true_iff (B n : ℕ) :
    millerTest B n = true ↔ ∀ a, 2 ≤ a → a ≤ min B (n - 1) → ¬ strongWitness n a := by
  simp only [millerTest, List.all_eq_true, List.mem_range'_1, Bool.not_eq_true',
    decide_eq_false_iff_not]
  constructor
  · intro h a h2 hle
    exact h a ⟨h2, by omega⟩
  · rintro h a ⟨h2, hlt⟩
    exact h a h2 (by omega)

/-- The strong-liar condition in `ZMod n`: `x ^ d = 1` or `x ^ (2 ^ r * d) = -1` for some
`r < s`. -/
def IsStrongLiar (n : ℕ) (x : ZMod n) : Prop :=
  x ^ oddPart n = 1 ∨ ∃ r < twoVal n, x ^ (2 ^ r * oddPart n) = -1

theorem natCast_sub_one_eq_neg_one {n : ℕ} (hn : 1 ≤ n) : ((n - 1 : ℕ) : ZMod n) = -1 := by
  rw [Nat.cast_sub hn, ZMod.natCast_self, Nat.cast_one, zero_sub]

theorem powMod_eq_one_iff {n : ℕ} (hn : 2 ≤ n) (a e : ℕ) :
    Nat.powMod a e n = 1 ↔ (a : ZMod n) ^ e = 1 := by
  rw [Nat.powMod_def, ← Nat.cast_pow, ← Nat.cast_one (R := ZMod n), ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt (by omega : 1 < n)]

theorem powMod_eq_neg_one_iff {n : ℕ} (hn : 2 ≤ n) (a e : ℕ) :
    Nat.powMod a e n = n - 1 ↔ (a : ZMod n) ^ e = -1 := by
  rw [Nat.powMod_def, ← Nat.cast_pow, ← natCast_sub_one_eq_neg_one (by omega : 1 ≤ n),
    ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : n - 1 < n)]

theorem strongWitness_iff {n : ℕ} (hn : 2 ≤ n) (a : ℕ) :
    strongWitness n a ↔ ¬ IsStrongLiar n (a : ZMod n) := by
  unfold strongWitness IsStrongLiar
  simp_rw [ne_eq, powMod_eq_one_iff hn, powMod_eq_neg_one_iff hn, not_or, not_exists, not_and]

/-- Being a strong witness depends only on the residue modulo `n`. -/
theorem strongWitness_mod {n : ℕ} (hn : 2 ≤ n) (a : ℕ) :
    strongWitness n (a % n) ↔ strongWitness n a := by
  rw [strongWitness_iff hn, strongWitness_iff hn, ZMod.natCast_mod]

/-- A strong liar is a unit of `ZMod n`. -/
theorem isUnit_of_isStrongLiar {n : ℕ} (hn : 2 ≤ n) {x : ZMod n} (h : IsStrongLiar n x) :
    IsUnit x := by
  have hd : oddPart n ≠ 0 := (oddPart_odd hn).pos.ne'
  rcases h with h | ⟨r, -, h⟩
  · exact IsUnit.of_pow_eq_one h hd
  · refine IsUnit.of_pow_eq_one (n := 2 ^ r * oddPart n * 2) ?_ (by positivity)
    rw [pow_mul, h]
    norm_num

/-- If `gcd(a, n) > 1`, then `a` is a strong witness for `n` (`n ≥ 2`). -/
theorem strongWitness_of_one_lt_gcd {n a : ℕ} (hn : 2 ≤ n) (hg : 1 < Nat.gcd a n) :
    strongWitness n a := by
  rw [strongWitness_iff hn]
  intro hl
  have hc : a.Coprime n := (ZMod.isUnit_iff_coprime a n).mp (isUnit_of_isStrongLiar hn hl)
  rw [Nat.Coprime] at hc
  omega

/-- If `1 < gcd(a, n)`, `2 ≤ a` and `a < n`, then `a` is a strong witness for `n`. -/
theorem strongWitness_of_gcd {n a : ℕ} (hg : 1 < Nat.gcd a n) (h2 : 2 ≤ a) (han : a < n) :
    strongWitness n a :=
  strongWitness_of_one_lt_gcd (by omega) hg

/-- A unit of `ZMod n` that is a strong liar satisfies `x ^ (n - 1) = 1`. -/
theorem pow_sub_one_eq_one_of_liar {n : ℕ} {x : (ZMod n)ˣ}
    (h : (x : ZMod n) ^ oddPart n = 1 ∨
      ∃ r < twoVal n, (x : ZMod n) ^ (2 ^ r * oddPart n) = -1) :
    x ^ (n - 1) = 1 := by
  rw [← two_pow_twoVal_mul_oddPart n]
  apply Units.ext
  push_cast
  rcases h with h | ⟨r, hr, h⟩
  · rw [mul_comm, pow_mul, h, one_pow]
  · obtain ⟨k, hk⟩ : ∃ k, twoVal n = r + 1 + k := ⟨twoVal n - (r + 1), by omega⟩
    rw [hk, show 2 ^ (r + 1 + k) * oddPart n = (2 ^ r * oddPart n) * 2 * 2 ^ k by ring,
      pow_mul, pow_mul, h]
    norm_num

end ArcsMiller
