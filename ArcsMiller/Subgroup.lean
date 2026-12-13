/-
Copyright (c) 2026 Antonio Mennillo.
SPDX-License-Identifier: AGPL-3.0-or-later
-/
import ArcsMiller.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.LinearCombination

/-!
# Strong liars of an odd composite lie in a proper subgroup

Classical (Crandall–Pomerance, *Prime Numbers*, §3.5; Bach 1990, §3). For odd composite `n`
the units of `ZMod n` that are strong liars lie in a proper subgroup `H < (ZMod n)ˣ`.

* `p ^ 2 ∣ n` for some prime `p`: `H = {x | x ^ (n - 1) = 1}`. It is proper because
  `u = n / p` has `u ^ 2 = 0` in `ZMod n`, so `(1 + u) ^ (n - 1) = 1 + (n - 1) u = 1 - u ≠ 1`.
* `n` squarefree: `n = p * q` with `p, q ≥ 3` coprime. Let `r₀` be the largest `r < s` with
  some unit `x` such that `x ^ (2 ^ r * d) = -1` (`r = 0` works with `x = -1`, since `d` is
  odd), and `m = 2 ^ r₀ * d`. Then `H = {x | x ^ m = ± 1}`. It is proper by the Chinese
  remainder theorem (`ZMod.chineseRemainder`): the unit `y ≡ x₀ (mod p)`, `y ≡ 1 (mod q)` has
  `y ^ m ≡ -1 (mod p)` and `y ^ m ≡ 1 (mod q)`.
-/

namespace ArcsMiller

/-- The strong-liar condition for a unit, read in the unit group. -/
theorem isStrongLiar_units_iff {n : ℕ} (x : (ZMod n)ˣ) :
    IsStrongLiar n (x : ZMod n) ↔
      x ^ oddPart n = 1 ∨ ∃ r < twoVal n, x ^ (2 ^ r * oddPart n) = -1 := by
  have e1 : ∀ k, (x : ZMod n) ^ k = 1 ↔ x ^ k = 1 := fun k => by
    rw [← Units.val_pow_eq_pow_val, Units.val_eq_one]
  have e2 : ∀ k, (x : ZMod n) ^ k = -1 ↔ x ^ k = -1 := fun k => by
    rw [← Units.val_pow_eq_pow_val, Units.ext_iff, Units.val_neg, Units.val_one]
  simp only [IsStrongLiar, e1, e2]

/-! ## Case `p ^ 2 ∣ n` -/

/-- If `n = p * p * m` with `p` prime, some unit `y` has `y ^ (n - 1) ≠ 1`. -/
theorem exists_pow_sub_one_ne_one {n p m : ℕ} (hp : p.Prime) (hn : n = p * p * m)
    (hn3 : 3 ≤ n) : ∃ y : (ZMod n)ˣ, y ^ (n - 1) ≠ 1 := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => by simp [h] at hn; omega
  set u : ZMod n := ((p * m : ℕ) : ZMod n) with hu_def
  have huu : u * u = 0 := by
    rw [hu_def, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    exact ⟨m, by rw [hn]; ring⟩
  have hu : u ≠ 0 := by
    rw [hu_def, Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have hle := Nat.le_of_dvd (Nat.mul_pos hp.pos hm) h
    rw [hn] at hle
    have := hp.two_le
    nlinarith [Nat.mul_pos hp.pos hm]
  have hpow : ∀ k : ℕ, (1 + u) ^ k = 1 + (k : ZMod n) * u := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih]
      push_cast
      linear_combination (k : ZMod n) * huu
  let y : (ZMod n)ˣ :=
    ⟨1 + u, 1 - u, by linear_combination -huu, by linear_combination -huu⟩
  refine ⟨y, fun h => hu ?_⟩
  have h' : (1 + u) ^ (n - 1) = 1 := by
    have := congrArg Units.val h
    rwa [Units.val_pow_eq_pow_val, Units.val_one] at this
  rw [hpow, natCast_sub_one_eq_neg_one (by omega)] at h'
  linear_combination -h'

/-- If `p ^ 2 ∣ n`, the strong liars lie in the proper subgroup `{x | x ^ (n - 1) = 1}`. -/
theorem exists_subgroup_of_sq_dvd {n p : ℕ} (hp : p.Prime) (hpp : p * p ∣ n) (hn3 : 3 ≤ n) :
    ∃ H : Subgroup (ZMod n)ˣ, H ≠ ⊤ ∧ ∀ x : (ZMod n)ˣ, IsStrongLiar n (x : ZMod n) → x ∈ H := by
  obtain ⟨m, hm⟩ := hpp
  obtain ⟨y, hy⟩ := exists_pow_sub_one_ne_one hp hm hn3
  refine ⟨(powMonoidHom (n - 1) : (ZMod n)ˣ →* (ZMod n)ˣ).ker, fun htop => hy ?_, fun x hx => ?_⟩
  · have : y ∈ (powMonoidHom (n - 1) : (ZMod n)ˣ →* (ZMod n)ˣ).ker := htop ▸ Subgroup.mem_top y
    simpa [MonoidHom.mem_ker] using this
  · rw [MonoidHom.mem_ker, powMonoidHom_apply]
    exact pow_sub_one_eq_one_of_liar hx

/-! ## Case `n` squarefree -/

/-- Chinese remainder step: for coprime `n₁, n₂ > 2` and a unit `x₀` with `x₀ ^ k = -1`, some
unit `y` has `y ^ k ≠ 1` and `y ^ k ≠ -1`. -/
theorem exists_pow_ne_pm_one {n₁ n₂ : ℕ} (hc : n₁.Coprime n₂) (h₁ : 2 < n₁) (h₂ : 2 < n₂)
    (k : ℕ) (x₀ : (ZMod (n₁ * n₂))ˣ) (hx₀ : x₀ ^ k = -1) :
    ∃ y : (ZMod (n₁ * n₂))ˣ, y ^ k ≠ 1 ∧ y ^ k ≠ -1 := by
  have : Fact (2 < n₁) := ⟨h₁⟩
  have : Fact (2 < n₂) := ⟨h₂⟩
  let e := ZMod.chineseRemainder hc
  have hx₀' : (x₀ : ZMod (n₁ * n₂)) ^ k = -1 := by
    rw [← Units.val_pow_eq_pow_val, hx₀, Units.val_neg, Units.val_one]
  let v : ZMod (n₁ * n₂) := e.symm ((e x₀).1, 1)
  have hv : IsUnit v := by
    have h1 : IsUnit (e x₀).1 := ((x₀.isUnit.map e).map (RingHom.fst _ _) :)
    have h2 : IsUnit (((e x₀).1, (1 : ZMod n₂)) : ZMod n₁ × ZMod n₂) :=
      Prod.isUnit_iff.mpr ⟨h1, isUnit_one⟩
    exact h2.map e.symm
  have key : e (v ^ k) = (-1, 1) := by
    rw [map_pow, RingEquiv.apply_symm_apply]
    ext
    · simp only [Prod.pow_fst]
      rw [← Prod.pow_fst, ← map_pow, hx₀', map_neg, map_one]
      rfl
    · simp
  refine ⟨hv.unit, fun h => ?_, fun h => ?_⟩
  · have h' : v ^ k = 1 := by
      have := congrArg Units.val h
      rwa [Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one] at this
    rw [h', map_one] at key
    exact ZMod.neg_one_ne_one (congrArg Prod.fst key).symm
  · have h' : v ^ k = -1 := by
      have := congrArg Units.val h
      rwa [Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_neg, Units.val_one] at this
    rw [h', map_neg, map_one] at key
    exact ZMod.neg_one_ne_one (congrArg Prod.snd key)

/-- If every unit `x₀` with `x₀ ^ k = -1` can be matched by a unit `y` with `y ^ k ≠ ± 1`, the
strong liars lie in a proper subgroup. -/
theorem exists_subgroup_of_split {n : ℕ} (hn3 : 3 ≤ n)
    (hsplit : ∀ (k : ℕ) (x₀ : (ZMod n)ˣ), x₀ ^ k = -1 → ∃ y : (ZMod n)ˣ, y ^ k ≠ 1 ∧ y ^ k ≠ -1) :
    ∃ H : Subgroup (ZMod n)ˣ, H ≠ ⊤ ∧ ∀ x : (ZMod n)ˣ, IsStrongLiar n (x : ZMod n) → x ∈ H := by
  classical
  let P : ℕ → Prop := fun r => ∃ x : (ZMod n)ˣ, x ^ (2 ^ r * oddPart n) = -1
  have hP0 : P 0 := ⟨-1, by simpa using (oddPart_odd (by omega : 2 ≤ n)).neg_one_pow⟩
  obtain ⟨r₀, hr₀P, hr₀max⟩ : ∃ r₀, P r₀ ∧ ∀ r ≤ twoVal n - 1, P r → r ≤ r₀ :=
    ⟨Nat.findGreatest P (twoVal n - 1), Nat.findGreatest_spec (Nat.zero_le _) hP0,
      fun r hr hPr => Nat.le_findGreatest hr hPr⟩
  obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ r₀ * oddPart n := ⟨_, rfl⟩
  let H : Subgroup (ZMod n)ˣ :=
    { carrier := {x | x ^ m = 1 ∨ x ^ m = -1}
      one_mem' := by simp
      mul_mem' := by
        rintro a b (ha | ha) (hb | hb) <;> simp [mul_pow, ha, hb]
      inv_mem' := by
        rintro a (ha | ha) <;> simp [inv_pow, ha] }
  refine ⟨H, fun htop => ?_, fun x hx => ?_⟩
  · obtain ⟨x₀, hx₀⟩ := hr₀P
    obtain ⟨y, hy1, hy2⟩ := hsplit m x₀ (hm ▸ hx₀)
    have : y ∈ H := htop ▸ Subgroup.mem_top y
    rcases this with h | h
    · exact hy1 h
    · exact hy2 h
  · rw [isStrongLiar_units_iff] at hx
    show x ^ m = 1 ∨ x ^ m = -1
    rcases hx with h | ⟨r, hr, h⟩
    · left
      rw [hm, mul_comm, pow_mul, h, one_pow]
    · have hle : r ≤ r₀ := hr₀max r (by omega) ⟨x, h⟩
      rcases hle.eq_or_lt with heq | hlt
      · right
        rw [hm, ← heq]
        exact h
      · left
        obtain ⟨k, hk⟩ : ∃ k, r₀ = r + (k + 1) := ⟨r₀ - r - 1, by omega⟩
        rw [hm, hk, show 2 ^ (r + (k + 1)) * oddPart n = 2 ^ r * oddPart n * 2 ^ (k + 1) by ring,
          pow_mul, h]
        exact Even.neg_one_pow ⟨2 ^ k, by ring⟩

/-! ## The algebraic lemma -/

/-- For odd composite `n ≥ 3`, the units that are strong liars lie in a proper subgroup of
`(ZMod n)ˣ`. -/
theorem exists_proper_subgroup_strongLiars {n : ℕ} (hodd : Odd n) (hn3 : 3 ≤ n)
    (hnp : ¬ n.Prime) :
    ∃ H : Subgroup (ZMod n)ˣ, H ≠ ⊤ ∧ ∀ x : (ZMod n)ˣ, IsStrongLiar n (x : ZMod n) → x ∈ H := by
  by_cases hsq : Squarefree n
  · obtain ⟨p, hp, q, rfl⟩ : ∃ p, p.Prime ∧ p ∣ n :=
      ⟨n.minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd n⟩
    have hoddq : Odd q := (Nat.odd_mul.mp hodd).2
    have hoddp : Odd p := (Nat.odd_mul.mp hodd).1
    have hp3 : 2 < p := by
      rcases hp.eq_two_or_odd' with h | h
      · subst h; exact absurd hoddp (by decide)
      · have := hp.two_le
        obtain ⟨j, rfl⟩ := h
        omega
    have hq1 : q ≠ 1 := by
      rintro rfl
      exact hnp (by simpa using hp)
    have hq3 : 2 < q := by
      obtain ⟨j, rfl⟩ := hoddq
      omega
    have hcop : p.Coprime q := by
      refine (Nat.Prime.coprime_iff_not_dvd hp).mpr fun h => ?_
      have hu := hsq p (Nat.mul_dvd_mul_left p h)
      exact hp.one_lt.ne' (Nat.isUnit_iff.mp hu)
    exact exists_subgroup_of_split hn3 (exists_pow_ne_pm_one hcop hp3 hq3)
  · rw [Nat.squarefree_iff_prime_squarefree] at hsq
    push Not at hsq
    obtain ⟨p, hp, hpp⟩ := hsq
    exact exists_subgroup_of_sq_dvd hp hpp hn3

end ArcsMiller
