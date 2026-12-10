/-
Copyright (c) 2026 Antonio Mennillo.
SPDX-License-Identifier: AGPL-3.0-or-later
-/
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# A Dirichlet character detecting a proper subgroup

Bach, proof of Theorem 2 (p. 372): "Without loss of generality, G is maximal. There is then a
nonprincipal character χ with G ⊂ kernel(χ)". Here directly, without passing to a maximal
subgroup:

* `exists_dirichletCharacter_of_ne_top`: for a proper subgroup `H` of `(ZMod m)ˣ` there is a
  Dirichlet character `χ ≠ 1` modulo `m` with `χ u = 1` for every `u ∈ H`. Duality for the finite
  commutative group `(ZMod m)ˣ ⧸ H` (`CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity`),
  composed with the quotient map and read as a Dirichlet character (`MulChar.ofUnitHom`).
* `apply_eq_one_of_forall_mem`: if every positive integer `n < x` is prime to `m` with class in
  `H`, then `χ n = 1` for every positive `n < x`: the hypothesis of Bach's Lemma 6.1.
-/

namespace ArcsMiller

/-- A proper subgroup of `(ZMod m)ˣ` lies in the kernel of a nonprincipal Dirichlet character. -/
theorem exists_dirichletCharacter_of_ne_top {m : ℕ} [NeZero m] {H : Subgroup (ZMod m)ˣ}
    (hH : H ≠ ⊤) : ∃ χ : DirichletCharacter ℂ m, χ ≠ 1 ∧ ∀ u ∈ H, χ (u : ZMod m) = 1 := by
  obtain ⟨g, hg⟩ : ∃ g, g ∉ H := by
    by_contra hall
    push Not at hall
    exact hH (eq_top_iff.mpr fun g _ => hall g)
  have hg' : (QuotientGroup.mk g : (ZMod m)ˣ ⧸ H) ≠ 1 := by
    rwa [Ne, QuotientGroup.eq_one_iff]
  have : Finite ((ZMod m)ˣ ⧸ H) := Finite.of_surjective _ (QuotientGroup.mk'_surjective H)
  have : NeZero ((Monoid.exponent ((ZMod m)ˣ ⧸ H) : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr (Monoid.exponent_ne_zero_of_finite (G := (ZMod m)ˣ ⧸ H))⟩
  obtain ⟨φ, hφ⟩ :=
    CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity ((ZMod m)ˣ ⧸ H) ℂ hg'
  let ψ : (ZMod m)ˣ →* ℂˣ := φ.comp (QuotientGroup.mk' H)
  refine ⟨MulChar.ofUnitHom ψ, fun h1 => hφ ?_, fun u hu => ?_⟩
  · have := congrArg (fun χ : DirichletCharacter ℂ m => χ (g : ZMod m)) h1
    simp only [MulChar.ofUnitHom_coe, MulChar.one_apply_coe] at this
    exact Units.ext this
  · rw [MulChar.ofUnitHom_coe]
    simp [ψ, (QuotientGroup.eq_one_iff u).mpr hu]

/-- If every positive integer `n < x` is prime to `m` with class in `H`, and `χ = 1` on `H`, then
`χ n = 1` for every positive integer `n < x`. -/
theorem apply_eq_one_of_forall_mem {m : ℕ} {H : Subgroup (ZMod m)ˣ}
    {χ : DirichletCharacter ℂ m} (hχ : ∀ u ∈ H, χ (u : ZMod m) = 1) {x : ℝ}
    (hall : ∀ n : ℕ, 0 < n → (n : ℝ) < x → ∃ h : n.Coprime m, ZMod.unitOfCoprime n h ∈ H) :
    ∀ n : ℕ, 0 < n → (n : ℝ) < x → χ n = 1 := by
  intro n hn hnx
  obtain ⟨h, hmem⟩ := hall n hn hnx
  have := hχ _ hmem
  rwa [ZMod.coe_unitOfCoprime] at this

end ArcsMiller
