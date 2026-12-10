/-
Copyright (c) 2026 Antonio Mennillo.
SPDX-License-Identifier: AGPL-3.0-or-later
-/
import ArcsMiller

/-! Axiom check: every declaration below must depend only on `propext`, `Classical.choice`,
`Quot.sound`. Run with `lake env lean Axioms.lean`. -/

open ArcsMiller

#print axioms strongWitness_iff
#print axioms strongWitness_mod
#print axioms strongWitness_of_gcd
#print axioms millerTest_eq_true_iff
#print axioms not_strongWitness_of_prime
#print axioms exists_proper_subgroup_strongLiars
#print axioms millerTest_of_prime
#print axioms exists_strongWitness_le
#print axioms millerTest_correct_of_le
#print axioms millerTest_correct
#print axioms floor_le_millerBound
#print axioms millerTest_millerBound_correct
