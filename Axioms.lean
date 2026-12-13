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

-- Phase 2
#print axioms erh_of_tetti
#print axioms exists_dirichletCharacter_of_ne_top
#print axioms re_digamma_three_quarters
#print axioms re_digamma_five_quarters
#print axioms re_zeta_logDeriv_three_halves_le
#print axioms vonMangoldtTail_half_le
#print axioms bachT_half_nonpos
#print axioms bachBound_of_ge_1000
#print axioms smallCert_all
#print axioms bachBound_of_lt_1000
#print axioms J_LSeries
#print axioms J_zeroSum
#print axioms J_gammaRatio
#print axioms explicit_formula
#print axioms norm_Jpair_le
#print axioms norm_tsum_Jpair_le
#print axioms bach_lemma61_primitive
#print axioms grh_primitiveCharacter_of_grh
#print axioms bachLemma61
#print axioms bachBound_of_tetti
#print axioms millerTest_correct_of_tetti
