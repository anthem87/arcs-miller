# arcs-miller

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25104620.svg)](https://doi.org/10.5281/zenodo.25104620)

Lean 4 formalization of the deterministic Miller test and of its correctness, in two steps: under the
named hypothesis `BachBound` (Bach 1990, Theorem 2), then with `BachBound` proved from the premise
of arcs-bound (`ArcsBound.TettiPrimitivi`, Alpöge's bound) and one classical constant, the `A` of
Bach's Lemma 6.3 from Rosser–Schoenfeld (1962), kept as a named hypothesis. Bach's Lemma 6.1
(Bach 1990) is proved.

License: AGPL-3.0-or-later.

## Statements

All in namespace `ArcsMiller`. No `sorry`, no `axiom`, no `native_decide`.

```lean
def strongWitness (n a : ℕ) : Prop :=
  Nat.powMod a (oddPart n) n ≠ 1 ∧
    ∀ r < twoVal n, Nat.powMod a (2 ^ r * oddPart n) n ≠ n - 1
-- n - 1 = 2 ^ twoVal n * oddPart n, oddPart n odd
-- twoVal n = padicValNat 2 (n - 1), oddPart n = Nat.divMaxPow (n - 1) 2   (Mathlib)

def millerTest (B n : ℕ) : Bool :=
  (List.range' 2 (min B (n - 1) - 1)).all fun a => !decide (strongWitness n a)

theorem millerTest_eq_true_iff (B n : ℕ) :
    millerTest B n = true ↔ ∀ a, 2 ≤ a → a ≤ min B (n - 1) → ¬ strongWitness n a

theorem exists_proper_subgroup_strongLiars {n : ℕ} (hodd : Odd n) (hn3 : 3 ≤ n)
    (hnp : ¬ n.Prime) :
    ∃ H : Subgroup (ZMod n)ˣ, H ≠ ⊤ ∧ ∀ x : (ZMod n)ˣ, IsStrongLiar n (x : ZMod n) → x ∈ H

theorem strongWitness_of_gcd {n a : ℕ} (hg : 1 < Nat.gcd a n) (h2 : 2 ≤ a) (han : a < n) :
    strongWitness n a

def BachBound : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ H : Subgroup (ZMod n)ˣ, H ≠ ⊤ →
    ∃ a : ℕ, 1 ≤ a ∧ (a : ℝ) < 2 * Real.log n ^ 2 ∧
      (¬ a.Coprime n ∨ ∃ h : a.Coprime n, ZMod.unitOfCoprime a h ∉ H)

theorem millerTest_correct (h : BachBound) {n : ℕ} (hodd : Odd n) (hn3 : 3 ≤ n) :
    millerTest ⌊2 * Real.log n ^ 2⌋₊ n = true ↔ n.Prime

-- Phase 2
theorem bachLemma61 : BachLemma61

theorem bachBound_of_tetti (h : ArcsBound.TettiPrimitivi) (hRS : BachConstants) : BachBound

theorem millerTest_correct_of_tetti (h : ArcsBound.TettiPrimitivi) (hRS : BachConstants) {n : ℕ}
    (hodd : Odd n) (hn3 : 3 ≤ n) :
    millerTest ⌊2 * Real.log n ^ 2⌋₊ n = true ↔ n.Prime
```

## What is proved and what is assumed

Proved (kernel-checked, axioms `propext`, `Classical.choice`, `Quot.sound` only):

* the algebra of the Miller test and `millerTest_correct` under `BachBound`;
* `BachBound` for `3 ≤ m < 1000`, with no hypothesis (`bachBound_of_lt_1000`: a small divisor
  or a small primitive root, certificate checked by `decide +kernel`);
* Bach's Lemma 6.1 (p. 370) at `a = 1/2`, for `x ≥ 2 (log 1000)²`, under RH and GRH for the
  characters modulo `m` (`bachLemma61`). For a primitive character (`bach_lemma61_primitive`):
  the kernel `x^s/(s + 1/2)²` on `Re s = 2` applied to `−ζ′/ζ + L′/L = Σ Λ(n)(1 − χ(n)) n^(−s)`
  (Bach's Lemmas 4.1 and 4.4); the Hadamard expansions of `ξ` and `Λ(s, χ)` centred at `s = 2`;
  the sums over zeros on the critical line bounded through `Σ m_ρ/|ρ|²` for `ζ` and
  `Σ m_ρ/(1 + γ²)` for `L` (Bach's Lemmas 5.4–5.6); for odd `χ` the trivial zeros replaced by
  `J_x[∫₀¹ u^s/(1 + u) du] ≥ 0`. Then the passage to the primitive character inducing `χ`
  (Mathlib's `primitiveCharacter`, `LFunction_changeLevel`).
* `BachBound` for `m ≥ 1000` from the two premises below and `bachLemma61`, following Bach's proof of Theorem 2
  with `a = 1/2` (`bachBound_of_ge_1000`): the character detecting a proper subgroup, ERH from
  `TettiPrimitivi`, `ψ(3/4)` and `ψ(5/4)` in closed form, a bound on `ζ′/ζ(3/2)`, the tail
  `Σ_{n ≥ x} Λ(n)/n^(3/2)` by summation by parts, and all numerics with rational bounds.

Assumed (hypotheses of the final theorems, not axioms):

* `ArcsBound.TettiPrimitivi`: Alpöge's bound, the named premise of arcs-bound v1.0.0. It gives
  RH and GRH for every Dirichlet character (`ArcsBound.GRH_dai_tetti`).
* `BachConstants`: `Chebyshev.psi t ≤ 1.03883 * t` for all `t > 0` (Chebyshev's function, written
  `μ` by Bach), the constant `A` of Bach's Lemma 6.3 (p. 371), from Rosser–Schoenfeld (1962),
  (3.35). The constant `B` is not used.

Also: `millerTest_of_prime` (a prime passes for every `B`, no hypothesis),
`millerTest_correct_of_le` (any `B ≥ ⌊2 (log n)²⌋₊`), and the computable bound
`millerBound n = (Nat.log 2 n + 1) ^ 2` with `floor_le_millerBound` and
`millerTest_millerBound_correct`.

`BachBound` is Theorem 2 of E. Bach, *Explicit bounds for primality testing and related problems*,
Math. Comp. 55 (1990), §6, p. 372 (under ERH), at `x = 2 (log n)²`: some positive integer below
`2 (log n)²` is not in `H`, either because it is not prime to `n` or because its class is a unit
outside `H`. It is the hypothesis of `millerTest_correct`, and it is proved under
`ArcsBound.TettiPrimitivi` and `BachConstants` (`bachBound_of_tetti`, `ArcsMiller/Final.lean`),
from `bachBound_of_lt_1000` and `bachBound_of_ge_1000`. In `millerTest_correct` the non-coprime
case gives a witness by `strongWitness_of_gcd`; when that integer is `≥ n` (small `n` only), the
least prime factor of `n` is used instead. The paper that describes this development is on
Zenodo (see [Paper](#paper)).

## Departures from Bach's text

* `BachBound` is Theorem 2 at `x = 2 (log n)²`. For `n ≥ 3` the two are equivalent: an
  integer not prime to `n` is not in `H` (Bach's `G`), and strict `<` matches the paper.
* Lemma 6.1 is stated at `a = 1/2`, for `x ≥ 2 (log 1000)²`, with RH and GRH for the
  characters modulo `m` as an explicit antecedent. Each choice makes it weaker than the
  printed lemma, which gives no range for `x` and fails for small `x` and even `χ`.
* In the proof of Lemma 6.1 the Hadamard expansions of `ξ` and `Λ(s, χ)` are centred at
  `s = 2`, each zero term is bounded with `|2 − ρ| ≥ |ρ + 1/2|` on the critical line, and for
  odd `χ` the trivial zeros are replaced by `J_x[∫₀¹ u^s/(1 + u) du] ≥ 0`.
* Only the constant `A` of Lemma 6.3 is used. The term `−μ(x)/x^(1+a)` is dropped (it is
  `≤ 0`), which gives `3A/√(x − 1)` by discrete summation by parts; `B` is not needed.
* The values `ψ(3/4)`, `ψ(5/4)` and the bound on `ζ′/ζ(3/2)`, taken by Bach from tables, are
  proved. Only `t(x) ≤ 0` is used, not `0 ≤ log m + t(x)`.
* For `3 ≤ m < 1000` a kernel-checked certificate gives a small divisor or a small primitive
  root, in place of the convexity argument and the cited table of primitive roots.
* The character with `H ⊆ ker χ` comes from duality on `(ZMod m)ˣ ⧸ H`, with no reduction to
  a maximal subgroup.

## Files

* `ArcsMiller/Basic.lean`: `n − 1 = 2^s d`, `strongWitness`, `millerTest`, `IsStrongLiar`, the
  bridge between `Nat.powMod` and `ZMod n`, and `strongWitness_of_gcd`.
* `ArcsMiller/Prime.lean`: a prime has no strong witness in `[1, p − 1]` (Fermat plus square
  roots of `1` in a field).
* `ArcsMiller/Subgroup.lean`: for odd composite `n`, the strong liars lie in a proper subgroup.
  Case `p² ∣ n`: `{x | x^(n−1) = 1}`, proper via `1 + n/p`. Case `n` squarefree:
  `{x | x^m = ±1}` with `m = 2^{r₀} d`, proper via `ZMod.chineseRemainder`
  (Crandall–Pomerance §3.5; Bach 1990 §3).
* `ArcsMiller/Correctness.lean`: `BachBound`, `millerTest_correct`, `millerBound`.
* `ArcsMiller/BachHypotheses.lean`: `r`, `s`, `t` of Lemma 6.1, the statement `BachLemma61`
  (with the restrictions explained in its docstring), `BachConstants`.
* `ArcsMiller/Explicit.lean`: the line integral `J_x[F]` with kernel `x^s/(s + 1/2)²`, its value
  on a Dirichlet series (`J_LSeries`) and on a sum over zeros (`J_zeroSum`).
* `ArcsMiller/ExplicitOdd.lean`: `J_x[∫₀¹ u^s/(1 + u) du]` is real and `≥ 0`.
* `ArcsMiller/Lemma61.lean`: the explicit formula (`explicit_formula`) and the bound on each zero
  term (`norm_Jpair_le`).
* `ArcsMiller/Lemma61Bound.lean`: the archimedean term, the sums over zeros, and Lemma 6.1 for a
  primitive character (`bach_lemma61_primitive`).
* `ArcsMiller/Lemma61Proof.lean`: `bachLemma61`, through the primitive character;
  `grh_primitiveCharacter_of_grh` passes GRH from `χ` to the primitive character inducing it.
* `ArcsMiller/Grh.lean`: ERH for `ζ` and every character mod `m` from `TettiPrimitivi`.
* `ArcsMiller/Character.lean`: a proper subgroup lies in the kernel of a nonprincipal character.
* `ArcsMiller/Numerics/`: `ψ(3/4)`, `ψ(5/4)`; `ζ′/ζ(3/2)`; the tail of `Σ Λ(n)/n^(3/2)`.
* `ArcsMiller/Large.lean`: `t ≤ 0`, bounds on `r`, `s`, and `BachBound` for `m ≥ 1000`.
* `ArcsMiller/Small.lean`: `BachBound` for `3 ≤ m < 1000` (kernel certificate).
* `ArcsMiller/Final.lean`: `bachBound_of_tetti`, `millerTest_correct_of_tetti`.
* `checks/bach_values.py`: numerical sanity check of the transcribed constants (see below).
* `Axioms.lean`: `#print axioms` for the main declarations.
* `Eval.lean`: numerical runs (see below).

## What was reused

Mathlib has Fermat pseudoprimes (`Mathlib/NumberTheory/FermatPsp.lean`) and Carmichael numbers
(`Mathlib/NumberTheory/CarmichaelNumber.lean`), but no strong pseudoprimes or Miller–Rabin.
Used from Mathlib: `Nat.powMod` (core), `padicValNat`, `Nat.divMaxPow`,
`ZMod.pow_card_sub_one_eq_one`, `ZMod.chineseRemainder`, `ZMod.unitOfCoprime`,
`Nat.squarefree_iff_prime_squarefree`, `Real.log_two_lt_d9`. Phase 2 uses `Complex.digamma`
(`digamma_one_half`, `digamma_two_mul`, `digamma_one_sub`), `LSeries_vonMangoldt_eq_deriv_riemannZeta_div`,
`Chebyshev.psi`, `CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity`, `MulChar.ofUnitHom`, and
from arcs-bound `GRH_dai_tetti`. Nothing in lean-base or arcs-bound covers strong witnesses.

For Lemma 6.1: from lean-base, `LeanBase.Classical.Analytic` (Hadamard's formula for
`Λ(s, χ)` and the sum `Σ m_ρ/(1 + γ²)` under GRH; the Perron integrals of `x^s/(s + a)²`; Riemann's
`ξ` and `Σ m_ρ/|ρ|²` under RH; the ratio `Γℝ(s)/Γℝ(s + 1)`). These rest on the Hadamard
factorization of entire functions of finite order, from the PrimeNumberTheoremAnd project, vendored
in lean-base as in A. V. Sutherland's schoenfeld-rh-lean; the treatment of the explicit formula
(Mellin inversion of indicator functions, `L¹` bounds that make the sums over zeros absolutely
convergent) follows PrimeNumberTheoremAnd and Sutherland. From Mathlib: `mellinInv_mellin_eq`,
`completedLFunction`, `DirichletCharacter.primitiveCharacter`, `LFunction_changeLevel`.

## Dependencies

Same Lean toolchain (`v4.36.0-rc2`) and Mathlib commit (`3e18214`) as arcs-bound.
`lakefile.toml` requires lean-base at tag `v1.2.0` (`a97f7e1`) and arcs-bound at tag `v1.0.0`
(`f196d85`), both by git. lean-base `v1.2.0` is `v1.0.0` (`08d8973`, the commit pinned by
arcs-bound `v1.0.0`) plus the Hadamard factorization of PrimeNumberTheoremAnd, vendored unmodified
from schoenfeld-rh-lean, the Dirichlet `L`-function results built on it (`v1.1.0`), and the Perron
integrals, `ξ` and the `Γℝ` ratio used for Lemma 6.1 (`v1.2.0`). Fetch the Mathlib cache with
`lake exe cache get` before `lake build`.

## How to check

```
lake exe cache get
lake build
lake env lean DepsCheck.lean   # GRH_dai_tetti, TettiPrimitivi resolve
lake env lean Axioms.lean
lake env lean Eval.lean
uv run --with mpmath python checks/bach_values.py   # numerical check, not a proof
```

## Numerical runs (`#eval`, not proofs)

`Eval.lean` runs `millerTest (millerBound n) n` on `2^61 − 1`, `2^89 − 1` (prime: `true`),
`561`, `1105` (least strong witness `2`: `false`) and `3215031751` (strong pseudoprime to bases
`2, 3, 5, 7`, least strong witness `11`: `false`), and compares `millerTest` with `Nat.Prime`
for every odd `n` with `3 ≤ n ≤ 10^5`, once with `millerBound` and once with
`⌊2 (log n)²⌋₊` computed in `Float`. Both comparisons report no disagreement. These are `#eval`
computations: they are not checked by the kernel and are not part of any theorem.

## Numerical check of the transcribed constants (not a proof)

`checks/bach_values.py` (mpmath, 40 digits) checks the values the Lean proof takes from the
literature or uses as rational bounds: `max ψ(n)/n = 1.03882058…` at `n = 113` for `n ≤ 10⁷`
(below `A = 1.03883`); the constant `B = 2.05282` for `n ≤ 10⁷` (informational, not assumed);
the closed forms of `ψ(3/4)`, `ψ(5/4)`; `ζ′/ζ(3/2) = −1.5052…`; the margins `t(x₀) ≤ 0` and
`(9/8)(1 + r + 2s/log 1000) < √2` at `x₀ = 2 (log 1000)²`. It is floating-point arithmetic on
a finite range: a check, not a proof.

## Paper

A. Mennillo, "A formalization of the correctness of a deterministic Miller primality test through
the arcs of subset sums on primes and their bound", Zenodo, 2026,
doi:[10.5281/zenodo.25104590](https://doi.org/10.5281/zenodo.25104590).

## How to cite

* Software, latest release (`v0.1.0`):
  doi:[10.5281/zenodo.25104620](https://doi.org/10.5281/zenodo.25104620); all versions:
  doi:[10.5281/zenodo.25104619](https://doi.org/10.5281/zenodo.25104619).
* Paper: doi:[10.5281/zenodo.25104590](https://doi.org/10.5281/zenodo.25104590).

`CITATION.cff` contains the same data.
