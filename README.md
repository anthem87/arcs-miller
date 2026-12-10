# arcs-miller

Lean 4 formalization of the deterministic Miller test and of its correctness under a named
hypothesis on small non-residues of proper subgroups of `(ZMod n)ˣ` (Bach 1990).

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
```

Also: `millerTest_of_prime` (a prime passes for every `B`, no hypothesis),
`millerTest_correct_of_le` (any `B ≥ ⌊2 (log n)²⌋₊`), and the computable bound
`millerBound n = (Nat.log 2 n + 1) ^ 2` with `floor_le_millerBound` and
`millerTest_millerBound_correct`.

`BachBound` is a hypothesis of the final theorem, not an axiom and not proved here. It is
Theorem 2 of E. Bach, *Explicit bounds for primality testing and related problems*, Math. Comp.
55 (1990), §6, p. 372 (under ERH), at `x = 2 (log n)²`: some positive integer below
`2 (log n)²` is not in `H`, either because it is not prime to `n` or because its class is a unit
outside `H`. In `millerTest_correct` the non-coprime case gives a witness by `strongWitness_of_gcd`;
when that integer is `≥ n` (small `n` only), the least prime factor of `n` is used instead.
`PLAN.md` §0 transcribes Theorems 2 and 3 and compares them with `BachBound`; the rest of
`PLAN.md` describes the route to `BachBound` from `ArcsBound.GRH_dai_tetti`. A copy of the
paper is in `refs/`.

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
* `Axioms.lean`: `#print axioms` for the main declarations.
* `Eval.lean`: numerical runs (see below).

## What was reused

Mathlib has Fermat pseudoprimes (`Mathlib/NumberTheory/FermatPsp.lean`) and Carmichael numbers
(`Mathlib/NumberTheory/CarmichaelNumber.lean`), but no strong pseudoprimes or Miller–Rabin.
Used from Mathlib: `Nat.powMod` (core), `padicValNat`, `Nat.divMaxPow`,
`ZMod.pow_card_sub_one_eq_one`, `ZMod.chineseRemainder`, `ZMod.unitOfCoprime`,
`Nat.squarefree_iff_prime_squarefree`, `Real.log_two_lt_d9`. Nothing in lean-base or arcs-bound
covers strong witnesses; arcs-bound enters only through the plan.

## Dependencies

Same Lean toolchain (`v4.36.0-rc2`) and Mathlib commit (`3e18214`) as arcs-bound.
`lakefile.toml` requires lean-base at `08d8973` and arcs-bound at tag `v1.0.0` (`f196d85`),
both by git. Fetch the Mathlib cache with `lake exe cache get` before `lake build`.

## How to check

```
lake exe cache get
lake build
lake env lean DepsCheck.lean   # GRH_dai_tetti, TettiPrimitivi resolve
lake env lean Axioms.lean
lake env lean Eval.lean
```

## Numerical runs (`#eval`, not proofs)

`Eval.lean` runs `millerTest (millerBound n) n` on `2^61 − 1`, `2^89 − 1` (prime: `true`),
`561`, `1105` (least strong witness `2`: `false`) and `3215031751` (strong pseudoprime to bases
`2, 3, 5, 7`, least strong witness `11`: `false`), and compares `millerTest` with `Nat.Prime`
for every odd `n` with `3 ≤ n ≤ 10^5`, once with `millerBound` and once with
`⌊2 (log n)²⌋₊` computed in `Float`. Both comparisons report no disagreement. These are `#eval`
computations: they are not checked by the kernel and are not part of any theorem.
