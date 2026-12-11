# PLAN — from GRH to `BachBound`

## Status: phase 2 carried out, Lemma 6.1 proved

`bachLemma61 : BachLemma61` (`ArcsMiller/Lemma61Proof.lean`), and
`bachBound_of_tetti (h : ArcsBound.TettiPrimitivi) (hRS : BachConstants) : BachBound` and
`millerTest_correct_of_tetti` are proved (`ArcsMiller/Final.lean`), axioms
`propext`, `Classical.choice`, `Quot.sound` only. The sections below are the plan as written
before the work, kept for reference; where the formalization departs from them or from the paper:

* `BachLemma61` (H3.1) is no longer a hypothesis. Its proof differs from Bach's text only in
  bookkeeping: the Hadamard expansions of `ξ` and `Λ(s, χ)` are centred at `s = 2` (as in Bach's
  proof of Lemma 5.4), so that `B(χ)` and `B_ξ` cancel; each zero term is bounded by
  `(√x + (5/2) x^(−1/2) log x + x^(−1/2))/|ρ + 1/2|²` using `|2 − ρ| ≥ |ρ + 1/2|` on the critical
  line; for odd `χ` the trivial zeros are replaced by `J_x[∫₀¹ u^s/(1 + u) du] ≥ 0`. The
  primitive case holds for `x ≥ 64`; the reduction from `χ` modulo `m` to its primitive character
  uses `log N ≤ log m` and GRH for `χ` (`L(s, χ) = L(s, χ*) ∏_{p ∣ m}(1 − χ*(p) p^(−s))`).
* `BachLemma61` (H3.1) is stated at `a = 1/2` only, for `x ≥ 2 (log 1000)²` only, with
  antecedent RH ∧ GRH for every character mod `m`: each choice makes it weaker than the printed
  Lemma 6.1 (the printed lemma has no range for `x` and fails for small `x` and even `χ`).
* `BachConstants` (H3.2) holds only `A = 1.03883`. `B` is not needed: the term `−μ(x)/x^(1+a)` of
  Lemma 6.3 is dropped (it is `≤ 0`), which gives `3A/√(x − 1)` instead of Bach's bound with `B`;
  the tail bound is proved by discrete summation by parts (`ArcsMiller/Numerics/Tail.lean`).
* The values of `ψ` and `ζ′/ζ` that Bach takes from [1, 46] are not hypotheses: `ψ(3/4)`,
  `ψ(5/4)` are proved in closed form from Mathlib, and `ζ′/ζ(3/2) ≤ −(log 2/2^(3/2) + log 3/3^(3/2))`
  from the Dirichlet series of `Λ`.
* Only `t(x) ≤ 0` is used; Bach's lower bound `0 ≤ log m + t(x)` is not needed.
* L1.1 (generation form) and L5.1 (convexity argument) are not used: for `3 ≤ m < 1000` a
  kernel-checked certificate gives a small divisor or a small primitive root for every `m`
  (`ArcsMiller/Small.lean`, `decide +kernel`).
* Bach's reduction to a maximal subgroup is not needed: the character comes directly from
  duality on `(ZMod m)ˣ ⧸ H` (`ArcsMiller/Character.lean`).

---


Goal: replace the named hypothesis `ArcsMiller.BachBound` by a theorem whose premises are

1. `ArcsBound.TettiPrimitivi` (through `ArcsBound.GRH_dai_tetti`), and
2. one named classical hypothesis carrying Bach's explicit analytic inequality (Lemma 6.1 of
   E. Bach, *Explicit bounds for primality testing and related problems*, Math. Comp. 55 (1990),
   no. 191, 355–380, doi:10.1090/S0025-5718-1990-1023756-8; copy in `refs/Bach1990.pdf`).

No code is written in this phase. Statements below are targets; each line says whether the
ingredient exists (Mathlib, arcs-bound, cps, lean-base, arcs-bridge) or is still to be written.

## 0. The source, verbatim

Transcribed from `refs/Bach1990.pdf` (journal page numbers). In §6 of the paper `m` is the
modulus, `n` a positive integer, `x` a real number, `ℤ/(m)*` the unit group; "nontrivial
subgroup" means a subgroup different from `ℤ/(m)*` (the proof of Theorem 2 starts from a
nonprincipal character `χ` with `G ⊂ kernel(χ)`).

**Theorem 2** (p. 372).

> **Theorem 2** (ERH). *Let G be a nontrivial subgroup of ℤ/(m)\* such that n ∈ G for all
> positive n < x. Then x < 2(log m)².*

From its proof (p. 372):

> First assume m ≥ 1000, and take a = 1/2 in Lemma 6.1. By Lemma 6.3,
> 0 ≤ log m + t(x) ≤ log m (appropriate values for ψ and ζ′/ζ can be found in [1, 46]). Thus,
>
> √x ≤ (9/8) log m [1 + r(x) + 2s(x)/log m] ≤ (9/8) log m [1 + r(x) + 2s(x)/log 1000].
>
> But the right side is less than √2 log m, which proves the bound.
>
> Now let m < 1000. If m < 3, there are no nontrivial subgroups of ℤ/(m)\*, so there is nothing
> to prove. If m ≥ 3 is a prime, m has a primitive root less than 1.7(log m)² [48]. Finally, if
> m is composite, it must have a divisor that is at most √m, and √m < 2(log m)² for
> 6 ≤ m ≤ 1000, by a convexity argument.

**Theorem 3** (p. 372).

> **Theorem 3** (ERH). *Let G be a nontrivial subgroup of ℤ/(m)\* such that n ∈ G for all
> positive n < x relatively prime to m. Then x < 3(log m)².*

From its proof (p. 372):

> We will show this holds for m ≥ m₀ = 10⁶; the other values of m can be checked by
> computation. […] Let a = 0.6; for x ≥ 3 log² m₀, the second term on the right-hand side is
> negative and can be ignored. The first term gives a bound for √x that is proportional to
> log m, and direct substitution shows that the coefficient is less than √3.
>
> To verify Theorem 3 for all m ≤ 10⁶, the author wrote a program to find, for each such m, a
> set of small primes that generates ℤ/(m)\*.

**Consequences** (pp. 372–373).

> Two consequences of Theorems 2 and 3 are notable. First, if the ERH is true, then a composite
> number m has a witness for its compositeness (in the sense of [30 or 43]) that is at most
> 2 log² m. Second, if the ERH is true, then ℤ/(m)\* is generated by the numbers less than
> 3 log² m that are relatively prime to m.

**Remark on the constant** (p. 374).

> These computations, and the computations used to verify Theorem 3 for small m, showed that in
> Theorem 2, one can replace "2" by 2/log 3 = 1.657071…, which is the best possible constant.

**The analytic inequality behind Theorem 2** (Lemma 6.1, p. 370). In §6, `χ` is a
nonprincipal character on `ℤ/(m)*`, `m ≥ 2`, of parity `β` (0 if `χ(−1) = 1`, 1 otherwise);
`ψ` is the digamma function, `γ` Euler's constant.

> **Lemma 6.1.** *Let χ be a nonprincipal character on ℤ/(m)\* with χ(n) = 1 for all positive
> n < x. Then, if 0 < a < 1,*
>
> √x / (a + 1)² ≤ (1/(2a + 1)) (1 + r(x)) [log m + t(x)] + s(x),
>
> *where*
>
> r(x) = ((a + 2) log x + 1) / x^{a+1/2},  s(x) = ((5/2) log x + 1) / x^{a+1/2} + β / ((a − 2)² x^{5/2}),
>
> *and*
>
> t(x) = − log π + ψ((a + β + 1)/2) + (2a + 1)(γ + 2 − log(4π)) + 2 (ζ′/ζ)(1 + a) + 4 Σ_{n ≥ x} Λ(n)/n^{1+a}.

Its proof uses Lemma 4.4 (with `S = ∅`) and Lemmas 5.1, 5.4, 5.5, 5.6 (§§4–5). The tail sum
in `t(x)` is bounded by Lemma 6.3 (p. 371):

> **Lemma 6.3.** *Let μ(x) = Σ_{n≤x} Λ(n), and choose A, B > 0 so that μ(t) ≤ At (for all
> positive t), and μ(x) > x − B√x. Then*
>
> Σ_{n ≥ x} Λ(n)/n^{1+a} ≤ (A(a + 1)/a − 1 + B/√x) · 1/x^a.
>
> For x ≤ 10⁸, (3.35) and (4.5) of [37] give the explicit values A = 1.03883, B = 2.05282.

### Comparison with `ArcsMiller.BachBound`

* The earlier version of `BachBound` (a prime to `n`, class outside `H`, `a ≤ 2 (log n)²`) was
  **stronger** than Theorem 2: Theorem 2 only gives a positive integer outside `G`, which may
  fail to be prime to `m`. The coprime form is Theorem 3, with constant 3, not 2.
* The current `BachBound` is Theorem 2 at `x = 2 (log n)²`, for `n ≥ 3`:
  `∃ a, 1 ≤ a ∧ a < 2 (log n)² ∧ (¬ a.Coprime n ∨ ∃ h, ZMod.unitOfCoprime a h ∉ H)`.
  "n ∈ G" for an integer not prime to `m` is false, so "some positive `a < x` is not in `G`" is
  exactly the disjunction. Conversely, the current `BachBound` gives Theorem 2 for every real
  `x ≥ 2 (log m)²` (take the same `a`), so the two are equivalent for `m ≥ 3`; for `m < 3`
  Theorem 2 is vacuous. Strict `<` and the range `n ≥ 3` match the paper.
* `millerTest_correct` uses `BachBound` in this form; the case `gcd(a, n) > 1` is handled by
  `strongWitness_of_gcd`, and the case `a ≥ n` (only for small `n`) by the least prime factor of
  `n`, which is then within the tested range `[2, n − 1]`. The resulting witness bound
  `a ≤ ⌊2 (log n)²⌋₊` matches Bach's "at most 2 log² m".

## 1. Reformulation (no analysis)

**L1.1** `bachBound_at_iff`: for fixed `n ≥ 3`, `BachBound` at `n` holds iff either some
`a ∈ [1, 2 (log n)²)` has `gcd(a, n) > 1`, or the classes of the `a ∈ [1, 2 (log n)²)` prime to
`n` generate `(ZMod n)ˣ` (`Subgroup.closure … = ⊤`). Elementary; uses `Subgroup.closure_le`.
*Status:* to write; Mathlib has `Subgroup.closure`, `Subgroup.closure_le`.

**L1.2** Character detecting a proper subgroup: if `H < (ZMod n)ˣ` is proper, there is a Dirichlet
character `χ ≠ 1` modulo `n` with `χ = 1` on `H` (Bach: "There is then a nonprincipal character
χ with G ⊂ kernel(χ)").
*Status:* Mathlib has the duality step for a finite commutative group,
`CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity` (`Mathlib/GroupTheory/FiniteAbelian/Duality.lean`),
applied to the quotient `(ZMod n)ˣ ⧸ H` at the class of some `g ∉ H`; composing with
`QuotientGroup.mk'` and `MulChar.ofUnitHom` gives `χ : DirichletCharacter ℂ n`. To write: the
composition (short).

**L1.3** If every positive `a < x` is in `H` (in particular prime to `n`), then `χ(a) = 1` for
all positive `a < x`, with `χ` from L1.2: the hypothesis of Lemma 6.1. Elementary.

## 2. GRH for every Dirichlet character

**L2.1** For every `N ≠ 0` and every `χ : DirichletCharacter ℂ N`, the zeros of
`DirichletCharacter.LFunction χ` with `0 < Re s < 1` have `Re s = 1/2`; and `RiemannHypothesis`.
*Status:* exists, conditional: `ArcsBound.GRH_dai_tetti (h : TettiPrimitivi)`
(arcs-bound, `ArcsBound/GrhTetti.lean`). For imprimitive `χ` it goes through
`ArcsBound.zeri_striscia_primitivo` and `ArcsBound.LFunction_primitivo`; for `χ = 1` through
`ArcsBound.zeri_striscia_principale`.
`TettiPrimitivi` is not proved in arcs-bound, arcs-bridge or here: it stays the named premise,
Alpöge's bound (arcs-bound v1.0.0, `ArcsBound/GrhTetti.lean`, docstring of `TettiPrimitivi`).
`ArcsBridge.tettiPrimitivi_of_windowScale` (arcs-bridge, `ArcsBridge/DallaFonte.lean`) does not
supply it: it derives `TettiPrimitivi` from a further hypothesis, the Chebyshev inequality at
window scale `3/2` (`ChebyshevInequalityAtWindowScale (3 / 2)`), which is itself not proved there.
In the final statements of §6 `TettiPrimitivi` appears as a premise.

Bach's theorems assume ERH, which in §6 (Dirichlet characters, `K = ℚ`) is GRH for the
`L(s, χ)` and RH for `ζ`; L2.1 gives both.

**L2.2** Non-vanishing on `Re s ≥ 1`: Mathlib, `DirichletCharacter.LFunction_ne_zero_of_one_le_re`.

**L2.3** Zeros with `Re s ≤ 0` (trivial zeros and the Euler factors removed for imprimitive `χ`)
do not enter Bach's sums over `ρ`, which run over nontrivial zeros. *Status:* by choice of
statement.

## 3. Bach's analytic inequality, as a named hypothesis

**H3.1** `BachLemma61 : Prop` — Lemma 6.1 as transcribed in §0, with its hypothesis "ERH" made
explicit as an antecedent (GRH for the `L(s, χ)` and RH, in the form of L2.1), for every
`m ≥ 2`, every nonprincipal `χ` modulo `m`, every real `x` with `χ(n) = 1` for all positive
`n < x`, and every `0 < a < 1`. The functions `r`, `s`, `t` are written out as in §0 with
Mathlib objects: `Real.digamma` if available (otherwise `ψ` at the two needed points as named
constants), `Real.eulerMascheroniConstant`, `riemannZeta` and its derivative at `1 + a`,
`ArithmeticFunction.vonMangoldt`, and a `tsum` for `Σ_{n ≥ x} Λ(n)/n^{1+a}`.
*Status:* not in Mathlib. It packages Lemma 4.4 and Lemmas 5.1, 5.4–5.6 of the paper (Hadamard
product and explicit estimates for `L′/L`, sums over zeros `Σ 1/|ρ + a|²`); none of these is
in Mathlib, cps, lean-base, arcs-bound or arcs-bridge.
*Update (lean-base `v1.1.0`):* the Hadamard product of `Λ(s, χ)` (χ primitive, χ ≠ 1), the formula
`Re B(χ) = −½ log N − Σ_ρ Re(1/ρ)` and, under GRH, `Σ_ρ m_ρ β/(β² + γ²) = Re Λ′/Λ(1/2 + β, χ)
+ ½ log N` are now in lean-base (`LeanBase.Classical.Analytic`). *Update (lean-base `v1.2.0`):*
`BachLemma61` is proved (`ArcsMiller.bachLemma61`).
Closest existing pieces, for the style of the statement only:
* cps: `CpsLean.TruncatedExplicitFormula` (`lean/CpsLean/Classical/TruncatedExplicitFormula.lean`,
  `ζ` only, constant not explicit), `CpsLean.RiemannVonMangoldt` (`ζ` only, `O`-form),
  zero sums `zeroSumLt` in `CpsLean.Zeros`.
* lean-base: `LeanBase.VonKochPsi`, `LeanBase.RosserSchoenfeld`: named hypotheses citing a
  published theorem with its constants.

**H3.2** `BachLemma63Constants : Prop` — the bounds `μ(t) ≤ 1.03883 t` for all positive `t` and
`μ(x) > x − 2.05282 √x` for `x ≤ 10⁸` (Bach p. 371, from Rosser–Schoenfeld [37], (3.35) and
(4.5)). Lemma 6.3 itself (Stieltjes integration by parts) is classical and can be proved; only
the constants are a citation. *Status:* not in Mathlib; lean-base `RosserSchoenfeld` cites other
inequalities of the same paper (bounds on `π(n)`), not these.

## 4. Assembling `BachBound` for `n ≥ 1000`

**L4.1** With `a = 1/2` in H3.1: `√x ≤ (9/8) log m [1 + r(x) + 2 s(x)/log m]`, using
`0 ≤ log m + t(x) ≤ log m` (Bach p. 372, from Lemma 6.3 and values of `ψ` and `ζ′/ζ` at the
needed points, refs [1, 46] of the paper). The values `ψ(3/4)`, `ψ(5/4)` (the two parities) and
`(ζ′/ζ)(3/2)` enter as interval bounds; Mathlib has `riemannZeta` but no certified numerics for
`ζ′/ζ(3/2)`: these bounds are either proved or added to H3.1 as stated constants.

**L4.2** For `m ≥ 1000` the right side is `< √2 log m`, so `x < 2 (log m)²`: real inequalities in
`log x` and `x^{−1}` for `x` in the relevant range, `nlinarith`/`norm_num` plus `Real.log`
bounds (`Real.log_two_lt_d9` and similar). Combined with L1.2–L1.3: `BachBound` at every
`n ≥ 1000`. *Status:* to write.

## 5. Small `n` (`3 ≤ n < 1000`), as in Bach's proof

**L5.1** `n` composite: `Nat.minFac n ≤ √n` and `√n < 2 (log n)²` for `6 ≤ n ≤ 1000`; `minFac n`
is not prime to `n`, so it is the `a` of `BachBound`. Needs one real inequality on `[6, 1000]`
(Bach: "by a convexity argument"); `n = 4` checked directly.

**L5.2** `n` prime, `3 ≤ n < 1000`: a primitive root `g < 1.7 (log n)² ≤ 2 (log n)²` (Bach cites
[48]). For the 167 odd primes below 1000 this is a finite check: for each prime, a witness `g`
and its order `n − 1` (checked on the prime factors of `n − 1`), by `decide` with `Nat.powMod`;
a primitive root generates `(ZMod n)ˣ`, so it lies outside every proper `H`. Kernel cost: 167
small `powMod` certificates, no `native_decide`.

## 6. Final statements (targets)

* `bachBound_of_lemma61 (h : TettiPrimitivi) (h61 : BachLemma61) (h63 : BachLemma63Constants) :
  BachBound`
* `millerTest_correct_of_tetti (h : TettiPrimitivi) (h61 : BachLemma61)
  (h63 : BachLemma63Constants) {n : ℕ} (hodd : Odd n) (hn3 : 3 ≤ n) :
  millerTest ⌊2 * Real.log n ^ 2⌋₊ n = true ↔ n.Prime` (from `ArcsMiller.millerTest_correct`).

Premises visible in the statement: `TettiPrimitivi` (Alpöge's bound, arcs-bound) and Bach's
Lemma 6.1 and the Rosser–Schoenfeld constants of Lemma 6.3. `#print axioms` must stay at
`propext`, `Classical.choice`, `Quot.sound`.

## Summary (after phase 2)

| Ingredient | Where | Status |
|---|---|---|
| Strong liars in a proper subgroup | `exists_proper_subgroup_strongLiars` | proved |
| `gcd(a, n) > 1` ⇒ strong witness | `strongWitness_of_gcd` | proved |
| `BachBound` ⇒ Miller test correct | `millerTest_correct` | proved |
| Character with `H ⊆ ker χ` | `exists_dirichletCharacter_of_ne_top` | proved |
| RH and GRH for all characters mod `m` | `erh_of_tetti` (from `GRH_dai_tetti`) | conditional on `TettiPrimitivi` |
| Bach Lemma 6.1 | `BachLemma61` | named hypothesis |
| `μ(t) ≤ 1.03883 t` | `BachConstants` | named hypothesis |
| `ψ(3/4)`, `ψ(5/4)` | `re_digamma_three_quarters`, `re_digamma_five_quarters` | proved |
| `ζ′/ζ(3/2)` upper bound | `re_zeta_logDeriv_three_halves_le` | proved |
| Tail of `Σ Λ(n)/n^(3/2)` | `vonMangoldtTail_half_le` | proved from `BachConstants` |
| `BachBound` for `m ≥ 1000` | `bachBound_of_ge_1000` | proved from the three premises |
| `BachBound` for `3 ≤ m < 1000` | `bachBound_of_lt_1000` | proved, no hypothesis |
| `BachBound` | `bachBound_of_tetti` | proved from the three premises |
