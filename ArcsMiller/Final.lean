/-
Copyright (c) 2026 Antonio Mennillo.
SPDX-License-Identifier: AGPL-3.0-or-later
-/
import ArcsMiller.Large
import ArcsMiller.Small
import ArcsMiller.Lemma61Proof

/-!
# `BachBound` and the Miller test from the premise of arcs-bound

* `bachBound_of_tetti`: `BachBound` (Bach's Theorem 2, p. 372) from `ArcsBound.TettiPrimitivi`
  (Alpöge's bound, named premise of arcs-bound) and `BachConstants` (the constant `A` of Bach's
  Lemma 6.3, p. 371). Bach's Lemma 6.1 (p. 370) is the theorem `bachLemma61`. For `m ≥ 1000`:
  `bachBound_of_ge_1000`; for `3 ≤ m < 1000`: `bachBound_of_lt_1000`, which uses neither premise.
* `millerTest_correct_of_tetti`: for odd `n ≥ 3`,
  `millerTest ⌊2 (log n)²⌋₊ n = true ↔ n.Prime` under the same two premises.
-/

namespace ArcsMiller

open Real

/-- `BachBound` from `TettiPrimitivi` and the constant `A` of Lemma 6.3. -/
theorem bachBound_of_tetti (h : ArcsBound.TettiPrimitivi) (hRS : BachConstants) : BachBound := by
  intro n hn3 H hH
  rcases Nat.lt_or_ge n 1000 with hlt | hge
  · exact bachBound_of_lt_1000 hn3 hlt hH
  · exact bachBound_of_ge_1000 h bachLemma61 hRS hge hH

/-- The deterministic Miller test with bound `⌊2 (log n)²⌋₊` decides primality of odd `n ≥ 3`,
under `TettiPrimitivi` and the constant `A` of Lemma 6.3. -/
theorem millerTest_correct_of_tetti (h : ArcsBound.TettiPrimitivi) (hRS : BachConstants) {n : ℕ}
    (hodd : Odd n) (hn3 : 3 ≤ n) :
    millerTest ⌊2 * Real.log n ^ 2⌋₊ n = true ↔ n.Prime :=
  millerTest_correct (bachBound_of_tetti h hRS) hodd hn3

end ArcsMiller
