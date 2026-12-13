/-
Copyright (c) 2026 Antonio Mennillo.
SPDX-License-Identifier: AGPL-3.0-or-later
-/
import ArcsMiller

/-! Numerical runs with `#eval`. These are computations, not proofs: nothing here is checked
by the kernel. Run with `lake env lean Eval.lean`.

The bound used is `millerBound n = (Nat.log 2 n + 1) ^ 2`, which is computable and satisfies
`⌊2 (log n)²⌋₊ ≤ millerBound n` (`floor_le_millerBound`). The second sweep uses the bound
`⌊2 (log n)²⌋₊` computed in floating point, `floatBound`, which is not covered by any theorem. -/

open ArcsMiller

/-- `⌊2 (log n)²⌋₊` in `Float` arithmetic; for the numerical sweep only. -/
def floatBound (n : ℕ) : ℕ := (2 * (Float.log n.toFloat) ^ 2).floor.toUInt64.toNat

/-- The least strong witness for `n` in `[2, n - 1]`, if any (scans up to `lim`). -/
def leastWitness (n lim : ℕ) : Option ℕ :=
  (List.range' 2 (min lim (n - 1) - 1)).find? fun a => decide (strongWitness n a)

def timed (label : String) (f : Unit → String) : IO Unit := do
  let t0 ← IO.monoNanosNow
  let r := f ()
  IO.println s!"{label}: {r}"
  let t1 ← IO.monoNanosNow
  IO.println s!"  time: {(t1 - t0).toFloat / 1.0e6} ms"

#eval timed "2^61-1  millerTest (millerBound n) n" fun _ =>
  let n := 2 ^ 61 - 1; s!"{millerTest (millerBound n) n} (bound {millerBound n})"
#eval timed "2^89-1  millerTest (millerBound n) n" fun _ =>
  let n := 2 ^ 89 - 1; s!"{millerTest (millerBound n) n} (bound {millerBound n})"
#eval timed "561     millerTest (millerBound n) n" fun _ =>
  let n := 561; s!"{millerTest (millerBound n) n}, least witness {leastWitness n n}"
#eval timed "1105    millerTest (millerBound n) n" fun _ =>
  let n := 1105; s!"{millerTest (millerBound n) n}, least witness {leastWitness n n}"
#eval timed "3215031751 millerTest (millerBound n) n" fun _ =>
  let n := 3215031751
  s!"{millerTest (millerBound n) n}, bases 2,3,5,7 witnesses: \
    {[2, 3, 5, 7].map fun a => decide (strongWitness n a)}, least witness {leastWitness n 100}"

/-- Odd `n` in `[3, N]` where the test with bound `bd n` disagrees with `Nat.Prime`. -/
def disagreements (bd : ℕ → ℕ) (N : ℕ) : List ℕ :=
  ((List.range' 3 (N - 2)).filter (· % 2 == 1)).filter fun n =>
    millerTest (bd n) n != decide n.Prime

#eval timed "sweep odd n ≤ 10^5, bound millerBound, disagreements" fun _ =>
  toString (disagreements millerBound 100000)
#eval timed "sweep odd n ≤ 10^5, bound floatBound,  disagreements" fun _ =>
  toString (disagreements floatBound 100000)
