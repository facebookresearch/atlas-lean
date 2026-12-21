/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RandomMappingTranspositionSymmetries
import Mathlib.Tactic.NormNum

/-! # Transposition census for four, five and six labels -/

open MathlibExt.Probability.RandomMappingTranspositionSymmetries

namespace MathlibExtTest.Probability.RandomMappingTranspositionSymmetries

-- Bit w represents the endofunction whose base-n digits are its table entries. The
-- first block in each period has digit zero; shifting it selects the specified value.
private def allBits (n : ℕ) := (1 <<< n ^ n) - 1

private def imageBits (n x y : ℕ) :=
  let h := n ^ x
  ((allBits n / ((1 <<< (n * h)) - 1)) * ((1 <<< h) - 1)) <<< (y * h)

private def exchange (a b z : ℕ) := if z = a then b else if z = b then a else z

-- Enforce f(τz)=τ(f(z)) for every input z. This computation does not use the
-- loop/two-cycle classification or the moment formulas.
private def symmetryBits (n a b : ℕ) := (List.range n).foldl (fun s z ↦
  let row := (List.range n).foldl (fun u y ↦
    u ||| (imageBits n z y &&& imageBits n (exchange a b z) (exchange a b y))) 0
  s &&& row) (allBits n)

private def leafBits (n a : ℕ) := (List.range n).foldl (fun s z ↦
  s &&& (allBits n ^^^ imageBits n z a)) (allBits n)

private def siblingBits (n a b : ℕ) :=
  (leafBits n a &&& leafBits n b) &&& (List.range n).foldl (fun s z ↦
    s ||| (imageBits n a z &&& imageBits n b z)) 0

private def addOne (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => (x ^^^ y) :: (if x &&& y = 0 then ys else addOne (x &&& y) ys)

private def level (n : ℕ) (planes : List ℕ) (j : ℕ) :=
  if j ≥ 2 ^ planes.length then 0 else planes.zipIdx.foldl (fun s (x, i) ↦
    s &&& (if j.testBit i then x else allBits n ^^^ x)) (allBits n)

-- Population count of up to 2^16 code bits by repeated blockwise addition.
private def pop (x : ℕ) := (List.range 16).foldl (fun s j ↦
  let h := 2 ^ j
  let low := ((1 <<< 65536) - 1) / ((1 <<< h) + 1)
  (s &&& low) + ((s >>> h) &&& low)) x

private def census (n : ℕ) := Id.run do
  let mut t := []
  let mut c := []
  let mut d := []
  for a in List.range n do
    for b in List.range a do
      let sym := symmetryBits n a b
      let leaf := siblingBits n a b
      t := addOne sym t
      c := addOne leaf c
      d := addOne (sym &&& (allBits n ^^^ leaf)) d
  let hist (v : List ℕ) := (List.range (n.choose 2 + 1)).map (fun j ↦ pop (level n v j))
  return (hist t, hist c, hist d)

set_option maxHeartbeats 4000000 in
example : census 4 = ([182, 60, 9, 4, 0, 0, 1], [216, 36, 0, 4, 0, 0, 0],
    [222, 24, 9, 0, 0, 0, 1]) := by decide +kernel

set_option maxHeartbeats 4000000 in
example : census 5 = ([2074, 880, 75, 80, 10, 0, 5, 0, 0, 0, 1],
    [2460, 600, 0, 60, 0, 0, 5, 0, 0, 0, 0], [2679, 400, 15, 20, 10, 0, 0, 0, 0, 0, 1]) := by
  decide +kernel

set_option maxHeartbeats 12000000 in
example : census 6 = ([29284, 14100, 1530, 1420, 180, 0, 120, 15, 0, 0, 6, 0, 0, 0, 0, 1],
    [34560, 10440, 360, 1200, 0, 0, 90, 0, 0, 0, 6, 0, 0, 0, 0, 0],
    [40300, 5640, 270, 400, 0, 0, 30, 15, 0, 0, 0, 0, 0, 0, 0, 1]) := by decide +kernel

-- In this five-label table 1 and 2 are sibling leaves and 3,4 form a bare two-cycle.
private def table : Fin 5 → Fin 5 := ![0, 0, 0, 4, 3]

example : (transpositions table, siblings table, bareLoops table, bareTwos table, residual table) =
    (2, 1, 0, 1, 1) := by decide +kernel

example : average 5 (fun f ↦ (siblings f : ℝ)) = 810 / 3125 ∧
    average 5 (fun f ↦ (residual f : ℝ)) = 540 / 3125 := by
  rw [(means 5 (by decide)).1, (means 5 (by decide)).2]
  norm_num [Nat.choose]

example : average 5 (fun f ↦ (siblings f : ℝ) * residual f) = 60 / 3125 := by
  rw [marked_sibling_mean, (means 5 (by decide)).2, (means 3 (by decide)).1]
  norm_num [Nat.choose]

example : average 6 (fun f ↦ (siblings f : ℝ) ^ 2) = (15360 + 11160) / 46656 := by
  rw [sibling_second (by decide), (means 6 (by decide)).1]
  norm_num [Nat.choose]

-- One marked loop and one marked two-cycle leave two freely mapping labels.
example : average 5 (fun f ↦ ((bareLoops f).descFactorial 1 : ℝ) * (bareTwos f).descFactorial 1) =
    120 / 3125 := by
  rw [bare_factorial_moments]
  norm_num [Nat.descFactorial_succ]

-- At n=2 both exceptional internal maps have an empty complement. A loop and a
-- two-cycle cannot both be marked on those two labels (one label short).
example : average 2 (fun f ↦ (residual f : ℝ)) = 1 / 2 ∧
    average 2 (fun f ↦ ((bareLoops f).descFactorial 1 : ℝ) * (bareTwos f).descFactorial 1) = 0 := by
  rw [(means 2 (by decide)).2, bare_factorial_moments]
  norm_num [Nat.choose, Nat.descFactorial_succ]

end MathlibExtTest.Probability.RandomMappingTranspositionSymmetries
