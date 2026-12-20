/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RandomMappingOneEdgeCycleStability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Coupled mapping censuses on four, five and six labels -/

open Function MathlibExt.Probability.RandomMappingOneEdgeCycleStability

namespace MathlibExtTest.Probability.RandomMappingOneEdgeCycleStability

private def full (n : ℕ) := (1 <<< (n ^ (n - 1))) - 1

-- Each bit represents one cut table. The digits of its index in base n specify the
-- targets at labels 1,...,n-1. Give zero a separately chosen target in each snapshot.
private def edge (n target i j : ℕ) :=
  if i = 0 then (if j = target then full n else 0) else
    let h := n ^ (i - 1)
    ((full n / ((1 <<< (n * h)) - 1)) * ((1 <<< h) - 1)) <<< (j * h)

-- Propagate the whole vertex set through n actual mapping steps. At every step the
-- j-th word records which tables still have label j in the image of the iterate.
private def cyclicBits (n t : ℕ) := Id.run do
  let labels := List.range n
  let mut cols := List.replicate n (full n)
  for _ in labels do
    cols := labels.map (fun j ↦ cols.zipIdx.foldl (fun w (v, i) ↦ w ||| (v &&& edge n t i j)) 0)
  return cols

private def pop (x : ℕ) := (List.range 13).foldl (fun s j ↦
  let h := 2 ^ j
  let low := ((1 <<< 8192) - 1) / ((1 <<< h) + 1)
  (s &&& low) + ((s >>> h) &&& low)) x

private def addBit (v : ℕ) : List ℕ → List ℕ
  | [] => [v]
  | w :: ws => (v ^^^ w) :: addBit (v &&& w) ws

private def diff (a b : List ℕ) := (a.zip b).foldl (fun s (u, v) ↦ s ||| (u ^^^ v)) 0

private def census (n : ℕ) := Id.run do
  let states := (List.range n).map (fun t ↦
    let p := cyclicBits n t
    (p, p.foldr addBit []))
  let mut neither := 0
  let mut newOnly := 0
  let mut oldOnly := 0
  let mut both := 0
  let mut changed := 0
  let mut equalSize := 0
  for (a, c) in states do
    for (b, d) in states do
      let u := a.head!
      let v := b.head!
      neither := neither + pop (full n ^^^ (u ||| v))
      newOnly := newOnly + pop ((full n ^^^ u) &&& v)
      oldOnly := oldOnly + pop (u &&& (full n ^^^ v))
      both := both + pop (u &&& v)
      let delta := diff a b
      changed := changed + pop delta
      equalSize := equalSize + pop (delta &&& (full n ^^^ diff c d))
  return [neither, newOnly, oldOnly, both, changed, equalSize]

example : census 4 = [300, 156, 156, 412, 582, 30] := by decide +kernel

example : census 5 = [5420, 2360, 2360, 5485, 8636, 468] := by decide +kernel

example : census 6 = [109080, 41400, 41400, 88056, 149280, 8160] := by decide +kernel

-- Starting with {0}, take preimages under the cut table with 0 fixed. After n steps
-- each column records precisely those tables in which its vertex reaches the origin.
private def basinHist (n : ℕ) := Id.run do
  let labels := List.range n
  let mut inB := labels.map (fun i ↦ if i = 0 then full n else 0)
  for _ in labels do
    inB := labels.map (fun i ↦ inB.zipIdx.foldl (fun s (v, j) ↦ s ||| (edge n 0 i j &&& v)) 0)
  let counter := inB.foldr addBit []
  return labels.map (fun j ↦ pop (counter.zipIdx.foldl (fun s (v, i) ↦
    s &&& (if (j + 1).testBit i then v else (full n ^^^ v))) (full n)))

example : basinHist 4 = [27, 12, 9, 16] := by decide +kernel

example : basinHist 5 = [256, 108, 72, 64, 125] := by decide +kernel

example : basinHist 6 = [3125, 1280, 810, 640, 625, 1296] := by decide +kernel

-- Separately apply the public finite formulas to the actual five-label probabilities.
private lemma old_five : cycleProb (0 : Fin 5) = 7845 / 15625 := by
  change coupled _ = _
  rw [marked_law (0 : Fin 5) (fun _ ↦ 1)]
  norm_num [Finset.sum_range_succ, Nat.choose]

example : bothProb (0 : Fin 5) = 5485 / 15625 ∧ changeProb (0 : Fin 5) = 8636 / 15625 := by
  obtain ⟨a, b⟩ := coupled_identities (0 : Fin 5)
  rw [old_five] at a b
  constructor <;> linarith

-- There is one empty endofunction but no target draw. At size one the same target
-- is drawn with certainty, so a constant-one coupled statistic does have mass one.
example : coupled (n := 0) (fun _ _ ↦ (1 : ℝ)) = 0 ∧
    coupled (n := 1) (fun _ _ ↦ (1 : ℝ)) = 1 := by
  simp [coupled]

end MathlibExtTest.Probability.RandomMappingOneEdgeCycleStability
