/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Percolation.CycleLargestComponents
import Mathlib.Tactic.NormNum

/-! # Largest-component histograms on every configuration of three cycles -/

open MathlibExt.Probability.Percolation.CycleLargestComponents unitInterval

namespace MathlibExtTest.Probability.Percolation.CycleLargestComponents

-- Each bit is one full bond configuration. Start with the actual retained neighbors,
-- then close the adjacency relation under paths through each possible internal vertex.
-- This census does not infer component sizes from cut gaps or from the CDF formula.
private def full (n : ℕ) := (1 <<< (2 ^ n)) - 1

private def retainedBits (n v : ℕ) :=
  let h := 2 ^ v
  full n / ((1 <<< h) + 1)

private def initial (n a b : ℕ) :=
  if a = b then full n else if (a + 1) % n = b then retainedBits n b
  else if (b + 1) % n = a then retainedBits n a else 0

private def addBit (v : ℕ) : List ℕ → List ℕ
  | [] => [v]
  | w :: ws => (v ^^^ w) :: (if v &&& w = 0 then ws else addBit (v &&& w) ws)

private def level (n j : ℕ) (bits : List ℕ) :=
  if j ≥ 2 ^ bits.length then 0 else bits.zipIdx.foldl (fun s (v, i) ↦
    s &&& (if j.testBit i then v else full n ^^^ v)) (full n)

-- Add neighboring equal-width fields to count up to 4096 configuration bits.
private def pop (w : ℕ) := (List.range 12).foldl (fun v i ↦
  let h := 2 ^ i
  let low := ((1 <<< 4096) - 1) / ((1 <<< h) + 1)
  (v &&& low) + ((v >>> h) &&& low)) w

private def hist (n : ℕ) := Id.run do
  let labels := List.range n
  let mut reach := labels.map (fun a ↦ labels.map (initial n a))
  for i in labels do
    let via := reach[i]!
    reach := reach.map (fun row ↦ row.zipWith (fun x y ↦ x ||| (row[i]! &&& y)) via)
  let sizes := reach.map (fun row ↦ row.foldr addBit [])
  let attained (j : ℕ) := sizes.foldl (fun s bits ↦ s ||| level n j bits) 0
  let mut larger := 0
  let mut counts := []
  for j in labels.reverse do
    let here := attained (j + 1)
    counts := pop (here &&& (full n ^^^ larger)) :: counts
    larger := larger ||| here
  return counts

example : hist 7 = [1, 28, 42, 28, 14, 7, 8] := by decide +kernel

example : hist 8 = [1, 46, 84, 60, 32, 16, 8, 9] := by decide +kernel

example : hist 12 = [1, 321, 1177, 1132, 702, 378, 192, 96, 48, 24, 12, 13] := by decide +kernel

-- Two antipodal cuts give two components of four vertices, not two gaps of three.
private def antipodal (i : Fin 8) := decide (i.val = 0 ∨ i.val = 4)

example : largest antipodal = 4 := by
  have upper : largest antipodal ≤ 4 := (largest_le_iff (by decide) (by decide) _).mpr
    (by decide +kernel)
  have lower : ¬largest antipodal ≤ 3 := by
    rw [largest_le_iff (by decide) (by decide)]
    decide +kernel
  omega

private noncomputable def third : I := ⟨1 / 3, by constructor <;> norm_num⟩

example : cdf 12 4 third = 148913 / 531441 := by
  rw [exact_cdf (by decide : 3 ≤ 12) (by decide : 4 < 12)]
  norm_num [third, Finset.sum_range_succ, Nat.choose]

example : cdf 12 6 third = 340721 / 531441 := by
  rw [upper_half (by decide : 3 ≤ 12) (by decide : 6 < 12) (by decide)]
  norm_num [third]

-- At the full threshold, even the uncut cycle is counted. One step below it, both the
-- uncut cycle and the eight possible single cuts are excluded when p = 1/2.
example (p : I) : cdf 8 8 p = 1 := by
  classical
  have all : {b : Fin 8 → Bool | largest b ≤ 8} = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro b
    change largest b ≤ 8
    unfold largest
    apply Finset.sup_le
    intro a _
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 8)
  unfold cdf
  rw [all]
  simp

private noncomputable def halfCut : I := ⟨1 / 2, by constructor <;> norm_num⟩
example : cdf 8 7 halfCut = 247 / 256 := by
  rw [upper_half (by decide : 3 ≤ 8) (by decide : 7 < 8) (by decide)]
  norm_num [halfCut]

end MathlibExtTest.Probability.Percolation.CycleLargestComponents
