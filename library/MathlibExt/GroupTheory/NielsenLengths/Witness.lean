/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.GroupTheory.NielsenLengths.Arithmetic
public import MathlibExt.GroupTheory.NielsenLengths.Matrices
public import MathlibExt.GroupTheory.NielsenLengths.Codes
public import MathlibExt.GroupTheory.NielsenLengths.Shared
import Mathlib.Tactic.Eval
meta import MathlibExt.GroupTheory.NielsenLengths.Arithmetic
meta import MathlibExt.GroupTheory.NielsenLengths.Matrices
meta import MathlibExt.GroupTheory.NielsenLengths.Codes
meta import MathlibExt.GroupTheory.NielsenLengths.Shared

/-!
# Checked sums for three distinguished labels

The interpreter supplies proposed integer totals using `eval%`. Each
equality between a proposal and the packed sum of the actual terms is
checked separately by kernel reduction. For the contraction inequalities
we use symmetry and positivity on triples, invariance under inversion and
signed basis changes on both sides, and the verified tables.
-/

@[expose] public noncomputable section

namespace MathlibExt.NielsenLengths.Evaluator.Witness

-- Check the matrices in sequence so their intermediate numerals can be released.
set_option Elab.async false
set_option maxRecDepth 65536

/-- Scaled contraction with three labels, of which none are odd. -/
def part5 :=
  Alignments.scale 8 (run (Alignments.packet .even .even .even)
    (contraction Matrices.threeEven) Shared.table)

/-- Scaled contraction with three labels, of which the first is odd. -/
def part6 :=
  Alignments.scale 8 (run (Alignments.packet .odd .even .even)
    (contraction Matrices.threeOne) Shared.table)

/-- Scaled contraction with three labels, of which the first two are odd. -/
def part7 :=
  Alignments.scale 8 (run (Alignments.packet .odd .odd .even)
    (contraction Matrices.threeTwo) Shared.table)

/-- Scaled contraction with three labels, of which 3 are odd. -/
def part8 :=
  Alignments.scale 8 (run (Alignments.packet .odd .odd .odd)
    (contraction Matrices.threeOdd) Shared.table)

/-- The combined list of scaled terms. -/
def terms := part5 ++ part6 ++ part7 ++ part8

/-- Proposed integer evaluation and absolute coefficient sum of the combined list. -/
def expected : ℤ × ℕ := eval% Packing.summary terms

set_option maxHeartbeats 8000000 in
-- Compare the contraction labels with the verified table in triangular order.
private theorem shape5 :
    (contraction Matrices.threeEven).map Prod.snd = Shared.table.map Prod.fst := by
  decide +kernel

private theorem positive5 (D : Cost) (inv : Odd.Invariant D)
    (h : Form (triples (Alignments.family D))) :
    0 ≤ value (cost D ∘ representative reference) part5 := by
  rw [part5, Alignments.scale_value]
  exact mul_nonneg (by norm_num) (nonneg inv h .even .even .even Matrices.threeEven
    Shared.table (by decide +kernel) Shared.verified shape5)

set_option maxHeartbeats 64000000 in
-- Check the first half of the largest contraction independently.
private theorem compute5_first :
    Packing.summary (part5.take 10920) = (eval% Packing.summary (part5.take 10920)) := by
  decide +kernel

set_option maxHeartbeats 64000000 in
-- Check the remaining terms without repeating the first sum.
private theorem compute5_last :
    Packing.summary (part5.drop 10920) = (eval% Packing.summary (part5.drop 10920)) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
-- Compare the contraction labels with the verified table in triangular order.
private theorem shape6 :
    (contraction Matrices.threeOne).map Prod.snd = Shared.table.map Prod.fst := by
  decide +kernel

private theorem positive6 (D : Cost) (inv : Odd.Invariant D)
    (h : Form (triples (Alignments.family D))) :
    0 ≤ value (cost D ∘ representative reference) part6 := by
  rw [part6, Alignments.scale_value]
  exact mul_nonneg (by norm_num) (nonneg inv h .odd .even .even Matrices.threeOne
    Shared.table (by decide +kernel) Shared.verified shape6)

set_option maxHeartbeats 64000000 in
-- Kernel evaluation of the integer sum and mass for this contraction.
private theorem compute6 :
    Packing.summary part6 = (eval% Packing.summary part6) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
-- Compare the contraction labels with the verified table in triangular order.
private theorem shape7 :
    (contraction Matrices.threeTwo).map Prod.snd = Shared.table.map Prod.fst := by
  decide +kernel

private theorem positive7 (D : Cost) (inv : Odd.Invariant D)
    (h : Form (triples (Alignments.family D))) :
    0 ≤ value (cost D ∘ representative reference) part7 := by
  rw [part7, Alignments.scale_value]
  exact mul_nonneg (by norm_num) (nonneg inv h .odd .odd .even Matrices.threeTwo
    Shared.table (by decide +kernel) Shared.verified shape7)

set_option maxHeartbeats 64000000 in
-- Kernel evaluation of the integer sum and mass for this contraction.
private theorem compute7 :
    Packing.summary part7 = (eval% Packing.summary part7) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
-- Compare the contraction labels with the verified table in triangular order.
private theorem shape8 :
    (contraction Matrices.threeOdd).map Prod.snd = Shared.table.map Prod.fst := by
  decide +kernel

private theorem positive8 (D : Cost) (inv : Odd.Invariant D)
    (h : Form (triples (Alignments.family D))) :
    0 ≤ value (cost D ∘ representative reference) part8 := by
  rw [part8, Alignments.scale_value]
  exact mul_nonneg (by norm_num) (nonneg inv h .odd .odd .odd Matrices.threeOdd
    Shared.table (by decide +kernel) Shared.verified shape8)

set_option maxHeartbeats 64000000 in
-- Kernel evaluation of the integer sum and mass for this contraction.
private theorem compute8 :
    Packing.summary part8 = (eval% Packing.summary part8) := by
  decide +kernel

/-- The proposed pair agrees with the packed evaluation and mass of all terms. -/
theorem computed : Packing.summary terms = expected := by
  simp only [terms, Packing.summary_append]
  rw [Packing.split_summary part5 10920 _ _ compute5_first compute5_last,
    compute6, compute7, compute8]
  decide +kernel

/-- The three-label terms have nonnegative value if the cost is invariant
under inversion and signed basis changes on both sides and its triple kernel
is symmetric and nonnegative on finite integer combinations. -/
theorem lower (D : Cost) (inv : Odd.Invariant D) (h : Form (triples (Alignments.family D))) :
    0 ≤ value (cost D ∘ representative reference) terms := by
  let f := cost D ∘ representative reference
  have plus (a b : List (ℤ × ℕ)) : value f (a ++ b) = value f a + value f b := by
    simp [value]
  change _ ≤ value f terms
  simp only [terms, plus]
  refine le_add_of_le_of_nonneg ?_ (positive8 D inv h)
  refine le_add_of_le_of_nonneg ?_ (positive7 D inv h)
  refine le_add_of_le_of_nonneg ?_ (positive6 D inv h)
  exact positive5 D inv h

end MathlibExt.NielsenLengths.Evaluator.Witness
