/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.GroupTheory.NielsenLengths.Arithmetic
public import MathlibExt.GroupTheory.NielsenLengths.Matrices
public import MathlibExt.GroupTheory.NielsenLengths.Extra
public import MathlibExt.GroupTheory.NielsenLengths.Even
public import MathlibExt.GroupTheory.NielsenLengths.Pairs
import Mathlib.Tactic.Eval
meta import MathlibExt.GroupTheory.NielsenLengths.Arithmetic
meta import MathlibExt.GroupTheory.NielsenLengths.Matrices
meta import MathlibExt.GroupTheory.NielsenLengths.Extra
meta import MathlibExt.GroupTheory.NielsenLengths.Even
meta import MathlibExt.GroupTheory.NielsenLengths.Pairs

/-!
# Checked sums for one and two distinguished labels

The interpreter supplies proposed integer totals using `eval%`. Each
equality between a proposal and the packed sum of the actual terms is
checked separately by kernel reduction. For the contraction inequalities
we use symmetry and positivity on triples, invariance under inversion and
signed basis changes on both sides, and the verified tables. The lower
bound also uses the two star equations, the disjoint suffix identity,
and unit cost of the initial move.
-/

@[expose] public noncomputable section

namespace MathlibExt.NielsenLengths.Evaluator.Verified

-- Check the matrices in sequence so their intermediate numerals can be released.
set_option Elab.async false
set_option maxRecDepth 65536

/-- The reduced odd contraction together with the supplementary equations. -/
def part1 := reduced Extra.terms Extra.hints

/-- Scaled contraction with one label, of which none are odd. -/
def part0 :=
  Alignments.scale 2 (run (Alignments.packet .even .fresh .fresh)
    (contraction Matrices.oneEven) Even.table)

/-- Scaled contraction with two labels, of which none are odd. -/
def part2 :=
  Alignments.scale 4 (run (Alignments.packet .even .even .fresh)
    (contraction Matrices.twoEven) Pairs.table)

/-- Scaled contraction with two labels, of which the first is odd. -/
def part3 :=
  Alignments.scale 4 (run (Alignments.packet .odd .even .fresh)
    (contraction Matrices.twoMixed) Pairs.table)

/-- Scaled contraction with two labels, of which 2 are odd. -/
def part4 :=
  Alignments.scale 4 (run (Alignments.packet .odd .odd .fresh)
    (contraction Matrices.twoOdd) Pairs.table)

/-- The combined list of scaled terms. -/
def terms := part1 ++ part0 ++ part2 ++ part3 ++ part4

/-- Proposed integer evaluation and absolute coefficient sum of the combined list. -/
def expected : ℤ × ℕ := eval% Packing.summary terms

set_option maxHeartbeats 64000000 in
-- Kernel evaluation of the integer sum and mass for this contraction.
private theorem compute1 :
    Packing.summary part1 = (eval% Packing.summary part1) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
-- Compare the contraction labels with the verified table in triangular order.
private theorem shape0 :
    (contraction Matrices.oneEven).map Prod.snd = Even.table.map Prod.fst := by
  decide +kernel

private theorem positive0 (D : Cost) (inv : Odd.Invariant D)
    (h : Form (triples (Alignments.family D))) :
    0 ≤ value (cost D ∘ representative reference) part0 := by
  rw [part0, Alignments.scale_value]
  exact mul_nonneg (by norm_num) (nonneg inv h .even .fresh .fresh Matrices.oneEven
    Even.table (by decide +kernel) Even.verified shape0)

set_option maxHeartbeats 64000000 in
-- Kernel evaluation of the integer sum and mass for this contraction.
private theorem compute0 :
    Packing.summary part0 = (eval% Packing.summary part0) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
-- Compare the contraction labels with the verified table in triangular order.
private theorem shape2 :
    (contraction Matrices.twoEven).map Prod.snd = Pairs.table.map Prod.fst := by
  decide +kernel

private theorem positive2 (D : Cost) (inv : Odd.Invariant D)
    (h : Form (triples (Alignments.family D))) :
    0 ≤ value (cost D ∘ representative reference) part2 := by
  rw [part2, Alignments.scale_value]
  exact mul_nonneg (by norm_num) (nonneg inv h .even .even .fresh Matrices.twoEven
    Pairs.table (by decide +kernel) Pairs.verified shape2)

set_option maxHeartbeats 64000000 in
-- Kernel evaluation of the integer sum and mass for this contraction.
private theorem compute2 :
    Packing.summary part2 = (eval% Packing.summary part2) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
-- Compare the contraction labels with the verified table in triangular order.
private theorem shape3 :
    (contraction Matrices.twoMixed).map Prod.snd = Pairs.table.map Prod.fst := by
  decide +kernel

private theorem positive3 (D : Cost) (inv : Odd.Invariant D)
    (h : Form (triples (Alignments.family D))) :
    0 ≤ value (cost D ∘ representative reference) part3 := by
  rw [part3, Alignments.scale_value]
  exact mul_nonneg (by norm_num) (nonneg inv h .odd .even .fresh Matrices.twoMixed
    Pairs.table (by decide +kernel) Pairs.verified shape3)

set_option maxHeartbeats 64000000 in
-- Kernel evaluation of the integer sum and mass for this contraction.
private theorem compute3 :
    Packing.summary part3 = (eval% Packing.summary part3) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
-- Compare the contraction labels with the verified table in triangular order.
private theorem shape4 :
    (contraction Matrices.twoOdd).map Prod.snd = Pairs.table.map Prod.fst := by
  decide +kernel

private theorem positive4 (D : Cost) (inv : Odd.Invariant D)
    (h : Form (triples (Alignments.family D))) :
    0 ≤ value (cost D ∘ representative reference) part4 := by
  rw [part4, Alignments.scale_value]
  exact mul_nonneg (by norm_num) (nonneg inv h .odd .odd .fresh Matrices.twoOdd
    Pairs.table (by decide +kernel) Pairs.verified shape4)

set_option maxHeartbeats 64000000 in
-- Kernel evaluation of the integer sum and mass for this contraction.
private theorem compute4 :
    Packing.summary part4 = (eval% Packing.summary part4) := by
  decide +kernel

/-- The proposed pair agrees with the packed evaluation and mass of all terms. -/
theorem computed : Packing.summary terms = expected := by
  simp only [terms, Packing.summary_append]
  rw [compute1, compute0, compute2, compute3, compute4]
  decide +kernel

/-- The one- and two-label terms, including the supplementary equations,
have value at least four times ten to the eighteenth if the cost is invariant
under inversion and signed basis changes on both sides, satisfies both star
equations and the disjoint suffix identity, and gives the initial move cost one.
The triple kernel must be symmetric and nonnegative on finite integer combinations. -/
theorem lower (D : Cost) (inv : Odd.Invariant D) (h : Form (triples (Alignments.family D)))
    (eq : Sequence.Equations D) (one : cost D [initial] = 1) :
    4000000000000000000 ≤ value (cost D ∘ representative reference) terms := by
  let f := cost D ∘ representative reference
  have plus (a b : List (ℤ × ℕ)) : value f (a ++ b) = value f a + value f b := by
    simp [value]
  change _ ≤ value f terms
  simp only [terms, plus]
  refine le_add_of_le_of_nonneg ?_ (positive4 D inv h)
  refine le_add_of_le_of_nonneg ?_ (positive3 D inv h)
  refine le_add_of_le_of_nonneg ?_ (positive2 D inv h)
  refine le_add_of_le_of_nonneg ?_ (positive0 D inv h)
  exact Extra.lower D inv h eq one

end MathlibExt.NielsenLengths.Evaluator.Verified
