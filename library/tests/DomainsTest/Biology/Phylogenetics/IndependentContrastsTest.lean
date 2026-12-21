/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.IndependentContrasts
import Mathlib.Tactic.NormNum

/-!
# Tests for Brownian motion on a tree and Felsenstein's independent contrasts

* A caterpillar with three leaves has two internal nodes, and every tree has one more leaf than
  internal nodes, so the contrasts are one fewer than the leaves.
* On the cherry with branches of lengths $1$ and $3$, the branch above it is lengthened by
  $1 \cdot 3 / (1 + 3) = 3/4$, the estimate at the root is $(3 x_1 + 1 x_2) / (1 + 3)$, and the
  only contrast is $(x_1 - x_2) / \sqrt{1 + 3}$.
* On a single leaf, the centered law of the leaf values is the point mass at $0$.
* Non-vacuity: the cherry satisfies the positive-length hypothesis of the wanted statement.
-/

namespace DomainsTest.Biology.Phylogenetics.IndependentContrasts

open Cslib.Bioinformatics.Phylogenetics (BranchLengthTree)
open Domains.Biology.Phylogenetics.IndependentContrasts
open MeasureTheory

/-- The cherry: two leaves on branches of lengths $1$ and $3$. -/
private noncomputable def cherry : BranchLengthTree Unit :=
  .node 1 (.leaf ()) 3 (.leaf ())

/-- The caterpillar: the cherry and a third leaf, on branches of length $1$. -/
private noncomputable def caterpillar : BranchLengthTree Unit :=
  .node 1 cherry 1 (.leaf ())

example : leafCount caterpillar = 3 := rfl

example : internalCount caterpillar = 2 := rfl

/-- Every rooted binary tree has one more leaf than internal nodes. -/
theorem leafCount_eq_internalCount_add_one {Lf : Type*} (T : BranchLengthTree Lf) :
    leafCount T = internalCount T + 1 := by
  induction T with
  | leaf _ => rfl
  | node _ l _ r ihl ihr =>
    show leafCount l + leafCount r = internalCount l + internalCount r + 1 + 1
    omega

example : extraLength cherry = 3 / 4 := by
  norm_num [cherry, extraLength]

example (x : Fin 2 → ℝ) :
    rootEstimate cherry x = ((3 + 0) * x 0 + (1 + 0) * x 1) / (1 + 0 + (3 + 0)) :=
  rfl

example (x : Fin 2 → ℝ) :
    contrasts cherry x (Fin.natAdd 0 (0 : Fin 1)) =
      (x 0 - x 1) / Real.sqrt (1 + 0 + (3 + 0)) :=
  Fin.append_right _ _ _

example (σ2 : NNReal) :
    centeredLeafLaw σ2 (.leaf () : BranchLengthTree Unit) = Measure.dirac 0 :=
  rfl

example : cherry.LengthsPos := by
  norm_num [cherry, Cslib.Bioinformatics.Phylogenetics.BranchLengthTree.LengthsPos]

end DomainsTest.Biology.Phylogenetics.IndependentContrasts
