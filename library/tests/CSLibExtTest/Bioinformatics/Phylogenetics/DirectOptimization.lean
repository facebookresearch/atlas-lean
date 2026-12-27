/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.DirectOptimization
public import Mathlib.Data.Fintype.Option
import all CSLibExt.Bioinformatics.Phylogenetics.DirectOptimization

/-!
# Tests for direct optimization on trees

Over the alphabet `Bool` (`true` for `A`, `false` for `C`) with the unit distance on letters
and the indel symbol: edit distances, set distances, median sets, containment, the three-leaf
tree `((A, C), AC)` with its direct-optimization RAG `{indel, A}{C}` and cost `2`, a labelling
that agrees with the leaves and has that cost, the feasibility theorem on this tree, a labelling
that does not agree with the leaves, and an alignment that is not optimal, whose median contains
`AA`, at edit distance `1` from `A`.
-/

public section

namespace CSLibExtTest.Bioinformatics.Phylogenetics.DirectOptimization

open Cslib.Algorithms.Lean Cslib.Bioinformatics.Phylogenetics.DirectOptimization
open Cslib.Bioinformatics.Clustering.OptimalLeafOrdering (Dendrogram)

/-- The unit distance on letters and the indel symbol, a pseudometric: `0` on equal arguments,
`1` otherwise. -/
def unitDist : PseudoMetric (Option Bool) ℕ where
  toFun x y := if x = y then 0 else 1
  refl' := by decide
  symm' := by decide
  triangle' := by decide

/-! ### Edit distances, set distances and medians -/

example : seqDist unitDist [true, false] [true] = 1 := by decide
example : seqDist unitDist [true] [false] = 1 := by decide
example : seqDist unitDist [] [true, false] = 2 := by decide
example : seqDist unitDist [true, false] [false, true] = 2 := by decide

example : setDist unitDist {some true, none} {some false} = 1 := by decide
example : setDist unitDist {some true, none} {none} = 0 := by decide
example : medianSet unitDist {some true} {some false} = {some true, some false} := by decide
example : medianSet unitDist {some true, some false} {some true} = {some true} := by decide

example : Contains [{some true}, {none, some false}] [true] :=
  ⟨[some true, none], .cons (by decide) (.cons (by decide) .nil), rfl⟩
example : Contains [{some true}, {none, some false}] [true, false] :=
  ⟨[some true, some false], .cons (by decide) (.cons (by decide) .nil), rfl⟩

/-- The choices `A, indel` and `indel, A` of the RAG `{A, indel}{A, indel}` give the same
sequence `A`. -/
example : [some true, none].reduceOption = [none, some true].reduceOption := rfl

example : ragDist unitDist [{some true, some false}] [{some true}, {some false}] = 1 := by decide

/-! ### Direct optimization on the tree `((A, C), AC)` -/

/-- The three-leaf tree `((A, C), AC)`. -/
def exampleTree : Dendrogram (List Bool) :=
  .node (.node (.leaf [true]) (.leaf [false])) (.leaf [true, false])

example : (directOpt unitDist exampleTree).1 = [{none, some true}, {some false}] := by decide
example : (directOpt unitDist exampleTree).2 = 2 := by decide

/-- A labelling of `((A, C), AC)`, by paths from the root: `AC` at the root, `A` at the other
internal vertex, and the leaf sequences at the leaves. -/
def exampleLabelling : List Bool → List Bool
  | [] => [true, false]
  | [false] => [true]
  | [false, false] => [true]
  | [false, true] => [false]
  | _ => [true, false]

example : Agrees exampleTree exampleLabelling := ⟨⟨rfl, rfl⟩, rfl⟩
example : labellingCost unitDist exampleTree exampleLabelling =
    (directOpt unitDist exampleTree).2 := by
  decide

example : ∃ χ : List Bool → List Bool, Agrees exampleTree χ ∧
    labellingCost unitDist exampleTree χ = 2 := by
  obtain ⟨χ, h1, h2⟩ := exists_agrees_labellingCost_eq_directOpt unitDist exampleTree
  exact ⟨χ, h1, by rw [h2]; decide⟩

/-- The labelling with `A` everywhere does not agree with the leaf sequences of
`((A, C), AC)`. -/
example : ¬ Agrees exampleTree (fun _ => [true]) := by
  simp [exampleTree]

/-! ### An alignment that is not optimal -/

/-- The alignment of the RAGs `{A}` and `{A}` that deletes `{A}` and then inserts `{A}`. -/
def detour : Alignment (Finset (Option Bool)) :=
  [(some {some true}, none), (none, some {some true})]

example : IsAlignment detour [{some true}] [{some true}] := by
  refine ⟨by decide, rfl, rfl⟩

/-- The detour costs `2`, while the RAG edit distance of `{A}` and `{A}` is `0`. -/
example : alignmentCost (ragSubCost unitDist) (ragIndelCost unitDist) detour = 2 ∧
    ragDist unitDist [{some true}] [{some true}] = 0 := by
  decide

/-- The median of the detour's rows is `{A, indel}{indel, A}`. -/
theorem medianRAG_detour :
    medianRAG unitDist (alignedRows detour).1 (alignedRows detour).2 =
      [{some true, none}, {none, some true}] := by
  decide

/-- The median of the detour's rows contains `AA`, which is at edit distance `1` from `A`. -/
example : Contains (medianRAG unitDist (alignedRows detour).1 (alignedRows detour).2)
      [true, true] ∧
    seqDist unitDist [true, true] [true] = 1 := by
  rw [medianRAG_detour]
  exact ⟨⟨[some true, some true], .cons (by decide) (.cons (by decide) .nil), rfl⟩, by decide⟩

end CSLibExtTest.Bioinformatics.Phylogenetics.DirectOptimization
