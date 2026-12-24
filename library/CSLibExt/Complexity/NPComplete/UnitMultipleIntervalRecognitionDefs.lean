/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BalancedTwoIntervalGraphRecognitionDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitMultipleIntervalRecognition

/-!
# Unit multiple interval recognition: definitions
-/

/-- An instance: vertex count `n` (vertices `0, …, n - 1`) and edge list. -/
abbrev UnitMultipleIntervalRecognitionInstance :=
  BalancedTwoIntervalGraphRecognition.BalancedTwoIntervalGraphRecognitionInstance

/-- The graph of the instance as a `SimpleGraph (Fin n)`. -/
def Graph (i : UnitMultipleIntervalRecognitionInstance) : SimpleGraph (Fin i.1) :=
  BalancedTwoIntervalGraphRecognition.Graph i

/-- Well-formedness of an instance: the edge list describes a simple graph on `0, …, n - 1` (no
duplicate edges in either orientation, no self-loops, endpoints in range). -/
def WellFormed (i : UnitMultipleIntervalRecognitionInstance) : Prop :=
  BalancedTwoIntervalGraphRecognition.WellFormed i

/-- `H` is a unit `d`-interval graph: each vertex `v` is assigned `d` pairwise disjoint closed
unit intervals `[l v j, l v j + 1]` (`j : Fin d`), and two distinct vertices are adjacent in `H`
exactly when the unions of their intervals intersect. -/
def IsUnitMultipleIntervalGraph (d : ℕ) {n : ℕ} (H : SimpleGraph (Fin n)) : Prop :=
  ∃ l : Fin n → Fin d → ℝ,
    (∀ v j j', j ≠ j' →
      Disjoint (Set.Icc (l v j) (l v j + 1)) (Set.Icc (l v j') (l v j' + 1))) ∧
    ∀ u v, u ≠ v →
      (H.Adj u v ↔
        ((⋃ j, Set.Icc (l u j) (l u j + 1)) ∩ (⋃ j, Set.Icc (l v j) (l v j + 1))).Nonempty)

/-- The graph of the instance is a unit `d`-interval graph. -/
def UnitMultipleIntervalRecognitionFeasible (d : ℕ)
    (i : UnitMultipleIntervalRecognitionInstance) : Prop :=
  IsUnitMultipleIntervalGraph d (Graph i)

open Classical in
/-- UNIT d-INTERVAL GRAPH RECOGNITION, for the fixed `d`, as a decision problem over
bitstrings. -/
noncomputable def unitMultipleIntervalRecognitionDec (d : ℕ) :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := UnitMultipleIntervalRecognitionInstance) x with
  | some i => decide (WellFormed i ∧ UnitMultipleIntervalRecognitionFeasible d i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.UnitMultipleIntervalRecognition
