/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CliqueGraphRecognitionDefs

namespace MetaMathlibExt.Complexity.NPComplete.CliqueGraphRecognition

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : CliqueGraphRecognitionInstance) :
    cliqueGraphRecognitionDec (bitEncode i) = true ↔
      WellFormed i ∧ CliqueGraphRecognitionFeasible i := by
  simp [cliqueGraphRecognitionDec, bitDecode_bitEncode]

/-- On one vertex the whole vertex set is the only maximal clique. -/
private theorem univ_maximal (H : SimpleGraph (Fin 1)) : Maximal H.IsClique Set.univ :=
  ⟨Set.subsingleton_of_subsingleton.pairwise _, fun t _ _ => Set.subset_univ t⟩

/-- The clique graph of any graph on one vertex has the one vertex `Set.univ`. -/
private def single (H : SimpleGraph (Fin 1)) :
    Fin 1 ≃ {s : Set (Fin 1) // Maximal H.IsClique s} where
  toFun _ := ⟨Set.univ, univ_maximal H⟩
  invFun _ := 0
  left_inv _ := Subsingleton.elim _ _
  right_inv := fun ⟨s, hs⟩ => Subtype.ext
    (hs.eq_of_subset (univ_maximal H).1 (Set.subset_univ s)).symm

/-- A graph on one vertex is the clique graph of itself, whatever loops its edge list names. -/
private theorem single_feasible (E : List (ℕ × ℕ)) : CliqueGraphRecognitionFeasible (1, E) := by
  refine ⟨1, ⊥, ⟨⟨single ⊥, fun {a b} => ?_⟩⟩⟩
  rw [Subsingleton.elim a b]
  simp [cliqueGraph, Graph, Cslib.Complexity.Karp.edgeGraph]

/-- The decision problem accepts the one-vertex graph. -/
example : cliqueGraphRecognitionDec (bitEncode ((1, []) : CliqueGraphRecognitionInstance)) =
    true := by
  have hw : WellFormed ((1, []) : CliqueGraphRecognitionInstance) := by
    unfold WellFormed; decide
  simp [cliqueGraphRecognitionDec, bitDecode_bitEncode, hw, single_feasible]

/-- Malformed but feasible: a loop is dropped from the graph, which stays the clique graph of
one vertex; the decision problem rejects the instance only through `WellFormed`. -/
example : CliqueGraphRecognitionFeasible (1, [(0, 0)]) ∧
    cliqueGraphRecognitionDec (bitEncode ((1, [(0, 0)]) : CliqueGraphRecognitionInstance)) =
      false := by
  have hw : ¬ WellFormed ((1, [(0, 0)]) : CliqueGraphRecognitionInstance) := by
    unfold WellFormed; decide
  exact ⟨single_feasible _, by simp [cliqueGraphRecognitionDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: an edge listed twice, or an endpoint outside the vertices. -/
example : ¬ WellFormed ((2, [(0, 1), (0, 1)]) : CliqueGraphRecognitionInstance) ∧
    ¬ WellFormed ((2, [(0, 2)]) : CliqueGraphRecognitionInstance) := by
  constructor <;> unfold WellFormed <;> decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : cliqueGraphRecognitionDec [true] = false := by
  have h : bitDecode (α := CliqueGraphRecognitionInstance) [true] = none := rfl
  simp [cliqueGraphRecognitionDec, h]

end MetaMathlibExt.Complexity.NPComplete.CliqueGraphRecognition
