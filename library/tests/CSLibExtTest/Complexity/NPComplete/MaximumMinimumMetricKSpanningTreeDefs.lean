/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MaximumMinimumMetricKSpanningTreeDefs

namespace MetaMathlibExt.Complexity.NPComplete.MaximumMinimumMetricKSpanningTree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : MaximumMinimumMetricKSpanningTreeInstance) :
    maximumMinimumMetricKSpanningTreeDec (bitEncode i) = true ↔
      WellFormed i ∧ MaximumMinimumMetricKSpanningTreeFeasible i := by
  simp [maximumMinimumMetricKSpanningTreeDec, bitDecode_bitEncode]

/-- One point, a set of one vertex, and the bound zero. -/
private abbrev yes : MaximumMinimumMetricKSpanningTreeInstance := (1, [[0]], 1, 0)

/-- The one-point metric is a well-formed instance. -/
private theorem yes_wellFormed : WellFormed yes := by unfold WellFormed dist; decide

/-- Every tree has total length at least zero, so the bound zero is met. -/
private theorem yes_feasible : MaximumMinimumMetricKSpanningTreeFeasible yes :=
  ⟨Finset.univ, by decide, fun _ _ => Nat.zero_le _⟩

/-- The one-point instance with bound zero is accepted. -/
example : maximumMinimumMetricKSpanningTreeDec (bitEncode yes) = true := by
  simp [maximumMinimumMetricKSpanningTreeDec, bitDecode_bitEncode, yes_wellFormed, yes_feasible]

/-- One point, a set of one vertex, and the bound one. -/
private abbrev no : MaximumMinimumMetricKSpanningTreeInstance := (1, [[0]], 1, 1)

/-- The one-point metric with bound one is well formed. -/
private theorem no_wellFormed : WellFormed no := by unfold WellFormed dist; decide

/-- The edgeless tree on the single chosen vertex has length zero, below the bound one. -/
private theorem no_not_feasible : ¬ MaximumMinimumMetricKSpanningTreeFeasible no := by
  rintro ⟨V', hcard, hT⟩
  obtain ⟨x, hx⟩ : V'.Nonempty := Finset.card_pos.mp (by rw [hcard]; decide)
  have : Nonempty V' := ⟨⟨x, hx⟩⟩
  have : Subsingleton V' := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
  have htree : (⊥ : SimpleGraph V').IsTree :=
    ⟨⟨fun u v => by rw [Subsingleton.elim u v]⟩, SimpleGraph.isAcyclic_bot⟩
  have h := hT ⊥ htree
  have hzero : ∀ e : Sym2 V', edgeLength no V' e = 0 := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      rw [Subsingleton.elim b a]
      simp [edgeLength, dist, Fin.val_eq_zero]
  rw [Finset.sum_eq_zero fun e _ => hzero e] at h
  exact absurd h (by decide)

/-- The one-point instance with bound one is rejected although it is well formed. -/
example : maximumMinimumMetricKSpanningTreeDec (bitEncode no) = false := by
  simp [maximumMinimumMetricKSpanningTreeDec, bitDecode_bitEncode, no_not_feasible]

/-- An asymmetric length matrix on two points, choosing one vertex, with bound zero. -/
private abbrev asymmetric : MaximumMinimumMetricKSpanningTreeInstance := (2, [[0, 1], [2, 0]], 1, 0)

/-- The asymmetric instance satisfies the feasibility predicate. -/
private theorem asymmetric_feasible : MaximumMinimumMetricKSpanningTreeFeasible asymmetric :=
  ⟨{0}, by decide, fun _ _ => Nat.zero_le _⟩

/-- An asymmetric matrix is not a metric, so the instance is malformed. -/
private theorem asymmetric_not_wellFormed : ¬ WellFormed asymmetric := by
  unfold WellFormed dist; decide

/-- Well-formedness matters: the feasible asymmetric instance is rejected. -/
example : maximumMinimumMetricKSpanningTreeDec (bitEncode asymmetric) = false := by
  simp [maximumMinimumMetricKSpanningTreeDec, bitDecode_bitEncode, asymmetric_not_wellFormed]

/-- Malformed: the triangle inequality fails. -/
example : ¬ WellFormed (3, [[0, 1, 5], [1, 0, 1], [5, 1, 0]], 1, 0) := by
  unfold WellFormed dist; decide

/-- Malformed: a zero length between distinct points. -/
example : ¬ WellFormed (2, [[0, 0], [0, 0]], 1, 0) := by unfold WellFormed dist; decide

/-- Malformed: the set size exceeds the number of points. -/
example : ¬ WellFormed (1, [[0]], 2, 0) := by unfold WellFormed dist; decide

/-- Malformed: a row of the wrong length. -/
example : ¬ WellFormed (2, [[0, 1], [1]], 1, 0) := by unfold WellFormed dist; decide

/-- A length outside the matrix reads as `0`. -/
example : dist yes 3 5 = 0 := rfl

/-- A lone continuation bit is a truncated instance encoding. -/
example : maximumMinimumMetricKSpanningTreeDec [true] = false := by
  have h : bitDecode (α := MaximumMinimumMetricKSpanningTreeInstance) [true] = none := rfl
  simp [maximumMinimumMetricKSpanningTreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.MaximumMinimumMetricKSpanningTree
