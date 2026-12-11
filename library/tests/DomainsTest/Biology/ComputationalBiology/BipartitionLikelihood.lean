/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.BipartitionLikelihood
import Mathlib.Tactic.NormNum

/-!
# Tests for the weighted read-bipartition model

Check the use of compatible paths, the role of missing entries, and normalization and
symmetry of the marginals. The concrete model uses a one-cell matrix over `Unit`.
-/

open scoped BigOperators
open Cslib.MachineLearning.Sequence.HiddenMarkov
open Domains.Biology.ComputationalBiology.ReadAlignmentMatrix
open Domains.Biology.ComputationalBiology.DiploidPathGraph
open Domains.Biology.ComputationalBiology.BipartitionLikelihood

namespace DomainsTest.Biology.ComputationalBiology.BipartitionLikelihood

variable {m n : ℕ} {A : Fin n → Type*} (M : AlignmentMatrix m n A) (W : Weights m n A)

example (j : Fin n) (a : A j) : partObservationWeight M W j ∅ a = 1 := by
  simp [partObservationWeight]

example (j : Fin n) (i : Fin m) (a : A j) (h : M.entry i j = none) :
    partObservationWeight M W j {i} a = 1 := by
  simp [partObservationWeight, h]

example (j : Fin n) (i : Fin m) (a b : A j) (h : M.entry i j = some b) :
    partObservationWeight M W j {i} a = W.observation j i a b := by
  simp [partObservationWeight, h]

example (s : State m n A) (hv : ValidState M s) (hs : s.2 = none) :
    emissionWeight M W s = 1 := by
  simp [emissionWeight, hv, hs]

example [∀ j, Fintype (A j)] (s t : ModelState M)
    (h : (s.val.1, t.val.1) ∉ (diploidPathGraph M).2) :
    (weightedModel M W).trans s t = 0 := by
  simp [weightedModel, transitionWeight, h]

example [∀ j, Fintype (A j)] (s t : State m n A) (hs : ValidState M s) (ht : ValidState M t)
    (he : (s.1, t.1) ∈ (diploidPathGraph M).2) (h : t.2 = none) :
    transitionWeight M W s t = 1 := by
  simp [transitionWeight, hs, ht, he, h]

example [∀ j, Fintype (A j)] (j : Fin n) (a b : A j) :
    pairPrior W j a b = pairPrior W j b a := by
  unfold pairPrior
  apply Finset.sum_congr rfl
  intro z _
  rw [mul_comm (W.conditional j z a) (W.conditional j z b)]

example [∀ j, Fintype (A j)] (j : Fin n) (s : State m n A) (h : s ∉ columnStates M j) :
    statePosterior M W j s = 0 := by
  simp [statePosterior, h]

example [∀ j, Fintype (A j)] (j : Fin n) (a b : A j) :
    genotypePosterior M W j a b = genotypePosterior M W j b a := by
  classical
  unfold genotypePosterior
  refine Finset.sum_congr rfl fun _ _ => ?_
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  apply Finset.ext
  intro pair
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact or_comm

/-- One row and one column, observing the unique symbol. -/
private def oneCell : AlignmentMatrix 1 1 (fun _ => Unit) where
  entry _ _ := some ()
  exists_isSome_row _ := ⟨0, rfl⟩
  exists_isSome_col _ := ⟨0, rfl⟩

/-- A concrete model with positive weights on the one-symbol alphabet. -/
private def unitWeights : Weights 1 1 (fun _ => Unit) where
  ancestral _ _ := 1
  conditional _ _ _ := 1
  observation _ _ _ _ := 1

example : partObservationWeight oneCell unitWeights 0 {0} () = 1 := by
  simp [partObservationWeight, oneCell, unitWeights]

example : pairPrior unitWeights 0 () () = 1 := by
  simp [pairPrior, unitWeights]

example : conditionalPairWeight oneCell unitWeights (fun _ => false) (fun _ => ())
    (fun _ => ()) = 1 := by
  simp [conditionalPairWeight, conditionalPartWeight, partObservationWeight, oneCell, unitWeights]

/-- The same one-cell model with zero ancestral weight. -/
private def zeroPriorWeights : Weights 1 1 (fun _ => Unit) :=
  { unitWeights with ancestral := fun _ _ => 0 }

/-- Zero prior weight rules out every path through an observed state in the one-cell model. -/
example (v : PartitionVertex 1) :
    statePosterior oneCell zeroPriorWeights 0 (v, some ⟨0, ((), ())⟩) = 0 := by
  classical
  let target : State 1 1 (fun _ => Unit) := (v, some ⟨0, ((), ())⟩)
  change statePosterior oneCell zeroPriorWeights 0 target = 0
  have hstep (s : State 1 1 (fun _ => Unit)) :
      transitionWeight oneCell zeroPriorWeights s target = 0 := by
    unfold transitionWeight
    split <;> simp [target, pairPrior, zeroPriorWeights]
  have hpath : columnPathWeight oneCell zeroPriorWeights 0 target = 0 := by
    unfold columnPathWeight
    split
    · simp [forward, weightedModel, hstep]
    · rfl
  simp [statePosterior, hpath]

end DomainsTest.Biology.ComputationalBiology.BipartitionLikelihood
