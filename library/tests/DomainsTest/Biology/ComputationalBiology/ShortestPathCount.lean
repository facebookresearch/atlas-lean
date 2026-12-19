/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.ShortestPathCount

/-!
# Tests for the x-polynomial distribution of the number of shortest paths

The hypotheses of `shortestCount_distribution` can be met: on the quiver with one vertex and no
arrows, the only `s`–`t` path is the empty one, no edge is sampled and `μ` is the point mass at the
empty edge set. There the number of shortest paths is `1`, and the theorem's expectation formula
gives `1` as well. Two small families of edge sets check `shortestCount` on its own, and two
exponent vectors check `selectedCount`: the multiplicity at the smallest occurring length, and `0`
for a constant monomial.
-/

@[expose] public section

open MeasureTheory

namespace DomainsTest.Biology.ComputationalBiology.ShortestPathCount

open WantedExt.Biology.ShortestPathCountWanted

/-- The quiver on one vertex with no arrows. -/
abbrev noArrows : Quiver Unit := ⟨fun _ _ => Empty⟩

attribute [local instance] noArrows

/-- The discrete measurable space on edge sets of the one-vertex network. -/
abbrev edgeSets : MeasurableSpace (Finset Unit) := ⊤

attribute [local instance] edgeSets

instance : MeasurableSingletonClass (Finset Unit) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- The no-arrow labeling. -/
def label : {a b : Unit} → (a ⟶ b) → Unit := fun e => Empty.elim e

/-- The single path, the empty one. -/
def onlyPath : Unit → Quiver.Path () () := fun _ => Quiver.Path.nil

/-- Its edge set. -/
def noEdges : Unit → Finset Unit := fun _ => ∅

lemma usedEdges_noEdges : usedEdges noEdges = ∅ := by
  simp [usedEdges, noEdges]

lemma hindependent (A : Finset Unit) :
    (PMF.pure (∅ : Finset Unit)) A = if A ⊆ usedEdges noEdges then
      ENNReal.ofReal (patternWeight (fun _ => (1 / 2 : ℝ)) (usedEdges noEdges) A) else 0 := by
  rw [usedEdges_noEdges, PMF.pure_apply]
  by_cases hA : A = ∅
  · subst hA; simp [patternWeight]
  · rw [ite_eq_right hA, ite_eq_right (by rwa [Finset.subset_empty])]

/-- The expectation formula of `shortestCount_distribution` on the one-vertex network. -/
theorem integral_shortestCount_onePoint :
    (∫ A, (shortestCount noEdges A : ℝ) ∂(PMF.pure (∅ : Finset Unit)).toMeasure) =
      ∑ k ∈ Finset.range (maxCount noEdges + 1), (k : ℝ) *
        (((PMF.pure (∅ : Finset Unit)).map (shortestCount noEdges)) k).toReal :=
  (shortestCount_distribution (V := Unit) (E := Unit) (I := Unit)
    () () label onlyPath noEdges (fun _ => by simp [onlyPath]) (fun _ _ _ => rfl)
    (fun q _ => ⟨(), by cases q with | nil => rfl | cons q e => exact e.elim⟩)
    (fun _ => by simp [onlyPath, edgeLabels]) (fun _ => by simp [noEdges, onlyPath, edgeLabels])
    (fun _ => (1 / 2 : ℝ)) (by simp [usedEdges_noEdges]) (PMF.pure ∅)
    hindependent).2.2.2.2.2.2.2.2.1

/-- The empty path is the only path and it is present, so there is exactly one shortest path. -/
example : shortestCount noEdges ∅ = 1 := by
  simp [shortestCount, presentPaths, noEdges]

/-- The integral side is the single value at the empty edge set. -/
example : (∫ A, (shortestCount noEdges A : ℝ) ∂(PMF.pure (∅ : Finset Unit)).toMeasure) = 1 := by
  rw [PMF.integral_eq_sum]
  simp only [PMF.pure_apply, apply_ite ENNReal.toReal, ENNReal.toReal_one, ENNReal.toReal_zero,
    smul_eq_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (∅ : Finset Unit) (fun b _ hb => ite_eq_right hb) (by simp)]
  simp [shortestCount, presentPaths, noEdges]

/-- Two paths of lengths one and two: with every edge present the shorter one is the only shortest
path. -/
example : shortestCount (fun i : Fin 2 => if i = 0 then ({0} : Finset ℕ) else {1, 2})
    {0, 1, 2} = 1 := by
  rw [shortestCount, Finset.card_eq_one]
  refine ⟨0, ?_⟩
  ext i
  fin_cases i <;> simp [presentPaths, Fin.forall_fin_two]

/-- Two paths of length `3` and one of length `5`: the selected exponent is the multiplicity `2`
at the smallest occurring length. -/
example : selectedCount (Finsupp.single 3 2 + Finsupp.single 5 1) = 2 := by
  have hs : (Finsupp.single 3 2 + Finsupp.single 5 1 : ℕ →₀ ℕ).support = {3, 5} := by
    ext n
    by_cases h3 : n = 3 <;> by_cases h5 : n = 5 <;> simp [h3, h5]
  have hn : (Finsupp.single 3 2 + Finsupp.single 5 1 : ℕ →₀ ℕ).support.Nonempty := by
    rw [hs]; exact Finset.insert_nonempty _ _
  have hmin : (Finsupp.single 3 2 + Finsupp.single 5 1 : ℕ →₀ ℕ).support.min' hn = 3 := by
    apply le_antisymm
    · exact Finset.min'_le _ _ (by rw [hs]; simp)
    · exact Finset.le_min' _ _ _ fun y hy => by rw [hs] at hy; simp at hy; omega
  simp [selectedCount, hn, hmin]

/-- A constant monomial, with no shortest path present, gets `y^0`. -/
example : selectedCount 0 = 0 := by
  simp [selectedCount]

end DomainsTest.Biology.ComputationalBiology.ShortestPathCount
