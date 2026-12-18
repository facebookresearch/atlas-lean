/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.ContinuousInclusion
import Mathlib.Analysis.Convex.Topology

/-!
# Tests for the local intersection and continuous inclusion properties

The constant correspondence `ψ x = {0}` on `ℝ` has both properties at `0`, with `O = univ`
and, for the continuous inclusion property, `F z = {0}`, whose convex hull `{0}` has a closed
graph. The empty correspondence has neither property at `0`.
-/

namespace DomainsTest.Economics.ContinuousInclusion

open MathlibExt.Economics.ContinuousInclusionWanted

/-- The constant correspondence `ψ x = {0}` on `ℝ` has the local intersection property at
`0`. -/
private theorem const_localIntersection :
    (continuousInclusionProperty (fun _ : ℝ => ({0} : Set ℝ))).1.1 0 := by
  refine (((continuousInclusionProperty (fun _ : ℝ => ({0} : Set ℝ))).2 0).1).2 ?_
  exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, 0, by simp⟩

/-- The constant correspondence `ψ x = {0}` on `ℝ` has the continuous inclusion property at
`0`, with `O = univ` and `F z = {0}`. -/
private theorem const_continuousInclusion :
    (continuousInclusionProperty (fun _ : ℝ => ({0} : Set ℝ))).1.2 0 := by
  refine (((continuousInclusionProperty (fun _ : ℝ => ({0} : Set ℝ))).2 0).2).2 ?_
  refine ⟨Set.univ, fun _ => {0}, isOpen_univ, Set.mem_univ _, fun _ => Set.singleton_nonempty _,
    fun _ => subset_rfl, ?_⟩
  have h : {p : ↥(Set.univ : Set ℝ) × ℝ | p.2 ∈ convexHull ℝ ({0} : Set ℝ)} =
      Prod.snd ⁻¹' {0} := by
    ext p
    simp [convexHull_singleton]
  rw [h]
  exact isClosed_singleton.preimage continuous_snd

/-- The empty correspondence on `ℝ` has neither property at `0`. -/
private theorem empty_neither :
    ¬ (continuousInclusionProperty (fun _ : ℝ => (∅ : Set ℝ))).1.1 0 ∧
      ¬ (continuousInclusionProperty (fun _ : ℝ => (∅ : Set ℝ))).1.2 0 := by
  constructor
  · rw [((continuousInclusionProperty (fun _ : ℝ => (∅ : Set ℝ))).2 0).1]
    rintro ⟨O, -, hx, y, hy⟩
    simpa using Set.mem_iInter₂.mp hy 0 hx
  · rw [((continuousInclusionProperty (fun _ : ℝ => (∅ : Set ℝ))).2 0).2]
    rintro ⟨O, F, -, hx, hne, hsub, -⟩
    obtain ⟨y, hy⟩ := hne ⟨0, hx⟩
    exact hsub ⟨0, hx⟩ hy

end DomainsTest.Economics.ContinuousInclusion
