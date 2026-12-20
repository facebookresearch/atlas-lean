/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.SeveralVariables.Germ.AnalyticSetGerm

/-!
# Tests for reducibility of analytic set germs

* The zero set of a function analytic at the origin has an analytic germ there, and so does the
  whole space.
* The union of the two coordinate axes of `ℂ²`, the zero set of `z₀ z₁`, has a reducible germ at
  the origin: it is the union of the two axes, and neither axis is contained in the other near the
  origin.
-/

open Filter Topology MathlibExt.SeveralComplexVariables

namespace MathlibExtTest.Analysis.Complex.SeveralVariables.Germ.AnalyticSetGerm

-- The zero set of a function analytic at the origin has an analytic germ there.
private theorem isAnalyticGermAt_setOf_eq_zero {n : ℕ} (f : (Fin n → ℂ) → ℂ)
    (hf : AnalyticAt ℂ f 0) : IsAnalyticGermAt {z | f z = 0} 0 := by
  refine ⟨Ideal.span {holomorphicGerms.ofAnalyticAt f hf}, ?_⟩
  have h1 := holomorphicGerms.eventually_mem_zeroSet_iff_of_span_eq
    (I := Ideal.span {holomorphicGerms.ofAnalyticAt f hf})
    (S := {holomorphicGerms.ofAnalyticAt f hf}) (by simp)
  have h2 := holomorphicGerms.analyticRep_ofAnalyticAt f hf
  rw [Filter.eventuallyEqSet_iff]
  filter_upwards [h1, h2] with z hz1 hz2
  simp only [Set.mem_preimage, add_zero, Set.mem_ofPred_eq, hz1, Finset.mem_singleton, forall_eq,
    hz2]

example {n : ℕ} (p : Fin n → ℂ) : IsAnalyticGermAt (Set.univ : Set (Fin n → ℂ)) p := by
  refine ⟨⊥, ?_⟩
  have h := holomorphicGerms.eventually_mem_zeroSet_iff_of_span_eq
    (I := (⊥ : Ideal (holomorphicGerms n))) (S := ∅) (by simp)
  rw [Filter.eventuallyEqSet_iff]
  filter_upwards [h] with z hz
  simp [hz]

-- A coordinate function is analytic at the origin.
private theorem analyticAt_apply {n : ℕ} (i : Fin n) : AnalyticAt ℂ (fun z : Fin n → ℂ => z i) 0 :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt 0

-- Near the origin of `ℂ²`, points of one axis lie off the other.
private theorem not_axis_le_axis (i j : Fin 2) (hij : i ≠ j) :
    ¬ {z : Fin 2 → ℂ | z i = 0} ≤ᶠ[𝓝 0] {z | z j = 0} := by
  intro h
  have h' : ∀ᶠ z in 𝓝 (0 : Fin 2 → ℂ), z ∈ {z : Fin 2 → ℂ | z i = 0} → z ∈ {z | z j = 0} := h
  have hT : Tendsto (fun t : ℂ => Pi.single j t : ℂ → Fin 2 → ℂ) (𝓝[≠] 0) (𝓝 0) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_single (A := fun _ : Fin 2 => ℂ) j).tendsto (0 : ℂ))
  obtain ⟨t, ht, ht0⟩ := ((hT.eventually h').and self_mem_nhdsWithin).exists
  simp [hij] at ht
  exact ht0 ht

example : IsReducibleAnalyticGermAt {z : Fin 2 → ℂ | z 0 * z 1 = 0} 0 := by
  refine ⟨isAnalyticGermAt_setOf_eq_zero _ ((analyticAt_apply 0).mul (analyticAt_apply 1)),
    {z | z 0 = 0}, {z | z 1 = 0}, isAnalyticGermAt_setOf_eq_zero _ (analyticAt_apply 0),
    isAnalyticGermAt_setOf_eq_zero _ (analyticAt_apply 1), ?_, not_axis_le_axis 0 1 (by decide),
    not_axis_le_axis 1 0 (by decide)⟩
  rw [Filter.eventuallyEqSet_iff]
  exact Eventually.of_forall fun z => by simp [mul_eq_zero]

end MathlibExtTest.Analysis.Complex.SeveralVariables.Germ.AnalyticSetGerm
