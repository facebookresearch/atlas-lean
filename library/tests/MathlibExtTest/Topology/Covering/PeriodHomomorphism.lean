/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import MathlibExt.Topology.Covering.PeriodHomomorphism

/-!
# Tests for the period homomorphism
-/

open Set Filter Topology

namespace MathlibExtTest.Topology.Covering.PeriodHomomorphism

variable {ι X A : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X] [AddCommGroup A]

-- A family that consists of one function on the whole space has no periods.
example [PathConnectedSpace X] (f : X → A) (x₀ : X) :
    ∃ P : FundamentalGroup X x₀ →* Multiplicative A,
      (∀ l : A →+ A, (∀ g, l (P g).toAdd = 0) ↔
        ∃ V : X → A, ∀ x, ∀ᶠ y in 𝓝 x, V y - l (f y) = V x - l (f x)) ∧ ∀ g, P g = 1 := by
  obtain ⟨P, hP⟩ := FundamentalGroup.exists_periodHom (U := fun _ : Unit ↦ (univ : Set X))
    (fun _ ↦ isOpen_univ) (fun x ↦ ⟨(), mem_univ x⟩) (v := fun _ ↦ f) (fun _ _ x _ ↦ by simp) x₀
  refine ⟨P, fun l ↦ by simpa using hP l, fun g ↦ ?_⟩
  simpa using (hP (AddMonoidHom.id A)).mpr ⟨f, by simp⟩ g

-- On a simply connected space every family with locally constant differences comes, up to locally
-- constant functions, from one function.
example [SimplyConnectedSpace X] {U : ι → Set X} (hU : ∀ i, IsOpen (U i))
    (hcov : ∀ x, ∃ i, x ∈ U i) {v : ι → X → A}
    (hv : ∀ i j, ∀ x ∈ U i ∩ U j, ∀ᶠ y in 𝓝 x, v i y - v j y = v i x - v j x) :
    ∃ V : X → A, ∀ i, ∀ x ∈ U i, ∀ᶠ y in 𝓝 x, V y - v i y = V x - v i x := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨P, hP⟩ := FundamentalGroup.exists_periodHom hU hcov hv x₀
  refine (hP (AddMonoidHom.id A)).mp fun g ↦ ?_
  rw [Subsingleton.elim g 1, map_one]
  rfl

end MathlibExtTest.Topology.Covering.PeriodHomomorphism
