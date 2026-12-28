/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.JuschenkoMonod.ClopenTower
public import Mathlib.Topology.Connected.TotallyDisconnected

/-! # Simultaneous separation of finitely many orbit levels

In a totally separated space finitely many distinct orbit points have a common clopen tower
base. Each level can be required to lie in a prescribed clopen neighborhood.
-/

public section

namespace MathlibExt.GroupTheory.JuschenkoMonod

open Set

/-- Given finitely many homeomorphisms of a totally separated space with distinct values at `x`,
every clopen neighborhood of `x` contains a clopen base at `x` whose images are pairwise disjoint.
The images can be required to lie in prescribed clopen neighborhoods of the corresponding points. -/
theorem simultaneous_clopen_levels {X I : Type*} [Finite I] [TopologicalSpace X]
    [TotallySeparatedSpace X] (F : I → X ≃ₜ X) (x : X) (hinj : Function.Injective (fun i => F i x))
    (U : Set X) (hU : IsClopen U) (hx : x ∈ U) (O : I → Set X) (ho : ∀ i, IsClopen (O i))
    (hxo : ∀ i, F i x ∈ O i) : ∃ V : Set X, IsClopen V ∧ x ∈ V ∧ V ⊆ U ∧
      (∀ i, F i '' V ⊆ O i) ∧ ∀ ⦃i j : I⦄, i ≠ j → Disjoint (F i '' V) (F j '' V) := by
  classical
  have hex (i j : I) : ∃ P : Set X, IsClopen P ∧ x ∈ P ∧
      (i ≠ j → Disjoint (F i '' P) (F j '' P)) := by
    by_cases he : i = j
    · exact ⟨univ, isClopen_univ, mem_univ _, fun h => (h he).elim⟩
    obtain ⟨C, hc, hi, hj⟩ := exists_isClopen_of_totally_separated (hinj.ne he)
    refine ⟨F i ⁻¹' C ∩ F j ⁻¹' Cᶜ, (hc.preimage (F i).continuous).inter
      (hc.compl.preimage (F j).continuous), ⟨hi, hj⟩, fun _ => disjoint_left.mpr ?_⟩
    rintro z ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
    exact hv.2 (hvu ▸ hu.1)
  choose P hP hxP hdP using hex
  let V := U ∩ (⋂ i, F i ⁻¹' O i) ∩ (⋂ i, ⋂ j, P i j)
  have hVP (i j : I) : V ⊆ P i j := fun y hy => mem_iInter.mp (mem_iInter.mp hy.2 i) j
  refine ⟨V, (hU.inter (isClopen_iInter_of_finite fun i => (ho i).preimage (F i).continuous)).inter
    (isClopen_iInter_of_finite fun i => isClopen_iInter_of_finite (hP i)),
    ⟨⟨hx, mem_iInter.mpr hxo⟩, mem_iInter.mpr fun i => mem_iInter.mpr (hxP i)⟩,
    fun _ hy => hy.1.1, ?_, fun i j h =>
      (hdP i j h).mono (image_mono (hVP i j)) (image_mono (hVP i j))⟩
  rintro i _ ⟨y, hy, rfl⟩
  exact mem_iInter.mp hy.1.2 i

end MathlibExt.GroupTheory.JuschenkoMonod
