/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.GroupTheory.Commutator.Basic

/-!
# Separating a nonabelian simple quotient

To prescribe the image of a multiplier in one quotient without changing earlier images,
choose it in the intersection of the earlier kernels. The key point is that intersections
of normal subgroups contain their commutators.
-/

namespace Subgroup

variable {G S : Type*} [Group G] [Group S] [IsSimpleGroup S]

/-- Under a surjection onto a nonabelian simple group, the intersection of finitely many
normal subgroups maps onto the whole group if none is contained in the kernel. -/
public theorem map_sInf_eq_top_of_isSimpleGroup {f : G →* S} (hf : Function.Surjective f)
    (hnc : ¬ IsMulCommutative S) {s : Set (Subgroup G)} (hs : s.Finite)
    (h : ∀ N ∈ s, N.Normal ∧ ¬ N ≤ f.ker) : (sInf s).map f = ⊤ := by
  have hp : _root_.commutator S = ⊤ :=
    (Normal.eq_bot_or_eq_top _).resolve_left (mt (commutator_eq_bot_iff S).mp hnc)
  suffices (sInf s).Normal ∧ (sInf s).map f = ⊤ from this.2
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    rw [sInf_empty, Subgroup.map_top, MonoidHom.range_eq_top.mpr hf]
    exact ⟨inferInstance, rfl⟩
  | @insert N s _ _ ih =>
    obtain ⟨hN, hker⟩ := h N (Set.mem_insert _ _)
    obtain ⟨hM, hmap⟩ := ih fun L hL ↦ h L (Set.mem_insert_of_mem _ hL)
    have : (N.map f).Normal := hN.map f hf
    have hfull : N.map f = ⊤ :=
      (Normal.eq_bot_or_eq_top _).resolve_left (mt (map_eq_bot_iff N).mp hker)
    rw [sInf_insert]
    refine ⟨inferInstance, top_unique ?_⟩
    have hle := map_mono (f := f) (commutator_le_inf N (sInf s))
    rwa [map_commutator, hfull, hmap, ← _root_.commutator_def, hp] at hle

end Subgroup
