/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.GroupAction.Pointwise
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Data.SetLike.Fintype
import Mathlib.Order.Preorder.Finite

/-!
# Simple quotients and pointwise stabilizers

For a perfect simple quotient, we locate a member of an invariant cover whose
pointwise stabilizer lies in the kernel. The invariance need only hold under
a normal subgroup that still surjects. We assume the acting group is finite
and the action kernel maps trivially.
-/

namespace DistinguishingSet

open scoped Pointwise commutatorElement

variable {G S : Type} [Group G] [Group S] [IsSimpleGroup S]

private theorem exists_le_ker [Finite G] (π : G →* S) (hπ : Function.Surjective π)
    (hs : commutator S = ⊤) {ι : Type} (H : ι → Subgroup G) (hn : ∀ i, (H i).Normal)
    (hk : (⨅ i, H i) ≤ π.ker) : ∃ i, H i ≤ π.ker := by
  let U := {K : Subgroup G | K.Normal ∧ K.map π = ⊤}
  have hu : U.Nonempty :=
    ⟨⊤, inferInstance, by rw [Subgroup.map_top, MonoidHom.range_eq_top.mpr hπ]⟩
  obtain ⟨K, ⟨hK, he⟩, hmin⟩ := U.toFinite.exists_minimal hu
  have : K.Normal := hK
  by_contra! h
  have hle : K ≤ ⨅ i, H i := by
    refine le_iInf fun i => ?_
    have : (H i).Normal := hn i
    have : ((H i).map π).Normal := (hn i).map π hπ
    have hi := (IsSimpleGroup.eq_bot_or_eq_top_of_normal ((H i).map π)).resolve_left
      (fun e => h i (((H i).map_eq_bot_iff).mp e))
    have hfull : (K ⊓ H i).map π = ⊤ := by
      apply top_unique
      have hm := Subgroup.map_mono (f := π) (Subgroup.commutator_le_inf K (H i))
      rwa [Subgroup.map_commutator, he, hi, ← commutator_def, hs] at hm
    exact (hmin (y := K ⊓ H i) ⟨inferInstance, hfull⟩ inf_le_left).trans inf_le_right
  exact top_ne_bot (he.symm.trans (K.map_eq_bot_iff.mpr (hle.trans hk)))

/-- Suppose a finite group acts on a set and maps to a perfect simple group,
surjectively even on a normal subgroup `N`. If the action kernel maps trivially
and `N` preserves each member of a cover, then the pointwise stabilizer in the
full group of some member of the cover maps trivially. -/
public theorem exists_fixingSubgroup_le_ker [Finite G] {X : Type} [MulAction G X]
    (π : G →* S) (hs : commutator S = ⊤)
    (hk : ∀ g : G, (∀ x : X, g • x = x) → π g = 1)
    (N : Subgroup G) [N.Normal] (hN : N.map π = ⊤)
    {ι : Type} (B : ι → Set X) (hc : ∀ x, ∃ i, x ∈ B i)
    (hi : ∀ (n : N) i, n.val • B i = B i) :
    ∃ i, fixingSubgroup G (B i) ≤ π.ker := by
  let ρ := π.comp N.subtype
  have hρ : Function.Surjective ρ := by
    intro t
    obtain ⟨g, hg, he⟩ := Subgroup.mem_map.mp (show t ∈ N.map π by rw [hN]; trivial)
    exact ⟨⟨g, hg⟩, he⟩
  have hn (i : ι) : (fixingSubgroup N (B i)).Normal := by
    constructor
    intro g hg n
    refine (mem_fixingSubgroup_iff N).mpr fun x hx => ?_
    have hm : n⁻¹ • x ∈ B i := by
      rw [← hi n⁻¹ i]
      exact Set.smul_mem_smul_set hx
    rw [mul_smul, mul_smul, (mem_fixingSubgroup_iff N).mp hg _ hm, smul_inv_smul]
  have hker : (⨅ i, fixingSubgroup N (B i)) ≤ ρ.ker := by
    intro g hg
    apply hk g.val
    intro x
    obtain ⟨i, hx⟩ := hc x
    exact (mem_fixingSubgroup_iff N).mp (Subgroup.mem_iInf.mp hg i) _ hx
  obtain ⟨i, hi'⟩ := exists_le_ker ρ hρ hs _ hn hker
  refine ⟨i, fun g hg => ?_⟩
  have hz : π g ∈ Subgroup.center S := by
    refine Subgroup.mem_center_iff.mpr fun t => ?_
    obtain ⟨n, rfl⟩ := hρ t
    change π n.val * π g = π g * π n.val
    rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
    have hmem : ⁅n.val, g⁆ ∈ N :=
      Subgroup.commutator_le_left N ⊤
        (Subgroup.commutator_mem_commutator n.property (Subgroup.mem_top g))
    change (⟨_, hmem⟩ : N) ∈ ρ.ker
    apply hi'
    refine (mem_fixingSubgroup_iff N).mpr fun x hx => ?_
    have hm : n.val⁻¹ • x ∈ B i := by
      rw [← hi n⁻¹ i]
      exact Set.smul_mem_smul_set hx
    change ⁅n.val, g⁆ • x = x
    rw [commutatorElement_def, mul_smul, (mem_fixingSubgroup_iff G).mp
      ((fixingSubgroup G (B i)).inv_mem hg) x hx, mul_smul, mul_smul,
      (mem_fixingSubgroup_iff G).mp hg _ hm, smul_inv_smul]
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) with h | h
  · rw [h] at hz
    exact Subgroup.mem_bot.mp hz
  · exact (top_ne_bot (hs.symm.trans
      ((commutator_eq_bot_iff S).mpr (Subgroup.center_eq_top_iff.mp h)))).elim

end DistinguishingSet
