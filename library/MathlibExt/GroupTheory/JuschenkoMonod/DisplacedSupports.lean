/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Perm.Support
import Mathlib.GroupTheory.QuotientGroup.Defs

/-! # Normal subgroups and displaced supports

If an element of a normal subgroup displaces a set in a faithful permutation action, the
normal subgroup contains every commutator of two elements supported in that set.
-/

public section

namespace MathlibExt.GroupTheory.JuschenkoMonod

open Set
open scoped commutatorElement
/-- In a faithful permutation action, suppose an element `h` of a normal subgroup carries
`W` off itself. The commutator of any two elements fixing the complement of `W` then
belongs to that normal subgroup. -/
theorem commutator_mem_of_displaced {G X : Type*} [Group G] (ρ : G →* Equiv.Perm X)
    (faithful : Function.Injective ρ) (N : Subgroup G) [N.Normal] {h f g : G} (hh : h ∈ N)
    {W : Set X} (hd : Disjoint W (ρ h '' W)) (hf : ∀ x ∉ W, ρ f x = x)
    (hg : ∀ x ∉ W, ρ g x = x) : ⁅f, g⁆ ∈ N := by
  have disj : (ρ (h * f * h⁻¹)).Disjoint (ρ g) := by
    intro x
    by_cases hx : x ∈ W
    · left
      have hn : (ρ h).symm x ∉ W := fun hy => Set.disjoint_left.mp hd hx
        ⟨(ρ h).symm x, hy, (ρ h).apply_symm_apply x⟩
      simp only [map_mul, map_inv, Equiv.Perm.mul_apply]
      change ρ h (ρ f ((ρ h).symm x)) = x
      rw [hf _ hn, Equiv.apply_symm_apply]
    · exact Or.inr (hg x hx)
  have hcomm : Commute (h * f * h⁻¹) g := by
    apply faithful
    simpa only [map_mul] using disj.commute.eq
  let q := QuotientGroup.mk' N
  have hq : q h = 1 := (QuotientGroup.eq_one_iff h).mpr hh
  apply (QuotientGroup.eq_one_iff _).mp
  change q ⁅f, g⁆ = 1
  rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
  simpa only [map_mul, map_inv, hq, one_mul, inv_one, mul_one] using hcomm.map q

end MathlibExt.GroupTheory.JuschenkoMonod
