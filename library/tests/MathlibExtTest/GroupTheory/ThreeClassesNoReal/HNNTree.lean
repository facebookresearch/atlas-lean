/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ThreeClassesNoReal.HNNTree

/-!
# Tests for the HNN tree
-/

open MathlibExt.GroupTheory.ThreeClassesNoReal HNNExtension

variable {G : Type} [Group G]

/-- For trivial associated subgroups the old group itself is malnormal. -/
example : Malnormal ((⊤ : Subgroup G).map
    (of : G →* HNNExtension G ⊥ ⊥ (MulEquiv.refl _))) := by
  have h : Separated (⊤ : Subgroup G) ⊥ := by
    intro x _ hx g hg
    exact hx ((MulAut.conj g).injective ((Subgroup.mem_bot.mp hg).trans (map_one _).symm))
  exact HNN.map_malnormal _ (fun _ _ _ _ _ ↦ Subgroup.mem_top _) h h

/-- Even when the associated subgroups coincide, adjoining a stable letter to a torsion-free
base group cannot create a nonidentity involution. -/
example [IsMulTorsionFree G] (A : Subgroup G) (φ : A ≃* A)
    {g : HNNExtension G A A φ} (h : g ^ 2 = 1) : g = 1 :=
  HNN.torsion φ (fun _ hf ↦ hf.eq_one') g (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, h⟩)
