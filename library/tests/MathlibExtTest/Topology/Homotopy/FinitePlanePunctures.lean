/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.FinitePlanePunctures
import Mathlib.GroupTheory.FreeGroup.Reduce

noncomputable section
open Set
namespace TwoPlanarPuncturesTest

-- There are noncommuting loop classes, even though forgetting either one of the two
-- punctures makes their images commute. No assertion about a chosen free basis is used.
example (a b : ℂ) (hne : a ≠ b) (x : ↥((({a, b} : Finset ℂ) : Set ℂ)ᶜ)) :
    ∃ u v : FundamentalGroup _ x, ¬ Commute u v ∧
      ∀ w : ℂ, ∀ y : ↥(({w} : Finset ℂ)ᶜ : Set ℂ),
      ∀ f : FundamentalGroup _ x →* FundamentalGroup _ y,
        Commute (f u) (f v) := by
  classical
  obtain ⟨e⟩ := FinitePlanePunctures.fundamental_group {a, b} x
  have two : ({a, b} : Finset ℂ).card = 2 := Finset.card_pair hne
  let E := e.trans (FreeGroup.freeGroupCongr (finCongr two))
  refine ⟨E.symm (FreeGroup.of 0), E.symm (FreeGroup.of 1), ?_, ?_⟩
  · intro h; have ch := h.map E.toMonoidHom
    simp only [MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] at ch
    exact (by decide : (0 : Fin 2) ≠ 1) (FreeGroup.eq_of_commute_of_of ch)
  · intro w y f
    obtain ⟨d⟩ := FinitePlanePunctures.fundamental_group {w} y
    let φ := d.trans ((FreeGroup.freeGroupCongr (finCongr (Finset.card_singleton w))).trans
      (FreeGroup.mulEquivIntOfUnique (α := Fin 1)))
    apply φ.injective; simp only [map_mul]; exact mul_comm _ _

end TwoPlanarPuncturesTest
end
