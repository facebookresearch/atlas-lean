/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.Endotrivial.SylowTransport

namespace Endotrivial

variable {G : Type*} [Group G] {R : Subgroup G}

example : domain R 1 = R := by
  exact le_antisymm inf_le_left (le_domain.mpr ⟨le_rfl, (conj_one R).le⟩)

-- A self-normalizing subgroup of a nilpotent group is the whole group.
example {D : Subgroup G} (hR : Group.IsNilpotent R) (hd : D ≤ R)
    (he : R ⊓ Subgroup.normalizer D = D) : D = R := by
  by_contra h
  exact (normalizer_growth hR (lt_of_le_of_ne hd h)).ne he.symm

-- At the trivial lower bound this gives uniqueness on every nontrivial domain.
example {p : ℕ} [Fact p.Prime] [Finite G] (S : Sylow p G)
    {k : Type*} [Field k] [CharP k p] (w : G → kˣ)
    (hw : ∀ g ∈ Subgroup.normalizer S, w g = 1) (hm : TransportLaw S 1 w)
    (g : G) (hg : domain S g ≠ ⊥) : w g = 1 := by
  obtain ⟨hd, he⟩ := le_domain.mp (le_refl (domain S g))
  apply transport_vanishes S.isPGroup (K := ⊤) le_top _ (P := ⊥) _ w
    (fun t _ => hw t) _ hd (bot_lt_iff_ne_bot.mpr hg) (Subgroup.mem_top g) he
  · intro L _ hL
    obtain ⟨t, ht⟩ := into_sylow S hL
    exact ⟨t, Subgroup.mem_top t, ht⟩
  · exact (Subgroup.normalizer_eq_top (⊥ : Subgroup G)).ge
  · exact fun D hD hp a _ b _ => hm D hD (D.one_lt_card_iff_ne_bot.mpr hp.ne') a b

end Endotrivial
