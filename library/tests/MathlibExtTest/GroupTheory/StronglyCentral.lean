/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CentralSeriesByCommutators
import MathlibExt.GroupTheory.StronglyCentral
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Tests of the lower central weight estimates

The weight of the second derived subgroup is at least four. At depth one the bound two
cannot be increased to three, even among finite nilpotent groups.
-/

namespace MathlibExt.GroupTheory

example (G : Type*) [Group G] : Subgroup.derivedSeries G 2 ≤ lowerCentralSeries G 3 :=
  derivedSeries_le_lowerCentralSeries_two_pow G 2

-- Taking weight one in the bracket estimate recovers centrality of the successive quotients.
example (G : Type*) [Group G] (i : ℕ) :
    ∃ _ : (lowerCentralSeries G (i + 1)).Normal,
      (lowerCentralSeries G i).map (QuotientGroup.mk' (lowerCentralSeries G (i + 1))) ≤
        Subgroup.center (G ⧸ lowerCentralSeries G (i + 1)) := by
  obtain ⟨h₀, hd, hc⟩ := (lowerCentralSeries_isLeast_stronglyCentral G).1
  revert i
  rw [Subgroup.descending_chain_isCentral_iff (lowerCentralSeries G)] <;> try assumption
  intro n
  simpa only [h₀, zero_add] using hc 0 n

-- If weight two were contained in weight three, it would persist at all later weights.
example : ¬ Subgroup.derivedSeries (DihedralGroup 4) 1 ≤
    lowerCentralSeries (DihedralGroup 4) 2 := by
  have h : IsPGroup 2 (DihedralGroup 4) := IsPGroup.of_card (n := 3) (by
    rw [DihedralGroup.nat_card]; rfl)
  let G := DihedralGroup 4
  rw [lowerCentralSeries_eq]
  intro he
  have hm : ∀ n, (⊤ : Subgroup G).lowerCentralSeries 1 ≤ (⊤ : Subgroup G).lowerCentralSeries n := by
    intro n
    induction n with
    | zero => exact le_top
    | succ n ih => exact he.trans (Subgroup.commutator_mono ih le_rfl)
  obtain ⟨n, hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp h.isNilpotent
  exact DihedralGroup.not_commutative (n := 4) (by decide) (by decide)
    ((commutator_eq_bot_iff G).mp (eq_bot_iff.mpr ((hm n).trans_eq hn)))

end MathlibExt.GroupTheory
