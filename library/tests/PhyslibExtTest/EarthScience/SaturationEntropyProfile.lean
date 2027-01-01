/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.EarthScience.SaturationEntropyProfile
import Mathlib.Tactic.NormNum

open EarthScience

-- For a nonempty interval of positive pressures, the constraint is the equality at every level.
example {I : Set ℝ} (hne : I.Nonempty) (hI : I.OrdConnected) (hpos : I ⊆ Set.Ioi 0)
    (sStar : ℝ → ℝ) (sb : ℝ) :
    SaturationEntropyProfileConstraint I sStar sb ↔ ∀ p ∈ I, sStar p = sb :=
  ⟨fun h ↦ h.saturationEntropy_eq, fun h ↦ ⟨hne, hI, hpos, h⟩⟩

-- A profile equal to the parcel entropy throughout the layer may differ outside it.
example : SaturationEntropyProfileConstraint (Set.Icc 200 900)
    (fun p ↦ if p ≤ 900 then 250 else p) 250 where
  nonempty := ⟨200, by norm_num⟩
  ordConnected := Set.ordConnected_Icc
  subset_Ioi := fun _ hp ↦ lt_of_lt_of_le (by norm_num) hp.1
  saturationEntropy_eq := fun _ hp ↦ ite_eq_left hp.2

-- A layer may be a single level.
example (sStar : ℝ → ℝ) : SaturationEntropyProfileConstraint {500} sStar (sStar 500) where
  nonempty := Set.singleton_nonempty 500
  ordConnected := Set.ordConnected_singleton
  subset_Ioi := by simp
  saturationEntropy_eq := by simp

-- A profile that varies in the layer satisfies it for no parcel entropy.
example (sb : ℝ) : ¬ SaturationEntropyProfileConstraint (Set.Icc 200 900) id sb := fun h ↦ by
  have h₁ : (200 : ℝ) = sb := h.saturationEntropy_eq 200 (by norm_num)
  have h₂ : (900 : ℝ) = sb := h.saturationEntropy_eq 900 (by norm_num)
  exact absurd (h₁.trans h₂.symm) (by norm_num)

-- For a given layer and profile, at most one parcel entropy satisfies it.
example {I : Set ℝ} {sStar : ℝ → ℝ} {sb sb' : ℝ}
    (h : SaturationEntropyProfileConstraint I sStar sb)
    (h' : SaturationEntropyProfileConstraint I sStar sb') : sb = sb' :=
  let ⟨p, hp⟩ := h.nonempty
  (h.saturationEntropy_eq p hp).symm.trans (h'.saturationEntropy_eq p hp)

-- An empty layer, a layer that reaches zero pressure and a layer with a gap are excluded.
example (sStar : ℝ → ℝ) (sb : ℝ) : ¬ SaturationEntropyProfileConstraint ∅ sStar sb :=
  fun h ↦ Set.not_nonempty_empty h.nonempty

example (sStar : ℝ → ℝ) (sb : ℝ) : ¬ SaturationEntropyProfileConstraint (Set.Icc 0 900) sStar sb :=
  fun h ↦ lt_irrefl (0 : ℝ) (h.subset_Ioi (by norm_num : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 900))

example (sStar : ℝ → ℝ) (sb : ℝ) : ¬ SaturationEntropyProfileConstraint {200, 900} sStar sb :=
  fun h ↦ by
    have hp : (500 : ℝ) ∈ ({200, 900} : Set ℝ) :=
      h.ordConnected.out (Set.mem_insert 200 _) (Set.mem_insert_of_mem 200 rfl)
        ⟨by norm_num, by norm_num⟩
    norm_num at hp
