/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.LocallyFinitelyStableRealizationKourovka2Problem58

/-!
# A group admitting no faithful locally finitely stable action in characteristic zero
-/

open MathlibExt.GroupTheory.LocallyFinitelyStableRealizationKourovka2Problem58Wanted
open MathlibExt.GroupTheory.StableSeriesShared MathlibExt.GroupTheory.LocallyNilpotentShared

example : ∃ (G : Type) (_ : Group G), IsLocallyNilpotent (⊤ : Subgroup G) ∧
    (∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g) ∧
    ∀ (K : Type) [Field K] [CharZero K] (V : Type) [AddCommGroup V] [Module K V]
      (ρ : G →* (V ≃ₗ[K] V)), Function.Injective ρ →
        ∃ s : Finset G, ¬ HasStableSeries (ρ '' (Subgroup.closure (s : Set G) : Set G)) := by
  by_contra h
  apply locallyNilpotentTorsionFreeIsLocallyFinitelyStable_refuted
  intro G hG hnil htf
  by_contra hρ
  refine h ⟨G, hG, hnil, htf, fun K hK hzero V hV hmod ρ hinj => ?_⟩
  exact not_forall.mp fun hs => hρ ⟨K, hK, hzero, V, hV, hmod, ρ, hinj, hs⟩
