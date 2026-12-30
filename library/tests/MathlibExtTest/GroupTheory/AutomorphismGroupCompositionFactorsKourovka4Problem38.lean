/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AutomorphismGroupCompositionFactorsKourovka4Problem38
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Tests for composition factors of automorphism groups of class-two groups
-/

open MathlibExt.GroupTheory.AutomorphismGroupCompositionFactorsKourovka4Problem38Wanted
open MathlibExt.GroupTheory.UpperCompositionFactorsKourovka11Problem57Wanted

example :
    ∃ (p : ℕ) (G : Type) (_ : Group G) (_ : Finite G), p.Prime ∧ (∀ g : G, g ^ p = 1) ∧
      (⊤ : Subgroup G).lowerCentralSeries 2 = ⊥ ∧ (⊤ : Subgroup G).lowerCentralSeries 1 ≠ ⊥ ∧
      IsCompositionFactor (Multiplicative (ZMod 5)) (MulAut G) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact everySimpleGroupCompositionFactorOfAutClassTwo_holds (Multiplicative (ZMod 5))
    (isSimpleGroup_of_prime_card (by rw [Nat.card_congr Multiplicative.ofAdd.symm,
      Nat.card_eq_fintype_card, ZMod.card]))

example :
    ∃ (p : ℕ) (G : Type) (_ : Group G) (_ : Finite G), p.Prime ∧ (∀ g : G, g ^ p = 1) ∧
      (⊤ : Subgroup G).lowerCentralSeries 2 = ⊥ ∧ (⊤ : Subgroup G).lowerCentralSeries 1 ≠ ⊥ ∧
      ∃ H : Subgroup (MulAut G), H.IsSubnormal ∧
        ∃ f : H →* alternatingGroup (Fin 5), Function.Surjective f := by
  have hs : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  obtain ⟨p, G, hG, hFin, hp, hpow, hc₂, hc₁, H, hH, f, hf⟩ :=
    everySimpleGroupCompositionFactorOfAutClassTwo_holds (alternatingGroup (Fin 5)) hs
  exact ⟨p, G, hG, hFin, hp, hpow, hc₂, hc₁, H, hH, f, hf⟩
