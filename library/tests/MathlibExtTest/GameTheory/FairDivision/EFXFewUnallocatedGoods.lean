/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.EFXFewUnallocatedGoods

/-! # Tests for EFX with at most `n - 2` unallocated goods

* For two agents the bound is `0`: a complete EFX allocation exists for two agents with monotone
  valuations.
* For four agents, at most two goods are unallocated, and every agent values its bundle at least as
  much as the unallocated goods.
-/

namespace MathlibExtTest.GameTheory.FairDivision.EFXFewUnallocatedGoods

open Finset
open MathlibExt.GameTheory.FairDivision.PartialEFXAllocation
open MathlibExt.GameTheory.FairDivision.EFXFewUnallocatedGoods

variable {γ : Type*} [Fintype γ] [DecidableEq γ]

-- Two agents: a complete EFX allocation.
example (v : ValuationProfile (Fin 2) γ) :
    ∃ X : PartialAllocation (Fin 2) γ, IsComplete X ∧ (partialEFXPredicate v X).val := by
  obtain ⟨X, hefx, hcard, -⟩ := exists_efx_card_unallocatedPool_le (by simp) v
  exact ⟨X, card_eq_zero.1 (by simpa using hcard), hefx⟩

-- Four agents: at most two unallocated goods, none of them envied.
example (v : ValuationProfile (Fin 4) γ) :
    ∃ X : PartialAllocation (Fin 4) γ, (partialEFXPredicate v X).val ∧
      (unallocatedPool X).card ≤ 2 ∧ ∀ i, v.val i (unallocatedPool X) ≤ v.val i (X.val i) := by
  obtain ⟨X, hefx, hcard, hpool⟩ := exists_efx_card_unallocatedPool_le (by simp) v
  exact ⟨X, hefx, by simpa using hcard, fun i => not_lt.1 (hpool i)⟩

end MathlibExtTest.GameTheory.FairDivision.EFXFewUnallocatedGoods
