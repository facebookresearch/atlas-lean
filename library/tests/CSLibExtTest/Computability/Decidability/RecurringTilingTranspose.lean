/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.RecurringTilingTranspose

/-! # Tests for transposing recurring tilings below the diagonal -/

open Cslib.Decidability

namespace CSLibExtTest.Computability.Decidability.RecurringTilingTranspose

#print axioms RecurringTilingInstance.isPositive_iff_transpose

private def blank : WangTile Unit := ⟨(), (), (), ()⟩

private def single : RecurringTilingInstance where
  Color := Unit
  finite := inferInstance
  tiles := {blank}
  designated := ⟨blank, Finset.mem_singleton_self _⟩

-- The constant placement above the diagonal shows, through the transposition, that the
-- one-tile instance is positive.
example : single.IsPositive := by
  refine (RecurringTilingInstance.isPositive_iff_transpose single).1.2
    ⟨fun _ => ⟨blank, Finset.mem_map_of_mem _ (Finset.mem_singleton_self blank)⟩,
      ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩, fun i => ?_⟩
  exact ⟨⟨((i : ℤ), (i : ℤ)), Int.natCast_nonneg i, le_rfl⟩, rfl, rfl⟩

-- A designated mark with true north and west edges, and a blank tile.
private def marked : RecurringTilingInstance where
  Color := Bool
  finite := inferInstance
  tiles := {⟨true, false, false, true⟩, ⟨false, false, false, false⟩}
  designated := ⟨⟨true, false, false, true⟩, Finset.mem_insert_self _ _⟩

-- Above the diagonal the reflected mark has true east and south edges, which face out of
-- the region when it sits on the diagonal; with the blank tile elsewhere this placement shows
-- that the instance is positive. Without the reflection, its true north edge would face the
-- blank tile above it.
example : marked.IsPositive := by
  have hc : (⟨true, false, false, true⟩ : WangTile Bool) ∈ marked.tiles :=
    Finset.mem_insert_self _ _
  have hf : (⟨false, false, false, false⟩ : WangTile Bool) ∈ marked.tiles :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  refine (RecurringTilingInstance.isPositive_iff_transpose marked).1.2
    ⟨fun p => if p.1.1 = p.1.2 then ⟨⟨false, true, true, false⟩, Finset.mem_map_of_mem _ hc⟩
      else ⟨⟨false, false, false, false⟩, Finset.mem_map_of_mem _ hf⟩,
      ⟨fun p q hpq => ?_, fun p q hpq => ?_⟩,
      fun i => ⟨⟨((i : ℤ), (i : ℤ)), Int.natCast_nonneg i, le_rfl⟩, rfl, by simp; rfl⟩⟩
  · have h1 := congrArg Prod.fst hpq
    have h2 := congrArg Prod.snd hpq
    have hp := p.2.2
    simp only [Prod.fst_add, Prod.snd_add, add_zero] at h1 h2
    dsimp only
    split_ifs with hp' hq' <;> first | rfl | omega
  · have h1 := congrArg Prod.fst hpq
    have h2 := congrArg Prod.snd hpq
    have hq := q.2.2
    simp only [Prod.fst_add, Prod.snd_add, add_zero] at h1 h2
    dsimp only
    split_ifs with hp' hq' <;> first | rfl | omega

end CSLibExtTest.Computability.Decidability.RecurringTilingTranspose
