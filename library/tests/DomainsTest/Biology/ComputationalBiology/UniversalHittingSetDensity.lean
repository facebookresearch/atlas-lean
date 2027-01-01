/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.CyclicSelectionDensity
import Domains.Biology.ComputationalBiology.ForbiddenWordSelection
import Domains.Biology.ComputationalBiology.MykkeltveitCardinality
import Domains.Biology.ComputationalBiology.MykkeltveitRemainingPath
import Mathlib.Tactic.NormNum

/-! # Tests for cyclic selection, forbidden runs and necklace counts -/

open MetaMathlibExt.UniversalHittingSet MetaMathlibExt.DeBruijnExtension
open Domains.Biology.ComputationalBiology.ModMinimizer
open Domains.Biology.ComputationalBiology.UniversalHittingSetSchemes
open Domains.Biology.ComputationalBiology.MykkeltveitDecyclingSet
open Domains.Biology.ComputationalBiology.DecyclingSetFMoves
open WantedExt.Biology.ComputationalBiology.MykkeltveitRemainingPathWanted

private def jump (x : Fin 3 → Bool) : Fin 3 := if x 0 then 0 else 2

-- The last window wraps around. Two starts can also select the same residue.
example : cyclicSelection jump [true, true, false] 2 = 1 ∧
    cyclicSelection jump [false, true, true] 0 = cyclicSelection jump [false, true, true] 2 := by
  decide

-- The offset can drop by two. Forwardness is not needed for the cyclic identity.
example {v : List Bool} (h : IsDeBruijn 5 v) :
    HasDensity (k := 1) jump (cyclicParticularDensity jump v) := by
  rw [cyclicParticularDensity_eq (by decide) (by decide) jump h (by decide)]
  exact hasDensity_relativeSize_newContexts (by decide) jump

-- At both extremes all words belong to the forbidden set.
example (d : ℕ) (hd : d = 0 ∨ 3 < d) :
    HasDensity (k := 1) (forbiddenSelector false d (by decide : 0 < 3)) 1 := by
  have he : forbiddenWordSet false d 3 = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    rcases hd with rfl | hd
    · exact Or.inl ⟨by decide, by intros; omega⟩
    · exact Or.inr (by rintro ⟨j, hj, _⟩; omega)
  have h := (forbiddenSelector_spec false d (by decide : 0 < 3)).2
  rw [he] at h
  norm_num [relativeSize, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun] at h
  exact h

example : (mykkeltveitSet 4 1).ncard = 4 := by
  have h := mykkeltveitSet_ncard (w := 1) (by decide : 2 ≤ 4)
  norm_num at h
  exact_mod_cast h

-- Express the walk formulation of the path bounds as inequalities for the actual maximum.
example {σ : ℕ} (hσ : 2 ≤ σ) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ W : ℕ, ∀ w ≥ W, ∀ [NeZero w],
      let g := remainingPathLength (mykkeltveitSet σ w)
      a * (w : ℝ) ^ 2 ≤ g ∧ (g : ℝ) < b * (w : ℝ) ^ 3 := by
  obtain ⟨a, b, ha, hb, W, h⟩ := mykkeltveitSet_remainingPath_bounds hσ
  refine ⟨a, b, ha, hb, max 3 W, ?_⟩
  intro w hw _ g
  obtain ⟨hu, l, hl, hn⟩ := h w (le_of_max_le_right hw) _
    (isMykkeltveitSet_mykkeltveitSet (σ := σ) (le_of_max_le_left hw))
  have hd := mykkeltveitSet_isDecyclingSet (σ := σ) (k := w)
  have hle : l ≤ g := le_of_not_gt (fun hlt ↦ hn
    ((IsDecyclingSet.hitsWalks_iff_remainingPathLength_lt hd).mpr hlt))
  refine ⟨hl.trans (by exact_mod_cast hle), lt_of_not_ge fun hge ↦ ?_⟩
  exact (lt_irrefl g) ((IsDecyclingSet.hitsWalks_iff_remainingPathLength_lt hd).mp (hu g hge))
