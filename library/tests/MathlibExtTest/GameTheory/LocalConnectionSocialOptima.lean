/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.LocalConnectionSocialOptima
import Mathlib.Tactic

open MathlibExt.GameTheory.LocalConnection SimpleGraph
open scoped ENNReal NNReal

-- A five-player star has four links and ordered distance sum 32.
example : networkCost 3 (starGraph (0 : Fin 5)) = 44 := by
  have e := (sharp_network_cost 3 _ (isTree_starGraph (0 : Fin 5)).connected 0).2.2
  norm_num at e ⊢; exact e

-- The 4-cycle K₂,₂ is neither complete nor a star, but all ordered distances are at most two.
private def square : SimpleGraph (Bool × Bool) where
  Adj u v := u.1 ≠ v.1
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

private theorem square_short (u v : Bool × Bool) :
    ∃ p : square.Walk u v, p.length ≤ 2 := by
  by_cases eq : u = v
  · subst v; exact ⟨.nil,by simp⟩
  by_cases side : u.1 = v.1
  · let w : Bool × Bool := (!u.1,false)
    have h : u.1 ≠ w.1 := by dsimp [w]; cases u.1 <;> decide
    have e : square.Adj w v := by change w.1 ≠ v.1; rw [← side]; exact h.symm
    have uw : square.Adj u w := h
    exact ⟨.cons uw (.cons e .nil),by change 2 ≤ 2; decide⟩
  · exact ⟨.cons (show square.Adj u v from side) .nil,by simp⟩

private theorem square_optimal (a : ℝ≥0) :
    (∀ H : SimpleGraph (Bool × Bool), networkCost a square ≤ networkCost a H) ↔ a = 2 := by
  rw [optimal_network_iff]
  have nt : square ≠ ⊤ := by
    intro e
    have h : (⊤ : SimpleGraph (Bool × Bool)).Adj (true,true) (true,false) := by decide
    rw [← e] at h; exact h rfl
  have ns (c : Bool × Bool) : square ≠ starGraph c := by
    intro e
    let v : Bool × Bool := (c.1,!c.2)
    have ne : c ≠ v := by
      intro h; have q : c.2 = !c.2 := congrArg Prod.snd h
      cases hc : c.2 <;> simp [hc] at q
    have h := starGraph_adj.mpr (show c ≠ v ∧ (c = c ∨ v = c) from ⟨ne,Or.inl rfl⟩)
    rw [← e] at h; exact h rfl
  split_ifs with lt gt
  · simp [nt,lt.ne]
  · simp [ns,gt.ne']
  · have e := le_antisymm (not_lt.mp gt) (not_lt.mp lt)
    simp only [e,iff_true]
    exact ⟨⟨fun u v => ⟨(square_short u v).choose⟩⟩,fun u v =>
      (square.dist_le (square_short u v).choose).trans (square_short u v).choose_spec⟩
