/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.StronglyRegularLambdaOneRankThree
import Mathlib.Tactic.FinCases

/-!
# Tests for the rank-three predicate
-/

open SimpleGraph
open MathlibExt.GraphTheory.StronglyRegularLambdaOneRankThreeKourovka10Problem28Wanted

private def completeIso (e : Equiv.Perm (Fin 3)) :
    (⊤ : SimpleGraph (Fin 3)) ≃g (⊤ : SimpleGraph (Fin 3)) where
  toEquiv := e
  map_rel_iff' := by simp [e.injective.eq_iff]

-- The absence of nonedges does not stop the triangle from having rank three.
example : IsRankThree (⊤ : SimpleGraph (Fin 3)) := by
  intro u v u' v' h
  rcases h with ⟨rfl, rfl⟩ | ⟨huv, hu'v'⟩ | ⟨hne, hna, _⟩
  · exact ⟨completeIso (Equiv.swap u u'), Equiv.swap_apply_left u u',
      Equiv.swap_apply_left u u'⟩
  · rw [top_adj] at huv hu'v'
    let f := Equiv.swap u u'
    let g := Equiv.swap (f v) v'
    have hf : f u = u' := Equiv.swap_apply_left _ _
    have hv : u' ≠ f v := by
      rw [← hf]
      exact fun he => huv (f.injective he)
    refine ⟨completeIso (f.trans g), ?_, Equiv.swap_apply_left _ _⟩
    change g (f u) = u'
    rw [hf]
    exact Equiv.swap_apply_of_ne_of_ne hv hu'v'
  · exact (hna ((top_adj _ _).2 hne)).elim

private def hexagon : SimpleGraph (Fin 6) where
  Adj u v := (u.val + 1) % 6 = v.val ∨ (v.val + 1) % 6 = u.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    rintro u (h | h) <;> omega⟩

private instance : DecidableRel hexagon.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

-- Nonedges of a hexagon need not be equivalent: {0,2} has the common neighbor 1,
-- whereas {0,3} has none. All three displayed endpoints are distinct as required.
example : ¬ IsRankThree hexagon := by
  intro hr
  obtain ⟨σ, h0, h2⟩ := hr 0 2 0 3 (Or.inr (Or.inr (by decide)))
  have h01 : hexagon.Adj 0 1 := by decide
  have h21 : hexagon.Adj 2 1 := by decide
  have h0' := σ.map_adj_iff.mpr h01
  have h2' := σ.map_adj_iff.mpr h21
  rw [h0] at h0'
  rw [h2] at h2'
  have hn (w : Fin 6) : ¬ (hexagon.Adj 0 w ∧ hexagon.Adj 3 w) := by
    fin_cases w <;> decide
  exact hn (σ 1) ⟨h0', h2'⟩
