/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.AcceptableAssignment
import Mathlib.Tactic.NormNum

/-!
# Tests for random assignment on the acceptable domain

The smallest market has three agents. Compare the identity assignment with leaving everyone
unassigned, and check that a change below the top object cannot affect another agent's share
of that object under bounded invariance.
-/

namespace MathlibExtTest.GameTheory.Matching.AcceptableAssignment

open Convexity MathlibExt.Order MathlibExt.GameTheory.Matching
open AcceptableAssignment RandomAssignment RuralHospitals

private abbrev market : Market where
  Agent := Fin 3
  Object := Fin 3
  card_eq := rfl
  three_le := by simp

-- A lower rank is better. Only the two lower-ranked objects will trade places.
private def ranking (e : Equiv.Perm (Fin 3)) : Preference market :=
  let r : StrictTotalOrder (Fin 3) := {
    lt := fun a b => e a < e b
    irrefl := fun _ => lt_irrefl _
    trans := fun h k => h.trans k
    total := fun h => lt_or_gt_of_ne (e.injective.ne h) }
  ⟨withSingleLast r, isCompleteList_withSingleLast r⟩

private def profile : Profile market := fun _ => ranking (Equiv.refl _)

private noncomputable def full : Mechanism market := fun _ => .single (PEquiv.refl (Fin 3))

private noncomputable def empty : Mechanism market := fun _ => .single ⊥

example : IsStrategyProof full := fun _ _ _ _ => le_rfl

example : IsBoundedlyInvariant full := fun _ _ _ _ _ _ _ => rfl

example : ¬ IsExPostEfficient empty := by
  intro h
  have he := h profile ⊥ (by simp [empty])
  exact he ⟨PEquiv.refl (Fin 3), fun i => Or.inr ((profile i).property i),
    0, (profile 0).property 0⟩

-- Each assigned object beats the outside option, independently of the submitted rankings.
example : SDDominates full empty := by
  classical
  constructor
  · intro R i x
    simp only [surplus, marginal, full, empty, StdSimplex.map_single, StdSimplex.weights_single,
      PEquiv.refl_apply, PEquiv.bot_apply, Finsupp.single_apply, Finset.sum_ite_eq]
    split_ifs with hn ho ho
    · exact le_rfl
    · have hx : x = none := by
        rcases mem_upperContour.mp hn with h | h
        · exact h.symm
        · cases x with
          | none => rfl
          | some o => exact absurd h (asymm ((R i).property o))
      exact (ho (mem_upperContour.mpr (Or.inr (hx.symm ▸ (R i).property i)))).elim
    · exact zero_le_one
    · exact le_rfl
  · refine ⟨profile, 0, fun h => ?_⟩
    have := congrFun h none
    simp [marginal, full, empty] at this

-- A half chance of being left out is retained in the marginal, not redistributed over objects.
example : marginal (M := market) (StdSimplex.duple (PEquiv.refl (Fin 3)) ⊥
    (s := 1 / 2) (t := 1 / 2) (by norm_num) (by norm_num) (by norm_num)) 1 none = 1 / 2 := by
  simp [marginal]

-- Agent 0 swaps the two objects below 0. Bounded invariance protects agent 1's share too.
example (f : Mechanism market) (h : IsBoundedlyInvariant f) :
    marginal (f profile) 1 (some 0) =
      marginal (f (Function.update profile 0 (ranking (Equiv.swap 1 2)))) 1 (some 0) := by
  have top (e : Equiv.Perm (Fin 3)) (he : e 0 = 0) :
      upperContour (ranking e).val (some 0) = {some 0} := by
    ext a
    rw [mem_upperContour, Finset.mem_singleton]
    cases a with
    | none => exact or_iff_left_of_imp False.elim
    | some b =>
      change (_ ∨ e b < e 0) ↔ _
      rw [he]
      exact or_iff_left_of_imp fun h => absurd h (Fin.not_lt_zero _)
  refine h profile 0 (ranking (Equiv.swap 1 2)) 0 ?_ ?_ 1
  · exact (top _ (by decide)).trans (top (Equiv.refl _) rfl).symm
  · rw [show profile 0 = ranking (Equiv.refl _) from rfl, top _ rfl]
    simp [StrictTotalOrder.irrefl]

end MathlibExtTest.GameTheory.Matching.AcceptableAssignment
