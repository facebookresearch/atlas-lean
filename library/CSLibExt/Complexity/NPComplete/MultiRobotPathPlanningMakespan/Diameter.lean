/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiRobotPathPlanningMakespan.Slides
import CSLibExt.Complexity.NPComplete.MultiRobotPathPlanningMakespan.Hole
import CSLibExt.Complexity.NPComplete.MultiRobotPathPlanningMakespan.Cycles
import Mathlib.Tactic.Ring

/-!
# Bounding the number of slides

Follow a loop at the initial occupied set and then a short alignment of the occupied sets.
The number of holes in this component determines which loop bound applies.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiRobotPathPlanningMakespan

open Equiv

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {B : Finset V}

private theorem full {p : Perm B} {n} (hp : Slides G B B p n) (h : B.card = Fintype.card V) :
    p = 1 := by
  have aux {C D : Finset V} {e : C ≃ D} {m} (he : Slides G C D e m)
      (hc : C.card = Fintype.card V) (x : C) : (e x : V) = x := by
    induction he with
    | nil => rfl
    | slide e _ _ dst _ => exact (dst (by rw [Finset.eq_univ_of_card _ hc]; simp)).elim
    | @append C D E f g _ _ _ _ ih₁ ih₂ =>
      have eq : D.card = C.card := by simpa using Fintype.card_congr f.symm
      exact (ih₂ (eq.trans hc) (f x)).trans (ih₁ hc x)
    | @reverse C D f _ _ ih =>
      have eq : C.card = D.card := by simpa using Fintype.card_congr f
      simpa using (ih (eq.trans hc) (f.symm x)).symm
  exact Perm.ext fun x => Subtype.ext (aux hp h x)

private theorem loop_cost (hG : G.Connected) {p : Perm B} {n} (hp : Slides G B B p n) :
    Within G B B p (10 ^ 8 * (Fintype.card V + 1) ^ 8) := by
  have le := B.card_le_univ
  by_cases h : B.card = Fintype.card V
  · rw [full hp h]; exact ⟨0, Nat.zero_le _, .nil B⟩
  by_cases h₁ : B.card + 1 = Fintype.card V
  · exact (one_hole hG h₁ hp).mono (by ring_nf; omega)
  rcases many_holes (B := B) hG (by omega) hp with hr | hr
  · exact hr.mono (by ring_nf; omega)
  refine ((sort_exchanges hr).realize (d := 10 * (Fintype.card V + 1) ^ 4)
    (fun _ hg => exchange_cost hG hg)).mono ?_
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2
    (Nat.pow_le_pow_left (Nat.add_le_add_right le 1) 2))).trans ?_
  ring_nf
  omega

/-- A realizable transport on a connected graph with `n` vertices can be made in at most
`10 ^ 9 * (n + 1) ^ 10` slides, regardless of the number of tokens. -/
public theorem component_bound : ComponentBound := by
  intro V _ _ G hG B C e n he
  obtain ⟨f, k, hk, hf⟩ := align (B := B) (C := C) hG (by simpa using Fintype.card_congr e)
  have loop := loop_cost hG (he.append hf.reverse)
  have path := loop.append (show Within G B C f (Fintype.card V ^ 2) from ⟨k, hk, hf⟩)
  rw [trans_assoc, symm_trans_self, trans_refl] at path
  exact path.mono (by ring_nf; omega)

end MetaMathlibExt.Complexity.NPComplete.MultiRobotPathPlanningMakespan
