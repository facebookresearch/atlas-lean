/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.GameTree.AlphaBeta

/-!
# Alpha-beta pruning costs no more on a narrower window

`CSLibExt.Algorithms.Lean.GameTree.AlphaBeta` defines alpha-beta pruning `alphaBeta p a b t` on a
finite game tree, charging one unit per leaf evaluated, proves it correct (`alphaBeta_spec`) and
bounds its cost by the number of leaves (`alphaBeta_time_le`). This file compares two windows: for
`a ≤ a' ≤ b' ≤ b`, the search with the window `[a', b']` evaluates no more leaves than the search
with `[a, b]` (`alphaBeta_time_le_alphaBeta_time`). In particular every window `[a', b']` with
`a' ≤ b'` costs no more than the full window `[⊥, ⊤]`.

## Implementation notes

The proof is a mutual induction over trees and lists of children, following the two scans of
`alphaBetaList`. After the first child, the wide run cuts off only if the narrow run does, and if
the narrow run does not cut off, its new bound stays inside the wide run's new window, so the
induction hypothesis applies to the remaining children. Both facts compare the two results for the
child with its minimax value through `alphaBeta_spec` at the two windows. Correctness is stated
for bounded linear orders, so this file assumes one too.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.AlphaBeta

open Cslib.Algorithms.Lean

universe u

variable {α : Type u} [LinearOrder α]

-- Two values with the same clamp to `[a, b]`, `a < b`, lie on the same side of each end of the
-- window, and are equal when the first lies strictly inside it.
private theorem clamp_facts {a b x y : α} (hab : a < b)
    (h : max a (min b x) = max a (min b y)) :
    (b ≤ x → b ≤ y) ∧ (x ≤ a → y ≤ a) ∧ (a < x → x < b → x = y) := by
  simp only [max_def, min_def] at h
  refine ⟨fun hx => ?_, fun hx => ?_, fun hx hx' => ?_⟩ <;> split_ifs at h <;> order

-- The maximizer's scan after one child: with the child's values `v` on the wide window `[a, b]`
-- and `v'` on the narrow window `[a', b']`, both clamping like its minimax value `m`, a cutoff on
-- the wide window forces one on the narrow window, and without a cutoff on the narrow window its
-- new lower bound is at least the wide one.
private theorem max_step {a a' b' b v v' m : α} (h1 : a ≤ a') (h3 : b' ≤ b)
    (hw : max a (min b v) = max a (min b m)) (hn : max a' (min b' v') = max a' (min b' m)) :
    (b ≤ max a v → b' ≤ max a' v') ∧ (max a' v' < b' → max a v ≤ max a' v') := by
  constructor
  · intro hcut
    rcases le_or_gt b' a' with h | hab'
    · exact h.trans (le_max_left _ _)
    have hab : a < b := h1.trans_lt (hab'.trans_le h3)
    have hv : b ≤ v := by
      rcases le_max_iff.mp hcut with h | h
      · exact absurd h (not_le.mpr hab)
      · exact h
    have hm : b ≤ m := (clamp_facts hab hw).1 hv
    exact ((clamp_facts hab' hn.symm).1 (h3.trans hm)).trans (le_max_right _ _)
  · intro hnc
    have hab' : a' < b' := (le_max_left _ _).trans_lt hnc
    have hv' : v' < b' := (le_max_right _ _).trans_lt hnc
    have hab : a < b := h1.trans_lt (hab'.trans_le h3)
    rcases le_or_gt v a with hva | hav
    · exact (max_eq_left hva).trans_le (h1.trans (le_max_left _ _))
    rcases le_or_gt b v with hbv | hvb
    · have hm : b ≤ m := (clamp_facts hab hw).1 hbv
      exact absurd ((clamp_facts hab' hn.symm).1 (h3.trans hm)) (not_le.mpr hv')
    have hvm : v = m := (clamp_facts hab hw).2.2 hav hvb
    rw [max_eq_right hav.le, hvm]
    rcases le_or_gt m a' with hma | ham
    · exact hma.trans (le_max_left _ _)
    have hmb : m < b' := lt_of_not_ge fun h =>
      absurd ((clamp_facts hab' hn.symm).1 h) (not_le.mpr hv')
    exact ((clamp_facts hab' hn.symm).2.2 ham hmb).le.trans (le_max_right _ _)

-- The minimizer's scan after one child, symmetrically: a cutoff on the wide window forces one on
-- the narrow window, and without a cutoff on the narrow window its new upper bound is at most the
-- wide one.
private theorem min_step {a a' b' b v v' m : α} (h1 : a ≤ a') (h3 : b' ≤ b)
    (hw : max a (min b v) = max a (min b m)) (hn : max a' (min b' v') = max a' (min b' m)) :
    (min b v ≤ a → min b' v' ≤ a') ∧ (a' < min b' v' → min b' v' ≤ min b v) := by
  constructor
  · intro hcut
    rcases le_or_gt b' a' with h | hab'
    · exact (min_le_left _ _).trans h
    have hab : a < b := h1.trans_lt (hab'.trans_le h3)
    have hv : v ≤ a := by
      rcases min_le_iff.mp hcut with h | h
      · exact absurd h (not_le.mpr hab)
      · exact h
    have hm : m ≤ a := (clamp_facts hab hw).2.1 hv
    exact (min_le_right _ _).trans ((clamp_facts hab' hn.symm).2.1 (hm.trans h1))
  · intro hnc
    have hab' : a' < b' := hnc.trans_le (min_le_left _ _)
    have hv' : a' < v' := hnc.trans_le (min_le_right _ _)
    have hab : a < b := h1.trans_lt (hab'.trans_le h3)
    rcases le_or_gt b v with hbv | hvb
    · exact (min_le_left _ _).trans (h3.trans (min_eq_left hbv).ge)
    rcases le_or_gt v a with hva | hav
    · have hm : m ≤ a := (clamp_facts hab hw).2.1 hva
      exact absurd ((clamp_facts hab' hn.symm).2.1 (hm.trans h1)) (not_le.mpr hv')
    have hvm : v = m := (clamp_facts hab hw).2.2 hav hvb
    rw [min_eq_right hvb.le, hvm]
    rcases le_or_gt b' m with hbm | hmb
    · exact (min_le_left _ _).trans hbm
    have ham : a' < m := lt_of_not_ge fun h =>
      absurd ((clamp_facts hab' hn.symm).2.1 h) (not_le.mpr hv')
    exact (min_le_right _ _).trans ((clamp_facts hab' hn.symm).2.2 ham hmb).ge

mutual
/-- **Alpha-beta pruning costs no more on a narrower window.** Let values lie in a bounded linear
order, let $t$ be a game tree, let $p$ be the player to move, and let $a \le a' \le b' \le b$ be
values. Then alpha-beta pruning run on $t$ for $p$ with the window $[a', b']$ evaluates at most as
many leaves as alpha-beta pruning run on $t$ for $p$ with the window $[a, b]$, each leaf evaluation
costing one unit. In particular, with any window $[a', b']$ such that $a' \le b'$, alpha-beta
pruning evaluates at most as many leaves as with the full window $[\bot, \top]$.

Source: derived here. -/
theorem alphaBeta_time_le_alphaBeta_time [BoundedOrder α] :
    ∀ (p : Bool) (a a' b' b : α) (t : GameTree α),
    a ≤ a' → a' ≤ b' → b' ≤ b → (alphaBeta p a' b' t).time ≤ (alphaBeta p a b t).time
  | _, _, _, _, _, .leaf _, _, _, _ => by simp [alphaBeta]
  | p, a, a', b', b, .node ts, h1, h2, h3 => by
      simp only [alphaBeta]
      exact alphaBetaList_time_le_alphaBetaList_time p a a' b' b ts h1 h2 h3

-- The same comparison for the alpha-beta scan of a list of children.
private theorem alphaBetaList_time_le_alphaBetaList_time [BoundedOrder α] :
    ∀ (p : Bool) (a a' b' b : α) (ts : List (GameTree α)),
    a ≤ a' → a' ≤ b' → b' ≤ b → (alphaBetaList p a' b' ts).time ≤ (alphaBetaList p a b ts).time
  | true, _, _, _, _, [], _, _, _ => by simp [alphaBetaList]
  | false, _, _, _, _, [], _, _, _ => by simp [alphaBetaList]
  | true, a, a', b', b, t :: ts, h1, h2, h3 => by
      have hc := alphaBeta_time_le_alphaBeta_time false a a' b' b t h1 h2 h3
      obtain ⟨hcut, hstep⟩ := max_step h1 h3 (alphaBeta_spec false a b t (h1.trans (h2.trans h3)))
        (alphaBeta_spec false a' b' t h2)
      simp only [alphaBetaList, TimeM.time_bind]
      split_ifs with hn hw hw
      · simp only [TimeM.time_pure]; omega
      · simp only [TimeM.time_pure]; omega
      · exact absurd (hcut hw) hn
      · have hnc := not_le.mp hn
        have := alphaBetaList_time_le_alphaBetaList_time true _ _ b' b ts (hstep hnc) hnc.le h3
        omega
  | false, a, a', b', b, t :: ts, h1, h2, h3 => by
      have hc := alphaBeta_time_le_alphaBeta_time true a a' b' b t h1 h2 h3
      obtain ⟨hcut, hstep⟩ := min_step h1 h3 (alphaBeta_spec true a b t (h1.trans (h2.trans h3)))
        (alphaBeta_spec true a' b' t h2)
      simp only [alphaBetaList, TimeM.time_bind]
      split_ifs with hn hw hw
      · simp only [TimeM.time_pure]; omega
      · simp only [TimeM.time_pure]; omega
      · exact absurd (hcut hw) hn
      · have hnc := not_le.mp hn
        have := alphaBetaList_time_le_alphaBetaList_time false a a' _ _ ts h1 hnc.le (hstep hnc)
        omega
end

end Cslib.Algorithms.Lean.AlphaBeta
