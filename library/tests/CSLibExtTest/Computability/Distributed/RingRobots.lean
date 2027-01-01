/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Distributed.RingRobots
import Mathlib.Tactic.FinCases

/-! # A pending observation goes stale on a four-site ring -/

namespace Cslib.Distributed.RingRobots.Tests

open Cslib.Logic.PresburgerQEWanted

-- The lone robot can move when the other two are together at the antipodal site.
private def test : PresburgerQF 3 :=
  .imp (.imp (.eq (.var (.inr 0)) (.var (.inr 2)))
    (.imp (.eq (.var (.inr 1)) (.func .zero Fin.elim0)) .falsum)) .falsum

private theorem accepts_iff (a b c : ℕ) : Accepts test [a, b, c] ↔ a = c ∧ b = 0 := by
  change (¬ (a = c → b = 0 → False)) ↔ _
  simp

private theorem gaps {a b n : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (h : Accepts test [a, b - a, n - b] ∨ Accepts test (opposite [a, b - a, n - b])) :
    [a, b - a, n - b] = opposite [a, b - a, n - b] ∧ a = b ∧ a < n := by
  by_cases hc : n - b = 0
  · by_cases hd : b - a = 0
    · simp [opposite, hc, hd, ha.ne', accepts_iff] at h
    · simp [opposite, hc, hd, accepts_iff] at h
  · simp [opposite, hc, accepts_iff] at h
    have he : a = n - b := by omega
    simp [opposite, he.symm, ha.ne']
    omega

variable {n : ℕ} [NeZero n]

private theorem enabled (x : Fin 3 → ZMod n) (i j l : Fin 3)
    (he : (List.finRange 3).erase i = [j, l])
    (h : Accepts test (view x i) ∨ Accepts test (opposite (view x i))) :
    view x i = opposite (view x i) ∧ x j = x l ∧ x i ≠ x j := by
  let d (r : Fin 3) := if (x r - x i).val = 0 then n else (x r - x i).val
  have pos (r : Fin 3) : 0 < d r := by
    unfold d
    split
    · exact NeZero.pos n
    · omega
  have raw (r : Fin 3) (hr : d r < n) : d r = (x r - x i).val ∧ x i ≠ x r := by
    unfold d at hr ⊢
    split at hr
    · exact (lt_irrefl _ hr).elim
    · rename_i hne
      exact ⟨ite_eq_right hne, fun e => hne (by simp [e])⟩
  let ends := [d j, d l].mergeSort ++ [n]
  have hv : view x i = ends.zipWith (· - ·) (0 :: ends) := by
    unfold view
    rw [he]
    rfl
  rw [hv] at h ⊢
  unfold ends at h ⊢
  simp only [List.mergeSort_pair, decide_eq_true_eq] at h ⊢
  split at h
  · rename_i hle
    simp only [hle, ↓reduceIte]
    obtain ⟨hs, eq, lt⟩ := gaps (pos j) hle h
    have hj := raw j lt
    have hl := raw l (eq ▸ lt)
    rw [hj.1, hl.1] at eq
    exact ⟨hs, sub_left_inj.mp (ZMod.val_injective n eq), hj.2⟩
  · rename_i hlt
    obtain ⟨_, eq, _⟩ := gaps (pos l) (le_of_not_ge hlt) h
    exact (hlt eq.symm.le).elim

private def protocol : Protocol 3 where
  positive := by decide
  test := test
  symmetry := by
    intro n _ _ x i h _
    fin_cases i
    · exact (enabled x 0 1 2 rfl (.inl h)).1
    · exact (enabled x 1 0 2 rfl (.inl h)).1
    · exact (enabled x 2 0 1 rfl (.inl h)).1

private theorem unique : IsUniquelySequentializable protocol := by
  intro n _ _ x i j a b ha hne hb hne'
  have active (r : Fin 3) (d : ℤ) (h : Permits protocol.test (view x r) d) (hd : d ≠ 0) :
      Accepts test (view x r) ∨ Accepts test (opposite (view x r)) := by
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact (hd h).elim
  have hi := active i a ha hne
  have hj := active j b hb hne'
  have h0 := fun h => (enabled x 0 1 2 rfl h).2
  have h1 := fun h => (enabled x 1 0 2 rfl h).2
  have h2 := fun h => (enabled x 2 0 1 rfl h).2
  fin_cases i <;> fin_cases j <;> first | rfl | grind

-- Robot 1 looks, then robot 0 looks and moves clockwise. Robot 1 remains pending.
example : ∀ d, Permits protocol.test [2, 2, 0] d ↔ d = 0 := by
  let s : State 3 4 := ⟨![0, 2, 2], fun _ => [99], fun _ => false⟩
  have start := Relation.ReflTransGen.single (Step.look (p := protocol) (s := s) 1 rfl)
  have both := start.tail (.look 0 rfl)
  have move : Permits protocol.test (view s.pos 0) 1 := by
    have hv : view s.pos 0 = [2, 0, 2] := by
      unfold view
      rw [show (List.finRange 3).erase 0 = [1, 2] by decide]
      simp only [List.map_cons, List.map_nil, List.mergeSort_pair]
      decide
    rw [hv]
    exact .inl ⟨(accepts_iff _ _ _).mpr ⟨rfl, rfl⟩, rfl⟩
  have done := both.tail (.move 0 rfl 1 move)
  have saved : view s.pos 1 = [2, 2, 0] := by
    unfold view
    rw [show (List.finRange 3).erase 1 = [0, 2] by decide]
    simp only [List.map_cons, List.map_nil, List.mergeSort_pair]
    decide
  rw [← saved]
  intro d
  refine stale_view_permits_iff unique (by decide) (fun _ => rfl) done 1 rfl ?_ d
  change view s.pos 1 ≠ view _ 1
  rw [saved]
  unfold view
  rw [show (List.finRange 3).erase 1 = [0, 2] by decide]
  simp only [List.map_cons, List.map_nil, List.mergeSort_pair]
  decide

example : opposite [1, 0, 3, 0, 0] = [3, 0, 1, 0, 0] := by decide

end Cslib.Distributed.RingRobots.Tests
