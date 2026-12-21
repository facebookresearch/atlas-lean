/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FeedbackEvenKernel
import Mathlib.Tactic

/-! # Feedback: legal replies, both immediate wins, and length-two cycles -/

open Finset SimpleGraph MathlibExt.GameTheory.FeedbackEvenKernel
open scoped Sym2

-- The extra edge 2--3 creates a triangle; the two kernel vertices have odd degree three.
private def edges : Finset (Sym2 (Fin 5)) :=
  {s(0, 2), s(0, 3), s(0, 4), s(1, 2), s(1, 3), s(1, 4), s(2, 3)}
private def board := fromEdgeSet (↑edges : Set (Sym2 (Fin 5)))
private instance : DecidableRel board.Adj := fun _ _ =>
  inferInstanceAs (Decidable ((fromEdgeSet (↑edges : Set (Sym2 (Fin 5)))).Adj _ _))

example : ¬ Wins id (0 : Fin 5) board.edgeFinset 0 := by
  apply even_kernel_second board 0 {0, 1} (by decide)
  · decide
  · simp only [Nat.even_iff]; decide

-- Landing at the start wins even though an unused edge still goes from the start to 2.
example :
    let F : Finset (Sym2 (Fin 3)) := {s(0, 1), s(0, 2)}
    Wins id 0 F 1 ∧ Finishes id 0 (F.erase s(0, 1)) 0 ∧ ¬ Finishes id 1 (F.erase s(0, 1)) 0 := by
  dsimp only
  refine ⟨?_, Or.inl rfl, ?_⟩
  · rw [Wins.eq_def]
    exact ⟨s(0, 1), by decide, 0, Sym2.eq_swap, Or.inl (Or.inl rfl)⟩
  · exact fun h => h.elim (by decide) (fun hi => hi ⟨s(0, 2), by decide, 2, rfl⟩)

-- A single-edge traversal wins by isolation, without returning to the start.
example : Wins id false ({s(false, true)} : Finset (Sym2 Bool)) false := by
  rw [Wins.eq_def]
  refine ⟨_, mem_singleton_self _, true, rfl, Or.inl (Or.inr ?_)⟩
  simp

-- Collapsing parallel labels before counting can invalidate the simple-graph criterion.
-- On 0--1==2 the middle vertex has two distinct neighbors in {0,2} but three incident labels.
-- From 0, the first player wins by isolating the middle vertex on the third traversal.
private def pathEnds (e : Fin 3) : Sym2 (Fin 3) := if e = 0 then s(0, 1) else s(1, 2)

example :
    let K : Finset (Fin 3) := {0, 2}
    (∀ x ∈ K, ∀ y ∈ K, ∀ e, pathEnds e ≠ s(x, y)) ∧
    (∀ w ∉ K, (K.filter (fun z => ∃ e, pathEnds e = s(w, z))).card = 2) ∧
    Wins pathEnds 0 univ 0 := by
  refine ⟨by decide, by decide, ?_⟩
  rw [Wins.eq_def]
  refine ⟨0, mem_univ _, 1, rfl, Or.inr ?_⟩
  rw [Wins.eq_def]
  rintro ⟨f, hf, z, hfz, h⟩
  obtain ⟨hne, a, ha, step, last⟩ := (by decide : ∀ f ∈ (univ : Finset (Fin 3)).erase 0,
    ∀ z, pathEnds f = s(1, z) → z ≠ 0 ∧ ∃ a ∈ (univ.erase 0).erase f,
      pathEnds a = s(z, 1) ∧ (((univ.erase 0).erase f).erase a : Finset (Fin 3)) = ∅) f hf z hfz
  rcases h with finish | noWin
  · exact finish.elim hne (fun h' => h' ⟨a, ha, 1, step⟩)
  · apply noWin
    rw [Wins.eq_def]
    exact ⟨a, ha, 1, step, Or.inl (Or.inr (by simp [last]))⟩

-- A translated start on an odd-by-odd non-bipartite torus is covered by the common divisor.
example (start : ZMod 5 × ZMod 15) : ¬ Wins (torusEnds 5 15) start univ start :=
  torus_second (by decide) (by decide) (by decide) start

-- In the horizontal 2-cycle the labels based at 0 and 1 share endpoints, but crossing the
-- first does not erase the second. It gives a legal immediate return on the second turn.
example :
    let a : ZMod 2 × ZMod 10 := (0, 7)
    let b : ZMod 2 × ZMod 10 := (1, 7)
    let p := torusEnds 2 10
    p (.inl a) = p (.inl b) ∧ ¬ Wins p a univ a ∧ Wins p a (univ.erase (.inl a)) b := by
  dsimp only
  refine ⟨by decide, torus_second (by decide) (by decide) (by decide) _, ?_⟩
  rw [Wins.eq_def]
  exact ⟨.inl (1, 7), by decide, (0, 7), by decide, Or.inl (Or.inl rfl)⟩
