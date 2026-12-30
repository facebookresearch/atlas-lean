/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module


import MathlibExt.Combinatorics.SimpleGraph.PlanarGrid.Fan
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

open SimpleGraph SimpleGraph.PlanarGrid
open MathlibExt.GraphTheory.OpenGardenProblem46634Wanted.Jung renaming ori' → turn

example : Inside (mix (0, 0) (1/2, 1/2) (1/2)) := by
  norm_num [Inside, mix, ray]

example : Sector corner ⊤ 0 1 2 := by
  refine ⟨by decide, by decide, by norm_num [corner, turn], ?_⟩
  intro w hw h k
  fin_cases w <;> simp [corner, turn] at *

example {V : Type*} [Finite V] {G : SimpleGraph V} (h : G.IsPlanar) :
    ∃ (p : WithFrame V → Point) (H : SimpleGraph (WithFrame V)),
      (∀ v : V, Surround p H (.inl v)) ∧ H.Adj (.inr 0) (.inr 1) := by
  obtain ⟨p, H, hf, hs, _⟩ := framed_completion h
  exact ⟨p, H, hf.surround hs, hf.adjacent hs (by decide)⟩

example {V : Type*} [Finite V] {G : SimpleGraph V} {p : V → Point} {v : V}
    (hs : Surround p G v) (hg : General p) (h : Function.Injective fun i => (p i).2) :
    ∃! e : V × V, Jump p G (fun i => (p i).2) v e.1 e.2 := by
  have e : height p (1,0) = fun i => (p i).2 := by funext i; simp [height, det2]
  rw [← e] at h ⊢
  exact hs.one_jump hg _ (by simp) h
