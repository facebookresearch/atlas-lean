/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Anchors
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# One small triangle with two distant vertices

The triangle removes exactly two units of doubled area. Check acceptance
at equality and rejection one unit above it.
-/

open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization
open MetaMathlibExt.Complexity.NPComplete
open MinimumAreaPolygonalization (MinimumAreaPolygonalizationInstance WellFormed coord point)
open Anchors (B)
open Boundary

noncomputable section

private def frame : Anchors := ⟨100, 2, 1, by norm_num, by norm_num, by norm_num⟩

private def sample (n : ℕ) : MinimumAreaPolygonalizationInstance :=
  ([((100, 0), (0, 100)), ((100, 0), (100, 0)), ((0, 0), (1, 0)),
    ((0, 0), (0, 0)), ((2, 0), (0, 0))], ((n, 0), 2))

private theorem coords (n : ℕ) : List.ofFn (coord (sample n)) =
    [(100, -100), (100, 100), (0, 1), (0, 0), (2, 0)] := by rfl

private theorem correct (n : ℕ) : WellFormed (sample n) := by
  constructor
  · rw [← List.nodup_ofFn]
    rw [coords]
    decide
  · exact Nat.zero_lt_succ _

private theorem vertices (n : ℕ) :
    (List.ofFn (point (sample n))).Perm [frame.P, frame.Q, frame.A, B, (2, 0)] := by
  let cast (p : ℤ × ℤ) : ℝ × ℝ := (p.1, p.2)
  change (List.ofFn (cast ∘ coord (sample n))).Perm _
  rw [← List.map_ofFn, coords]
  norm_num [cast, frame, Anchors.P, Anchors.Q, Anchors.A, B]

private theorem inside : ∀ x ∈ [(2, 0)], frame.Inside x := by
  simp [Anchors.Inside, frame]

private theorem triangle : Clear (edges [B, frame.A, (2, 0)]) := by
  rw [edges_cons, path, path, path]
  intro e he f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he hf
  rcases he with rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl <;>
    try exact Or.inl rfl
  all_goals
    right; right
    rintro z ⟨s, t, _, _, h, rfl⟩ ⟨u, v, _, _, h', heq⟩
    simp only [frame, Anchors.A, B, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, Prod.ext_iff] at heq ⊢
    first
    | exact ⟨Or.inl ⟨by linarith, by linarith⟩, Or.inr ⟨by linarith, by linarith⟩⟩
    | exact ⟨Or.inr ⟨by linarith, by linarith⟩, Or.inl ⟨by linarith, by linarith⟩⟩

example : MaximumAreaPolygonalizationFeasible (sample 20098) := by
  apply (frame.feasible_iff (correct _) (vertices _) inside
    (t := 2) (by norm_num [frame, Anchors.Room])
    (by norm_num [frame, Anchors.target, sample, QuadraticProgramming.ratVal])).mpr
  exact ⟨_, List.Perm.refl _, triangle, by
    norm_num [edges_cons, path, total, term, frame, Anchors.A, B]⟩

example : ¬ MaximumAreaPolygonalizationFeasible (sample 20099) := by
  rw [frame.feasible_iff (correct _) (vertices _) inside
    (t := 1) (by norm_num [frame, Anchors.Room])
    (by norm_num [frame, Anchors.target, sample, QuadraticProgramming.ratVal])]
  rintro ⟨r, hp, _, ht⟩
  rw [List.perm_singleton.mp hp] at ht
  norm_num [edges_cons, path, total, term, frame, Anchors.A, B] at ht

end
