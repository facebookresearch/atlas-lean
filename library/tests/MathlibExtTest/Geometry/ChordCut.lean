/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.ChordCut
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.NormNum

open Set ChordCut

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

-- Identify the endpoints as in the polygon parametrization in SimplePolygonComplementComponents.
example (f : ℝ → Plane) (h : once f) :
    ∃ g : Circle → Plane, Continuous g ∧ Function.Injective g ∧ range g = f '' Icc 0 2 := by
  have : Fact (0 < (2 : ℝ)) := ⟨zero_lt_two⟩
  let u := AddCircle.homeomorphCircle (two_ne_zero : (2 : ℝ) ≠ 0)
  have hi : InjOn f (Ico 0 (0 + 2)) := by simpa using h.2.2
  refine ⟨AddCircle.liftIco 2 0 f ∘ u.symm,
    (AddCircle.liftIco_zero_continuous h.2.1 h.1).comp u.symm.continuous,
    (hi.injective.comp (AddCircle.equivIco 2 0).injective).comp u.symm.injective, ?_⟩
  rw [u.symm.surjective.range_comp, AddCircle.liftIco,
    (AddCircle.equivIco (2 : ℝ) 0).surjective.range_comp, range_domRestrict, zero_add,
    ← insert_right_Ico (zero_le_two : (0 : ℝ) ≤ 2), image_insert_eq, ← h.2.1]
  have hm : f 0 ∈ f '' Ico 0 2 := ⟨0, ⟨le_rfl, zero_lt_two⟩, rfl⟩
  exact (insert_eq_of_mem hm).symm

-- Going out and back along the same arc is not a once-around traversal.
example (a : ℝ → Plane) : ¬ once (join a a) := by
  intro h
  have he : join a a (1 / 2) = join a a (3 / 2) := by norm_num [join]
  have := h.2.2 (by norm_num : (1 / 2 : ℝ) ∈ Ico 0 2) (by norm_num) he
  norm_num at this

-- Test both cuts of the region between the arcs y = ±x(1 - x).
private noncomputable def arc (s t : ℝ) : Plane := !₂[t, s * t * (1 - t)]

private noncomputable def chord : ℝ → Plane := AffineMap.lineMap !₂[0, 0] !₂[1, 0]

example (F U V : Set Plane) (h : jordan F (join (arc 1) (arc (-1))))
    (hi : openSegment ℝ (!₂[0, 0] : Plane) !₂[1, 0] ⊆ interior F)
    (hu : jordan U (join (arc 1) chord)) (hv : jordan V (join (arc (-1)) chord)) :
    per (join (arc 1) chord) ≤ per (join (arc 1) (arc (-1))) ∧
    per (join (arc (-1)) chord) ≤ per (join (arc 1) (arc (-1))) := by
  have hn : (!₂[0, 0] : Plane) ≠ !₂[1, 0] := by
    intro e
    have := congrArg (fun x : Plane ↦ x 0) e
    norm_num at this
  have ends (s : ℝ) : arc s 0 = !₂[0, 0] ∧ arc s 1 = !₂[1, 0] := by simp [arc]
  have applyCut (G : Set Plane) (c : ℝ → Plane) :=
    regions F G (arc 1) (arc (-1)) c _ _ hn (ends 1).1 (ends (-1)).1 (ends 1).2 (ends (-1)).2 h hi
  exact ⟨(applyCut U _ (Or.inl rfl) hu).2.2, (applyCut V _ (Or.inr rfl) hv).2.2⟩
