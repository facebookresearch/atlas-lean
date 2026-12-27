/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SmoothThrackleDrawing

open Set
open MathlibExt.Geometry

variable {V : Type*} {G : SimpleGraph V} {D : SmoothPlaneDrawing G}

/-- Finite graphs with at most one edge have no distinct edge pair to constrain. -/
example [Finite V] [Subsingleton G.edgeSet] : D.IsThrackle := by
  refine ⟨inferInstance, ?_⟩
  intro e f hef
  exact (hef (Subsingleton.elim e f)).elim

/-- Already meeting at an endpoint prevents a further meeting at an interior parameter. -/
example (h : D.IsThrackle) {e f : G.edgeSet} (hef : e ≠ f)
    (hends : D.curve e 0 = D.curve f 1) {t s : ℝ} (ht : t ∈ Ioo 0 1) (hs : s ∈ Icc 0 1) :
    D.curve e t ≠ D.curve f s := by
  intro hmeet
  have htClosed : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have hstart : D.curve e 0 ∈ D.trace e ∩ D.trace f :=
    ⟨⟨0, by simp, rfl⟩, ⟨1, by simp, hends.symm⟩⟩
  have hinter : D.curve e t ∈ D.trace e ∩ D.trace f :=
    ⟨⟨t, htClosed, rfl⟩, ⟨s, hs, hmeet.symm⟩⟩
  have ht0 : t = 0 := D.curve_injOn e htClosed (by simp) (h.eq_of_mem_inter hef hinter hstart)
  exact (ne_of_gt ht.1) ht0

/-- Even the only meeting cannot be tangent: the rule rejects shared endpoint directions. -/
example {e f : G.edgeSet} (hef : e ≠ f) (hends : D.curve e 0 = D.curve f 1)
    (htan : D.tangentDirection e 0 = D.tangentDirection f 1) : ¬D.IsThrackle := by
  intro h
  exact h.tangentDirection_ne_of_meeting hef (by simp) (by simp) hends htan
