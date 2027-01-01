/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.FiniteSphereTracks
import Mathlib.Tactic

noncomputable section
open Set Metric SphereTracks
open scoped unitInterval

-- Two times with the same initial map need not give equal maps, but at every protected
-- point both evaluations stay equal, regardless of the parameter or prescribed track.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type*} [TopologicalSpace Y] (a : sphere (0 : E) 1)
    {U : Set (sphere (0 : E) 1)} (hu : IsOpen U) (ha : a ∈ U)
    (f : C(I × sphere (0 : E) 1, Y)) (k : C(I × I, Y)) (h : ∀ w, k (0, w) = f (w, a)) :
    ∃ F : C((I × I) × sphere (0 : E) 1, Y), (∀ t w, F ((t, w), a) = k (t, w)) ∧
      ∀ t u w x, x ∉ U → F ((t, w), x) = F ((u, w), x) := by
  obtain ⟨F, _, Fa, Fo⟩ := tracks {a} (finite_singleton _) hu (singleton_subset_iff.mpr ha) f
    (fun _ ↦ k) (fun p w ↦ by rw [mem_singleton_iff.mp p.property]; exact h w)
  exact ⟨F, fun t w ↦ Fa t w ⟨a, mem_singleton a⟩,
    fun t u w x hx ↦ (Fo t w x hx).trans (Fo u w x hx).symm⟩

end
