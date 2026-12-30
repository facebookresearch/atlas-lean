/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.InscribedRegularOctahedron
import Mathlib.Tactic

open scoped Manifold ContDiff
namespace MathlibExt.Geometry.InscribedRegularOctahedronWanted

example : Opposite 0 1 ∧ Opposite 3 2 ∧ Opposite 4 5 ∧ ¬Opposite 1 2 := by
  norm_num [Opposite]

example (x : EuclideanSpace ℝ (Fin 3)) :
    ¬IsRegularOctahedron (fun _ => x) := by
  rintro ⟨s, hs, h⟩
  have he := (h 0 2 (by decide)).2 (by norm_num [Opposite])
  rw [dist_self] at he
  exact hs.ne he

example (f : Sphere2 → EuclideanSpace ℝ (Fin 3))
    (hf : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f) :
    ∃ p : Fin 6 → EuclideanSpace ℝ (Fin 3),
      (∀ i, ∃ z : Sphere2, f z = p i) ∧ Function.Injective p := by
  obtain ⟨p, hp, s, hs, h⟩ := conjecture_holds f hf
  refine ⟨p, hp, fun i j hij => ?_⟩
  by_contra hne
  have hd : 0 < dist (p i) (p j) := by
    by_cases ho : Opposite i j
    · rw [(h i j hne).1 ho]
      positivity
    rw [(h i j hne).2 ho]
    exact hs
  exact hd.ne' (dist_eq_zero.mpr hij)

end MathlibExt.Geometry.InscribedRegularOctahedronWanted
