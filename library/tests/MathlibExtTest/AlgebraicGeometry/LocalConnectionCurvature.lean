/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.LocalConnectionCurvature

open MathlibExt.AlgebraicGeometry SmoothHarmonicBundleGeometry HarmonicChernWeilFormulas
open scoped Matrix.Norms.Elementwise ContDiff Topology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}
  {A : E → E →L[ℝ] Matrices r} {x : E}

example (u v : E) : localCurvature (fun _ => (0 : E →L[ℝ] Matrices r)) x u v = 0 := by
  simp [localCurvature]

example (h : ContDiff ℝ ∞ A) (u v w : E) :
    ∃ B : E → E →L[ℝ] Matrices r, localCurvature B x u v = localCurvature A x u v ∧
      fderiv ℝ (fun y => localCurvature B y v w) x u +
      fderiv ℝ (fun y => localCurvature B y w u) x v +
      fderiv ℝ (fun y => localCurvature B y u v) x w = 0 := by
  obtain ⟨B, Q, h0, h1, hs⟩ := exists_normal_connection (x := x)
    (Filter.Eventually.of_forall fun y => h.contDiffAt (x := y))
  obtain ⟨hb, _, _, _, he⟩ := hs.self_of_nhds
  exact ⟨B, by simpa [h1] using he u v, localCurvature_cyclic hb h0 u v w⟩
