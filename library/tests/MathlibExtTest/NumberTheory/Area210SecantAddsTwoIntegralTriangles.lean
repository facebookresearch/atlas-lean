/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Area210SecantAddsTwoIntegralTriangles

open MetaMathlibExt WeierstrassCurve.Affine

example : let W := (WeierstrassCurve.congruentNumberCurve (210 : ℚ)).toAffine
    ∃ (h : W.Nonsingular 1260 44100) (k : W.Nonsingular 525 11025) (j : W.Nonsingular 240 1800),
      Point.some 1260 44100 h + Point.some 525 11025 k = Point.some 240 1800 j := by
  obtain ⟨p,q,s,H,_⟩ := area_210_secant_adds_two_integral_triangles
  exact ⟨p,q,s,H⟩
