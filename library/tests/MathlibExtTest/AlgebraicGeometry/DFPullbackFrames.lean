/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DFPullbackFrames

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections

universe u

-- A base frame gives a trivialization over any smaller open on the source.
example {X Y : Scheme.{u}} (f : Y ⟶ X) {L : X.Modules} {U : X.Opens} {V : Y.Opens}
    (h : V ≤ f ⁻¹ᵁ U) (s : Γ(L, U)) (hs : IsFrameOn s U) :
    IsIso (sectionOver (localPullbackOn f L U V h s)) :=
  (frame_iff_sectionOver _).mp (frame_localPullbackOn f h hs)
