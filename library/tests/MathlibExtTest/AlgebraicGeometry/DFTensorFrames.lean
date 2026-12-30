/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DFTensorFrames

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry
open AlgebraicLineBundleFamilies GeometricHiggsFamilies NativeTensorComparisons

universe u

example {X : Scheme.{u}} {L M N : X.Modules}
    {s : Γ(L, ⊤)} {t : Γ(M, ⊤)} {u : Γ(N, ⊤)}
    (hs : IsFrameOn s ⊤) (ht : IsFrameOn t ⊤) (hu : IsFrameOn u ⊤) :
    IsFrameOn ((tensorAssociator X L M N).hom.app ⊤
      (localTensor _ N ⊤ (localTensor L M ⊤ s t) u)) ⊤ := by
  rw [TestSection.localTensor_assoc]
  exact TestSection.frame_tensor hs (TestSection.frame_tensor ht hu)
