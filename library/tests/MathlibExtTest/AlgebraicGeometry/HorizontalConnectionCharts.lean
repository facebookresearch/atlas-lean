/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.HorizontalConnectionCharts
import MathlibExt.AlgebraicGeometry.FlatBundleMonodromyNativeFlatHorizontalLocallyConstant

open MathlibExt.AlgebraicGeometry SmoothHarmonicBundleGeometry HorizontalCharts
open scoped Matrix Matrix.Norms.Elementwise

example {r : ℕ} (m n : Matrices r) (e : FiberCoordinates r) :
    matrixMulVec r (m * n) e = matrixMulVec r m (matrixMulVec r n e) :=
  (Matrix.mulVec_mulVec e m n).symm

example (e : FiberCoordinates 0) : matrixMulVec 0 (1 : Matrices 0) e = e :=
  Matrix.one_mulVec e

open KahlerClassGeometry
open Filter Topology
open scoped Manifold ContDiff

example {n r : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] {B : SmoothComplexBundle n M r}
    (A : SmoothConnection B) (hA : IsFlat B A) (x : M) (e : FiberCoordinates r) :
    ∃ f : M → FiberCoordinates r, f x = e ∧ ∀ᶠ y in 𝓝 x,
      HorizontalAt A (B.core.indexAt x) f y :=
  frame_exists A _ hA x (B.core.mem_baseSet_at x) e
