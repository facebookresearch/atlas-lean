/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.Instances.Real
public import MathlibExt.Geometry.Manifold.LocallyPathConnected

@[expose] public section

open scoped Manifold

namespace MathlibExtTest.Geometry.Manifold.LocallyPathConnected

-- The closed half-space is locally path-connected, as the model space of a model with corners.
example : LocallyPathConnectedSpace (EuclideanHalfSpace 2) :=
  (𝓡∂ 2).locallyPathConnectedSpace

-- A closed interval, charted over the half-line, is locally connected.
example : LocallyConnectedSpace (Set.Icc (0 : ℝ) 1) :=
  (𝓡∂ 1).locallyConnectedSpace_of_chartedSpace (Set.Icc (0 : ℝ) 1)

-- Any charted space over a real model space is locally path-connected.
example {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M] :
    LocallyPathConnectedSpace M :=
  I.locallyPathConnectedSpace_of_chartedSpace M

-- Any charted space over a complex model space is locally path-connected, the model vector space
-- being a real normed space by restriction of scalars.
example {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H]
    (I : ModelWithCorners ℂ E H) [TopologicalSpace M] [ChartedSpace H M] :
    LocallyPathConnectedSpace M :=
  I.locallyPathConnectedSpace_of_chartedSpace M

end MathlibExtTest.Geometry.Manifold.LocallyPathConnected
