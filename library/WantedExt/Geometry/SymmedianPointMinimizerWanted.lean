/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.Euclidean.SymmedianPoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

namespace MathlibExt.Geometry.SymmedianPointMinimizerWanted

open scoped RealInnerProductSpace

/-- **The symmedian point minimizes the sum of squared distances to the side lines.** In a
two-dimensional real Euclidean affine space, let `A, B, C` be affinely independent, so `ABC`
is a nondegenerate triangle. For a point `X`, let `f X` be the sum of the squared distances
from `X` to the three side lines `BC`, `CA`, `AB`, where distance is `Metric.infDist` to the
affine span of the two vertices. Then `f` has exactly one minimizer `K` over the whole plane:
`f K < f X` for every `X ≠ K`. Moreover `K` lies on each of the three symmedians: at a vertex
`X` with other vertices `Y, Z`, the displacement `K -ᵥ X` is a real multiple of the reflection
of `(Y -ᵥ X) + (Z -ᵥ X)` (twice the median displacement) in the line spanned by the sum of the
two unit side directions at `X`. The minimizer is the symmedian point.

Sources: Roger A. Johnson, *Modern Geometry* (1929), §349, pp. 216–217,
https://archive.org/details/bwb_P9-AFM-481; Wikipedia, *Lemoine point*,
https://en.wikipedia.org/w/index.php?title=Lemoine_point&oldid=1300801495. -/
theorem_wanted symmedianPointMinimizer_wanted
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P]
    (hdim : Module.finrank ℝ V = 2) (A B C : P)
    (hABC : AffineIndependent ℝ ![A, B, C]) :
    let f : P → ℝ := fun X ↦
      (Metric.infDist X (affineSpan ℝ ({B, C} : Set P) : Set P)) ^ 2 +
      (Metric.infDist X (affineSpan ℝ ({C, A} : Set P) : Set P)) ^ 2 +
      (Metric.infDist X (affineSpan ℝ ({A, B} : Set P) : Set P)) ^ 2
    let onSymmedian : P → P → P → P → Prop := fun K X Y Z ↦
      ∃ t : ℝ, K -ᵥ X = t • (Submodule.reflection
        (ℝ ∙ (NormedSpace.normalize (Y -ᵥ X) + NormedSpace.normalize (Z -ᵥ X))))
        ((Y -ᵥ X) + (Z -ᵥ X))
    ∃ K : P, (∀ X, X ≠ K → f K < f X) ∧
      onSymmedian K A B C ∧ onSymmedian K B C A ∧ onSymmedian K C A B

end MathlibExt.Geometry.SymmedianPointMinimizerWanted
