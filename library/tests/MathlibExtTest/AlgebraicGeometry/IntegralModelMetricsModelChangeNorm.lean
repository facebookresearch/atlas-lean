/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.IntegralModelMetricsModelChangeNorm

/-!
# The dominated frame generator measured in the dominating frame

Over the valuation ring of a complete non-archimedean normed field, consider a compatible map
between proper, flat, finitely presented, integral projective models of the same generic line.
At every non-archimedean point of the generic fibre, the dominated model's frame generator
has norm one in the dominating model's frame, for any choice of the two frames.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ValuedLineFibres
open MathlibExt.AlgebraicGeometry.ModelLineMetrics
open MathlibExt.AlgebraicGeometry.RelativePolynomialProjectivity (IsProjective)
open WantedExt.AlgebraicGeometry.IntegralModelMetrics (modelChangeNorm)

example {K : Type} [NormedField K] [CompleteSpace K]
    {hK : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖}
    {X : Over (Spec (.of K))} {L : X.left.Modules} {M N : Model K X hK L}
    [IsIntegral M.scheme] [IsIntegral N.scheme] (hM : IsProjective M.structureMap)
    (hN : IsProjective N.structureMap) (f : ModelMap M N) (F : Frames M) (G : Frames N)
    (p : NonArchPoint K X) : (modelNorm N G p).norm ((F.frame p).fibreBasis ()) = 1 := by
  rw [← modelChangeNorm K hK X L M N hM hN f F G p, (F.frame p).fibreGenerator]
  exact frameNorm_generator M (F.frame p)
