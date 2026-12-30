/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.MarkedEvaluationKodairaSpencer

/-!
# Marked evaluation on a local tangent section

Over a field `k`, let `C` be smooth and proper with `n` disjoint `k`-rational markings, and let `V`
be smooth over `k`. On an étale atlas of the fixed model of maps from `C` to `V`, assume
`HasDerivedPullbacks`, `HasDerivedPushforwards`, and `HasDerivedTensors`. Given the differential
data and the degree-zero direct-image comparison, the evaluation derivative on any local tangent
section equals the restriction of its Kodaira–Spencer class to the chosen marking.
-/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.MarkedHomEvaluation
open MathlibExt.AlgebraicGeometry.MapModuliCharts
open MathlibExt.AlgebraicGeometry.FourierMukai
open MathlibExt.AlgebraicGeometry.MapFamilyDeformationComplexes
open MathlibExt.AlgebraicGeometry.MarkedHomEvaluationDifferentials

example {k : Type} [Field k]
    [HasDerivedPullbacks.{0}] [HasDerivedPushforwards.{0}] [HasDerivedTensors.{0}]
    (C V : Over (Spec (.of k))) [IsProper C.hom] [Smooth C.hom] [Smooth V.hom]
    (n : ℕ) (P : Markings C n) (M : FixedModel C.hom V.hom) (a : M.stack.EtaleAtlas)
    (B : DifferentialData C V P M a) (Z : PushforwardH0 (fixedProjection C a.U)
      ((Scheme.Modules.pullback (M.family a.U a.point).map).obj (tangent V)))
    (i : Fin n) (U : a.U.left.Opens) (v : Γ(tangent a.U,U)) :
    (B.derivedEvaluation Z i).app U (B.kodairaSpencerH0.app U v) =
      (B.evaluationTangent i).app U v :=
  congrArg (fun g ↦ Scheme.Modules.Hom.app g U v) (markedEvaluationKodairaSpencer C V n P M a B Z i)
