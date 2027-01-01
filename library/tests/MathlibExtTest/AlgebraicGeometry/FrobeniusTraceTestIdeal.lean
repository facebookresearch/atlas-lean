/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.FrobeniusTraceTestIdeal

/-!
# Test for the nonzero local test infimum

Where some local trace is nonzero, the local test infimum is the least nonzero ideal compatible with
every local trace.
-/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.LogPairs
open MathlibExt.AlgebraicGeometry.FourierMukai
open MathlibExt.AlgebraicGeometry.FrobeniusGeometry
open MathlibExt.AlgebraicGeometry.BoundaryFrobeniusTraces
open MathlibExt.AlgebraicGeometry.DualizingFrobeniusInterfaces
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.FrobeniusTraceSections

example {k : Type} [Field k] {n : ℕ} (V : NormalVariety k n) (p : ℕ) [Fact p.Prime] [CharP k p]
    [∀ q : PrimePoint V, IsDiscreteValuationRing (LocalRing V q.val)]
    [HasDerivedPushforwards.{0}] (C : CanonicalWeilReference V) (D : RealWeil V)
    (hp : IsInCharacteristic V.X.left p)
    (S : TraceSystem V C D p hp (structureModule V.X.left))
    [∀ a : AdmissibleExponent V C D p, IsFinite (iterated V.X.left p hp a.val)]
    (U : V.X.left.affineOpens) (hU : (U.val : Set V.X.left).Nonempty)
    (A : LocalFrames V C D p hp S U.val)
    (h : ∃ a : AdmissibleExponent V C D p,
      letI := S.adjoints a
      (affineTrace V C D p hp a.val (S.identification a) (boundaryData V C D p a)
        (A a)).toAddMonoidHom ≠ 0) :
    IsLeast {J : Ideal Γ(V.X.left, U.val) | J ≠ ⊥ ∧ ∀ a : AdmissibleExponent V C D p,
        letI := S.adjoints a
        AffineCartierTraceIdeals.IsCompatible
          (affineTrace V C D p hp a.val (S.identification a) (boundaryData V C D p a) (A a)) J}
      (localTestInfimum V C D p hp S U.val A) :=
  localTestInfimum_isLeast V C D p hp S U.val A (localTestInfimum_ne_bot V p C D hp S U hU A h)
