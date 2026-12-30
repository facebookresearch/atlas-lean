/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.QsynKInjectiveResolution

/-!
# Testing the quasisyntomic K-injective resolution

For a prime `p`, a field `C : CompletePadicField p`, and an integral base `B : IntegralBase p C`,
we check that the resolution unit of each cochain complex of quasisyntomic sheaves over `B.ring`
is a quasi-isomorphism, its target is K-injective, and its naturality square commutes for every
morphism of complexes.
-/

open CategoryTheory MathlibExt.AlgebraicGeometry
open FormalGenericFibreModels FormalSyntomicSiteModels
open WantedExt.AlgebraicGeometry.SyntomicNearbyComparisons (qsynKInjectiveResolution)

variable (p : ℕ) [Fact p.Prime] (C : CompletePadicField p) (B : IntegralBase p C)
  (K L : CochainComplex (QsynSheaves p C B) ℤ)

example : QuasiIso ((qsynKInjectiveResolution p C B).unit.app K) :=
  (qsynKInjectiveResolution p C B).quasiIso K

example : ((qsynKInjectiveResolution p C B).functor.obj K).IsKInjective :=
  (qsynKInjectiveResolution p C B).kInjective K

example (f : K ⟶ L) :
    f ≫ (qsynKInjectiveResolution p C B).unit.app L =
      (qsynKInjectiveResolution p C B).unit.app K ≫
        (qsynKInjectiveResolution p C B).functor.map f :=
  (qsynKInjectiveResolution p C B).unit.naturality f
