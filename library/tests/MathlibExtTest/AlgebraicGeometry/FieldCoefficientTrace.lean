/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.FieldCoefficientTrace

open CategoryTheory Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.IntegralUnramifiedCyclePairing
open MathlibExt.AlgebraicGeometry.SmallEtaleGeometricTrace
open MathlibExt.AlgebraicGeometry.SmallEtaleKummerFunctoriality
open MathlibExt.AlgebraicGeometry.SmallEtaleTateRestriction
open MathlibExt.AlgebraicGeometry.SmallEtaleTorsionCoefficients
open MathlibExt.AlgebraicGeometry.SmallEtaleCohomologySystem

variable {l : ℕ} [Fact l.Prime]
variable {sh : AllSheafificationSources} {ct : AllContinuousSources}
  {ds : AllDerivedSectionsSources} {dp : AllDerivedPushSources}
variable (S : Data l) (P : StalkSources S) (j : ℕ)

variable {k L : Type} [Field k] [Field L] [Algebra k L] [Module.Finite k L]
  [IsFinite (Spec.algebraMap k L)] [Flat (Spec.algebraMap k L)]

set_option backward.isDefEq.respectTransparency false in
example (hl : IsUnit (l : k)) (U : (Spec (.of k)).Etale)
    (x : ((pushforward (Spec.algebraMap k L)).obj (S.coefficient (Spec (.of L)) j)).obj.obj
      (op U)) :
    TateTraceFormula S P j (Spec.algebraMap k L) U x
      (((fieldCoefficientTrace S P L hl).map j).hom.app (op U) x) := by
  let T := fieldCoefficientTrace S P L hl
  intro B _ _ p t ζ hu hζ
  let F := (pushforward (Spec.algebraMap k L)).obj (S.coefficient (Spec (.of L)) j)
  have h := T.normalized j B p ζ hu hζ (stalkSection p F U t x)
  have e : ((Scheme.pointSmallEtale p).sheafFiber.map (T.map j)).hom
      (stalkSection p F U t x) =
      stalkSection p (S.coefficient (Spec (.of k)) j) U t ((T.map j).hom.app (op U) x) :=
    (Scheme.pointSmallEtale p).toPresheafFiber_naturality_apply (T.map j).hom U t x
  rw [e] at h
  exact h
