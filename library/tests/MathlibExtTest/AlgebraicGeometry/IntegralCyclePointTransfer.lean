/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.IntegralCyclePointTransfer

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.IntegerSchemeChow
open MathlibExt.AlgebraicGeometry.IntegralUnramifiedCyclePairing
open MathlibExt.AlgebraicGeometry.SmallEtaleCohomologySystem
open MathlibExt.AlgebraicGeometry.SmallEtaleGeometricTrace

variable {l : ℕ} [Fact l.Prime] {k : Type} [Field k] (hl : IsUnit (l : k))
variable {sh : AllSheafificationSources} {ct : AllContinuousSources}
  {ds : AllDerivedSectionsSources} {dp : AllDerivedPushSources}
variable (S : Data l) (P : StalkSources S)
variable (X : FieldScheme k) (p : BrauerZeroCycles.ZeroPoint X)

example :
    let T := (nativePointTransferComparison l hl S X P).val.transfer p
    letI := T.finite
    letI := T.flat
    Nonempty (CoefficientTrace S (pointStructure X p) P T.invertible) := by
  let T := (nativePointTransferComparison l hl S X P).val.transfer p
  have e : T.stalks = P := (nativePointTransferComparison l hl S X P).property p
  exact ⟨e ▸ T.trace⟩

include hl P in
noncomputable example (i : ℤ) (j : ℕ) :
    S.H (Spec (.of (X.scheme.left.residueField p.val))) i j →+ S.H (Spec (.of k)) i j :=
  ((nativePointTransferComparison l hl S X P).val.transfer p).map i j
