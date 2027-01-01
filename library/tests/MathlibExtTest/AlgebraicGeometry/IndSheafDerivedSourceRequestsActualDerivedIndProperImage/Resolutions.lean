/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualDerivedIndProperImage.Resolutions

open CategoryTheory
open MathlibExt.AlgebraicGeometry.CompactSupportIndSheaves
open MathlibExt.AlgebraicGeometry.IndSheafResolutions

example (k : Type) [Field k] (X : TopCat.{0}) [CompactSheafSource k X]
    (Z : CochainComplex (IndSheaf k X) ℤ) (A : CochainComplex (IndSheaf k X) ℤ)
    (hA : A.Acyclic) (h : ∀ i, (Ind.yoneda (C := CompactSheaf k X)).essImage (A.X i)) :
    ∃ (I : CochainComplex (IndSheaf k X) ℤ) (i : Z ⟶ I), Mono i ∧ QuasiIso i ∧
      ∀ f : A ⟶ I, Nonempty (Homotopy f 0) := by
  obtain ⟨I, hi, i, hm, hq⟩ := ind_replacement k X Z
  exact ⟨I, i, hm, hq, hi A hA h⟩
