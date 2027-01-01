/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualDerivedIndProperImage.Comparison
import Mathlib.Algebra.Homology.DerivedCategory.Basic

open CategoryTheory DerivedCategory
open MathlibExt.AlgebraicGeometry.IndSheafResolutions

example {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C] :
    ∃ (R : CochainComplex C ℤ ⥤ DerivedCategory C) (_ : Q ⟶ R),
      (HomologicalComplex.quasiIso C (.up ℤ)).IsInvertedBy R := by
  obtain ⟨R, η, h, _⟩ := exists_comparison (C := C) (fun _ => True)
    (fun X => ⟨X, trivial, 𝟙 _, inferInstance, inferInstance⟩) Q
    (fun _ _ f hf => (isIso_Q_map_iff_quasiIso C f).mpr hf)
    (fun _ H => (Q_map_eq_of_homotopy C H).trans (Q.map_zero _ _))
  exact ⟨R, η, h⟩
