/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CocycleHomotopyClassTransport
public import MathlibExtTest.CategoryTheory.Abelian.F2InjectiveResolutionMatrixCoefficients

/-!
# Noncommuting matrix paths in an actual injective model

The original two modulo-two matrices act on the published native injective
model. One order fixes a nonzero cocycle class and the reverse order kills it.
Consequently the two ordered cochain maps cannot be homotopic.

The native composition homotopy also gives an actual primitive comparing
the first ordered path with the model map of the original coefficient
composition. No new resolution or extension class is constructed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Abelian
open CategoryTheory.Abelian.Ext CochainComplex.HomComplex
open F2UnitTransferDefect F2TransferDefectMatrices F2InjectiveResolutionMatrixCoefficients

namespace F2InjectiveMatrixHomotopyObstruction

private lemma cocycle_postcomp_comp {P : CochainComplex C ℤ} {n : ℤ}
    (z : Cocycle P model n) (f g : model ⟶ model) :
    z.postcomp (f ≫ g) = (z.postcomp f).postcomp g := by
  apply Subtype.ext
  apply Cochain.ext
  intro p q hpq
  simp only [Cocycle.postcomp_coe, Cochain.comp_zero_cochain_v, Cochain.ofHom_v,
    HomologicalComplex.comp_f, assoc]

/-- The two original matrix orders give cochain maps with no homotopy between them. -/
lemma ordered_model_maps_not_homotopic :
    ¬ Nonempty (Homotopy (firstMatrixMap ≫ secondMatrixMap)
      (secondMatrixMap ≫ firstMatrixMap)) := by
  rintro ⟨H⟩
  obtain ⟨z, _, hz, hforward, hreverse⟩ := exists_noncommuting_coefficient_cocycle
  have heq := CohomologyClass.cocycle_postcomp_homotopy_class z
    (firstMatrixMap ≫ secondMatrixMap) (secondMatrixMap ≫ firstMatrixMap) H
  rw [cocycle_postcomp_comp z firstMatrixMap secondMatrixMap,
    cocycle_postcomp_comp z secondMatrixMap firstMatrixMap, hforward, hreverse] at heq
  exact hz heq

/-- In particular the two actual matrix-order cochain maps are different. -/
lemma ordered_model_maps_ne :
    firstMatrixMap ≫ secondMatrixMap ≠ secondMatrixMap ≫ firstMatrixMap := by
  intro h
  exact ordered_model_maps_not_homotopic ⟨Homotopy.ofEq h⟩

/-- The native composition homotopy supplies the primitive for the first ordered model path. -/
lemma first_second_model_path_primitive {P : CochainComplex C ℤ} {n : ℤ}
    (z : Cocycle P model n) :
    δ (n - 1) n
      ((z : Cochain P model n).comp
        (Cochain.ofHomotopy (injectiveResolutionCochainMap_comp_homotopy
          (G.map beta12) (G.map beta21) resolution resolution resolution)) (by omega)) =
            (z.postcomp (injectiveResolutionCochainMap
              (G.map beta12 ≫ G.map beta21) resolution resolution) -
                (z.postcomp firstMatrixMap).postcomp secondMatrixMap : Cochain P model n) := by
  have h := cocycle_postcomp_homotopy_primitive z
    (injectiveResolutionCochainMap (G.map beta12 ≫ G.map beta21) resolution resolution)
    (firstMatrixMap ≫ secondMatrixMap)
    (injectiveResolutionCochainMap_comp_homotopy
      (G.map beta12) (G.map beta21) resolution resolution resolution)
  simpa only [cocycle_postcomp_comp z firstMatrixMap secondMatrixMap] using h

end F2InjectiveMatrixHomotopyObstruction
