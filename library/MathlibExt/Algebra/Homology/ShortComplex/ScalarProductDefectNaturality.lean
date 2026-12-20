/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.ScalarProductDefectSequence

/-!
# Original-map naturality of the signed scalar-product sequence

Every original object map commutes with both integer scalar maps. Its native
kernel and cokernel maps therefore give all six components of a map of scalar-
product defect sequences. Their five squares retain the original scalar maps,
and the connecting square keeps the native negative sign.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C] {M N : C}
variable (n m : ℤ) (u : M ⟶ N)

/-- An original object map gives its native scalar-coinvariant map. -/
def scalarCoinvariantOriginalMap : cokernel (n • 𝟙 M) ⟶ cokernel (n • 𝟙 N) :=
  cokernel.map (n • 𝟙 M) (n • 𝟙 N) u u (by
    simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul,
      Category.id_comp, Category.comp_id])

/-- The scalar-coinvariant map retains the original projection characteristic. -/
@[reassoc] theorem scalarCoinvariantOriginalMap_π :
    cokernel.π (n • 𝟙 M) ≫ scalarCoinvariantOriginalMap n u =
      u ≫ cokernel.π (n • 𝟙 N) := by
  simp only [scalarCoinvariantOriginalMap, cokernel.map, cokernel.π_desc]

/-- The native negative connecting map commutes with every original object map. -/
@[reassoc] theorem scalarProductConnecting_naturality :
    scalarProductConnecting M n m ≫ scalarCoinvariantOriginalMap n u =
      scalarTorsionOriginalMap M m u ≫ scalarProductConnecting N n m := by
  simp only [scalarProductConnecting_eq, Preadditive.comp_neg, Preadditive.neg_comp,
    Category.assoc, scalarCoinvariantOriginalMap_π,
    scalarTorsionOriginalMap_ι_assoc]

/-- All six original scalar kernel and cokernel maps form the complete sequence morphism. -/
def scalarProductDefectMap :
    scalarProductDefectSequence M n m ⟶ scalarProductDefectSequence N n m :=
  ComposableArrows.homMk₅ (scalarTorsionOriginalMap M n u)
    (scalarTorsionOriginalMap M (n * m) u) (scalarTorsionOriginalMap M m u)
    (scalarCoinvariantOriginalMap n u) (scalarCoinvariantOriginalMap (n * m) u)
    (scalarCoinvariantOriginalMap m u)
    (by
      apply (cancel_mono (kernel.ι ((n * m) • 𝟙 N))).1
      simp only [scalarProductDefectSequence, Category.assoc,
        scalarTorsionOriginalMap_ι, scalarTorsionOriginalMap_ι_assoc,
        scalarProductKernelFirst_ι, scalarProductKernelFirst_ι_assoc])
    (by
      apply (cancel_mono (kernel.ι (m • 𝟙 N))).1
      simp only [scalarProductDefectSequence, Category.assoc,
        scalarTorsionOriginalMap_ι, scalarTorsionOriginalMap_ι_assoc,
        scalarProductKernelSecond_ι, scalarProductKernelSecond_ι_assoc,
        Preadditive.zsmul_comp, Preadditive.comp_zsmul,
        Category.id_comp, Category.comp_id])
    (scalarProductConnecting_naturality n m u)
    (by
      apply (cancel_epi (cokernel.π (n • 𝟙 M))).1
      simp only [scalarProductDefectSequence, Category.assoc,
        scalarCoinvariantOriginalMap_π, scalarCoinvariantOriginalMap_π_assoc,
        scalarProductCokernelFirst_π, scalarProductCokernelFirst_π_assoc,
        Preadditive.zsmul_comp, Preadditive.comp_zsmul,
        Category.id_comp, Category.comp_id])
    (by
      apply (cancel_epi (cokernel.π ((n * m) • 𝟙 M))).1
      simp only [scalarProductDefectSequence, Category.assoc,
        scalarCoinvariantOriginalMap_π, scalarCoinvariantOriginalMap_π_assoc,
        scalarProductCokernelSecond_π, scalarProductCokernelSecond_π_assoc,
        Preadditive.zsmul_comp, Preadditive.comp_zsmul,
        Category.id_comp, Category.comp_id])

/-- The first component of the complete sequence map is the original n-torsion map. -/
@[simp] theorem scalarProductDefectMap_first :
    (scalarProductDefectMap n m u).app 0 = scalarTorsionOriginalMap M n u := rfl

/-- The third component of the complete sequence map is the original m-torsion map. -/
@[simp] theorem scalarProductDefectMap_third :
    (scalarProductDefectMap n m u).app ⟨2, by decide⟩ = scalarTorsionOriginalMap M m u := rfl

/-- The first quotient component retains the original n-coinvariant map. -/
@[simp] theorem scalarProductDefectMap_fourth :
    (scalarProductDefectMap n m u).app ⟨3, by decide⟩ = scalarCoinvariantOriginalMap n u := rfl

/-- The final quotient component retains the original m-coinvariant map. -/
@[simp] theorem scalarProductDefectMap_last :
    (scalarProductDefectMap n m u).app ⟨5, by decide⟩ = scalarCoinvariantOriginalMap m u := rfl

end CategoryTheory.ShortComplex
