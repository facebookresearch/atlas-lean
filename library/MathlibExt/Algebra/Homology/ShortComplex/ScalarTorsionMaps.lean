/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.ScalarPrimaryPowerDecomposition

/-!
# Original coefficient maps on scalar torsion and coinvariants

The native kernel and cokernel maps are applied to the original scalar square.
Their characteristics retain the original inclusion and quotient projection,
so identity, composition, addition and integer coefficients follow by native
monicity or epimorphic cancellation. No preservation of kernels by a coefficient
functor is used.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {M N P : C} (n : ℤ)

/-- The original coefficient map restricts to scalar torsion. -/
def scalarTorsionMap (u : M ⟶ N) : kernel (n • 𝟙 M) ⟶ kernel (n • 𝟙 N) :=
  kernel.map _ _ u u (by simp [Preadditive.zsmul_comp, Preadditive.comp_zsmul])

/-- The original coefficient map descends to scalar coinvariants. -/
def scalarCoinvariantMap (u : M ⟶ N) : cokernel (n • 𝟙 M) ⟶ cokernel (n • 𝟙 N) :=
  cokernel.map _ _ u u (by simp [Preadditive.zsmul_comp, Preadditive.comp_zsmul])

/-- The restricted map has the original inclusion characteristic. -/
@[reassoc (attr := simp)] theorem scalarTorsionMap_ι (u : M ⟶ N) :
    scalarTorsionMap n u ≫ kernel.ι (n • 𝟙 N) = kernel.ι (n • 𝟙 M) ≫ u := by
  simp [scalarTorsionMap, kernel.map]

/-- The descended map has the original quotient characteristic. -/
@[reassoc (attr := simp)] theorem scalarCoinvariantMap_π (u : M ⟶ N) :
    cokernel.π (n • 𝟙 M) ≫ scalarCoinvariantMap n u = u ≫ cokernel.π (n • 𝟙 N) := by
  simp [scalarCoinvariantMap, cokernel.map]

/-- The original identity acts identically on scalar torsion. -/
@[simp] theorem scalarTorsionMap_id (M : C) : scalarTorsionMap n (𝟙 M) = 𝟙 _ := by
  apply (cancel_mono (kernel.ι (n • 𝟙 M))).1
  simp

/-- The original identity acts identically on scalar coinvariants. -/
@[simp] theorem scalarCoinvariantMap_id (M : C) : scalarCoinvariantMap n (𝟙 M) = 𝟙 _ := by
  apply (cancel_epi (cokernel.π (n • 𝟙 M))).1
  simp

/-- Torsion restriction preserves the order of original coefficient composition. -/
@[simp] theorem scalarTorsionMap_comp (u : M ⟶ N) (v : N ⟶ P) :
    scalarTorsionMap n (u ≫ v) = scalarTorsionMap n u ≫ scalarTorsionMap n v := by
  apply (cancel_mono (kernel.ι (n • 𝟙 P))).1
  simp [Category.assoc]

/-- Coinvariant descent preserves the order of original coefficient composition. -/
@[simp] theorem scalarCoinvariantMap_comp (u : M ⟶ N) (v : N ⟶ P) :
    scalarCoinvariantMap n (u ≫ v) = scalarCoinvariantMap n u ≫ scalarCoinvariantMap n v := by
  apply (cancel_epi (cokernel.π (n • 𝟙 M))).1
  simp [Category.assoc]

/-- Addition of original coefficient maps restricts additively. -/
@[simp] theorem scalarTorsionMap_add (u v : M ⟶ N) :
    scalarTorsionMap n (u + v) = scalarTorsionMap n u + scalarTorsionMap n v := by
  apply (cancel_mono (kernel.ι (n • 𝟙 N))).1
  simp [Preadditive.add_comp, Preadditive.comp_add]

/-- Addition of original coefficient maps descends additively. -/
@[simp] theorem scalarCoinvariantMap_add (u v : M ⟶ N) :
    scalarCoinvariantMap n (u + v) = scalarCoinvariantMap n u + scalarCoinvariantMap n v := by
  apply (cancel_epi (cokernel.π (n • 𝟙 M))).1
  simp [Preadditive.add_comp, Preadditive.comp_add]

/-- An integer coefficient on the original map restricts to the same coefficient. -/
@[simp] theorem scalarTorsionMap_zsmul (u : M ⟶ N) (k : ℤ) :
    scalarTorsionMap n (k • u) = k • scalarTorsionMap n u := by
  apply (cancel_mono (kernel.ι (n • 𝟙 N))).1
  simp [Preadditive.zsmul_comp, Preadditive.comp_zsmul]

/-- An integer coefficient on the original map descends to the same coefficient. -/
@[simp] theorem scalarCoinvariantMap_zsmul (u : M ⟶ N) (k : ℤ) :
    scalarCoinvariantMap n (k • u) = k • scalarCoinvariantMap n u := by
  apply (cancel_epi (cokernel.π (n • 𝟙 M))).1
  simp [Preadditive.zsmul_comp, Preadditive.comp_zsmul]

end CategoryTheory.ShortComplex
