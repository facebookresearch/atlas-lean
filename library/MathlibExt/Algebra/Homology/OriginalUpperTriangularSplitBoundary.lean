/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.OriginalSplitRowBoundaryFormula
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Actual upper-triangular original split-row boundary

The native biproduct rows carry their existing native splittings.
An original upper-triangular coefficient matrix gives an actual
short-complex row map. The constructed kernel-to-cokernel boundary
is its original off-diagonal map on the kernel and quotient, with
no assumed matrix boundary formula or expected comparison Iso.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X Y X' Y' : C}

/-- **Actual original upper-triangular biproduct coefficient map.**
Local data: $C$ is abelian with independent universes and $a:X\to X'$, $b:Y\to X'$, $c:Y\to Y'$.
The actual upper-triangular map is $U=\operatorname{biprod.map}(a,c)+\mathrm{snd};b;\mathrm{inl}$.
Both original biproduct rows use native Splitting.ofHasBinaryBiproduct.
Their actual boundary is $\partial_U:\operatorname{ker}c\to\operatorname{coker}a$.

Fix abelian $C$ with independent universes and original maps
$a:X\to X'$, $b:Y\to X'$, $c:Y\to Y'$.
The native map $U:X\boxplus Y\to X'\boxplus Y'$ is
$\operatorname{biprod.map}(a,c)+\mathrm{snd};b;\mathrm{inl}$.
It retains the original diagonal and off-diagonal coefficient maps.

Source: derived here.
-/
def originalUpperTriangularMiddleMap (a : X ⟶ X') (b : Y ⟶ X') (c : Y ⟶ Y') :
    X ⊞ Y ⟶ X' ⊞ Y' := biprod.map a c + biprod.snd ≫ b ≫ biprod.inl

/-- **Actual original upper-triangular map between native split biproduct rows.**
Local data: $C$ is abelian with independent universes and $a:X\to X'$, $b:Y\to X'$, $c:Y\to Y'$.
The actual upper-triangular map is $U=\operatorname{biprod.map}(a,c)+\mathrm{snd};b;\mathrm{inl}$.
Both original biproduct rows use native Splitting.ofHasBinaryBiproduct.
Their actual boundary is $\partial_U:\operatorname{ker}c\to\operatorname{coker}a$.

Fix $C,a,b,c,U$ as above. The native coefficient diagram has components $(a,U,c)$
between the original rows $X\to X\boxplus Y\to Y$ and
$X'\to X'\boxplus Y'\to Y'$. Both row squares follow from native biproduct identities.

Source: derived here.
-/
def originalUpperTriangularRowMap (a : X ⟶ X') (b : Y ⟶ X') (c : Y ⟶ Y') :
    ShortComplex.mk (biprod.inl : X ⟶ X ⊞ Y) (biprod.snd : X ⊞ Y ⟶ Y) (by simp) ⟶
      ShortComplex.mk (biprod.inl : X' ⟶ X' ⊞ Y') (biprod.snd : X' ⊞ Y' ⟶ Y') (by simp) :=
  ShortComplex.homMk a (originalUpperTriangularMiddleMap a b c) c
    (by
      simp only [originalUpperTriangularMiddleMap, Preadditive.comp_add,
        Category.assoc, biprod.inl_map, biprod.inl_snd_assoc,
        comp_zero, zero_comp, add_zero])
    (by
      simp only [originalUpperTriangularMiddleMap, Preadditive.add_comp, Category.assoc,
        biprod.map_snd, biprod.inl_snd, comp_zero, zero_comp, add_zero])

/-- **Actual original upper-triangular native boundary is the off-diagonal kernel/quotient map.**
Local data: $C$ is abelian with independent universes and $a:X\to X'$, $b:Y\to X'$, $c:Y\to Y'$.
The actual upper-triangular map is $U=\operatorname{biprod.map}(a,c)+\mathrm{snd};b;\mathrm{inl}$.
Both original biproduct rows use native Splitting.ofHasBinaryBiproduct.
Their actual boundary is $\partial_U:\operatorname{ker}c\to\operatorname{coker}a$.

Fix $C,a,b,c,U$ as above. Use the existing native Splitting.ofHasBinaryBiproduct on both rows.
The constructed actual boundary is
$\partial_U=\iota_c;b;\pi_a:\operatorname{ker}c\to\operatorname{coker}a$.
The original coefficient matrix and native split-row formula earn the identity;
no expected boundary map or outcome square is supplied.

Source: derived here.
-/
theorem originalUpperTriangularBoundary_formula (a : X ⟶ X') (b : Y ⟶ X') (c : Y ⟶ Y') :
    originalDoubleKernelCokernelBoundary (originalUpperTriangularRowMap a b c)
        (ShortComplex.Splitting.ofHasBinaryBiproduct X Y).shortExact
        (ShortComplex.Splitting.ofHasBinaryBiproduct X' Y').shortExact =
      kernel.ι c ≫ b ≫ cokernel.π a := by
  have h := originalDoubleKernelCokernelBoundary_split_formula
    (originalUpperTriangularRowMap a b c)
    (ShortComplex.Splitting.ofHasBinaryBiproduct X Y)
    (ShortComplex.Splitting.ofHasBinaryBiproduct X' Y')
  simpa only [originalUpperTriangularRowMap, originalUpperTriangularMiddleMap,
    ShortComplex.Splitting.ofHasBinaryBiproduct, Preadditive.comp_add, Preadditive.add_comp,
    Category.assoc, biprod.inr_map_assoc, biprod.inr_fst_assoc, biprod.inr_fst,
    biprod.inr_snd_assoc,
    biprod.inl_fst_assoc, biprod.inl_fst, comp_zero, zero_comp, zero_add,
    Category.id_comp] using h

end HomologicalComplex
