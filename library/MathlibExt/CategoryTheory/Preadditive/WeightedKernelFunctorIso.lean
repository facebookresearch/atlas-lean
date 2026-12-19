/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.CategoryTheory.Preadditive.WeightedKernelNaturality
public import MathlibExt.CategoryTheory.Preadditive.WeightedKernelFunctorCoherence
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

/-!
# Weighted kernel decompositions under preservation of their actual kernels

Let $F:C\to D$ be additive between preadditive categories with kernels and finite
biproducts. For an original weighted factorization $P=A_iT_i=T_iA_i$, with commuting
weights, cross-divisible cofactors and $\sum_iW_iT_i=1$, require that $F$ preserve only
the kernels of $P$ and the $A_i$. The native kernel comparisons and finite-biproduct
comparison then transport the original decomposition to
$\ker F(P)\cong\bigoplus_i\ker F(A_i)$. The formulas retain the original factor
inclusions and weighted projections. No preservation of unrelated kernels is used.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.WeightedKernel

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasKernels C]
variable {D : Type uD} [Category.{vD} D] [Preadditive D] [HasKernels D]
variable [HasFiniteBiproducts C] [HasFiniteBiproducts D]
variable (F : C ⥤ D) [F.Additive]
variable {X : C} {n : ℕ} (P : End X) (A T W : Fin n → End X)
variable (hAT : ∀ i, A i * T i = P) (hTA : ∀ i, T i * A i = P)
variable (hAW : ∀ i, Commute (A i) (W i))
variable (hdiv : ∀ i j, i ≠ j → ∃ d : End X, T j = d * A i)
variable (htotal : ∑ i, W i * T i = 1)
variable [PreservesLimit (parallelPair P.asHom 0) F]
variable [∀ i, PreservesLimit (parallelPair (A i).asHom 0) F]

/-- **Preserving the actual product and factor kernels transports their decomposition.**
For additive $F:C\to D$ between preadditive categories with kernels and finite biproducts,
the original structural weighted factorization gives
$\ker F(P)\cong\bigoplus_i\ker F(A_i)$. This is the composite of the inverse
product-kernel comparison, the image of the original decomposition, the native biproduct
comparison, and the factor-kernel comparisons. Only these particular kernels are preserved.

Source: derived here.
-/
def mapFamilyIso : kernel (F.map P.asHom) ≅ ⨁ fun i => kernel (F.map (A i).asHom) :=
  (PreservesKernel.iso F P.asHom).symm ≪≫
    F.mapIso (familyIso P A T W hAT hTA hAW hdiv htotal) ≪≫
    F.mapBiproduct (fun i => kernel (A i).asHom) ≪≫
    biproduct.mapIso (fun i => PreservesKernel.iso F (A i).asHom)

/-- **Each transported primary projection is the image of the original weighted map.**
For additive $F:C\to D$ preserving the actual kernels of $P$ and all $A_i$ in the
structural weighted factorization, the $i$th projection is
$\kappa_P^{-1}\,F(p_i)\,\kappa_{A_i}$, where $p_i:\ker P\to\ker A_i$
is the native lift of the original weighted cofactor $W_iT_i$.

Source: derived here.
-/
@[reassoc] theorem mapFamilyIso_hom_π (i : Fin n) :
    (mapFamilyIso F P A T W hAT hTA hAW hdiv htotal).hom ≫
        biproduct.π (fun k => kernel (F.map (A k).asHom)) i =
      (PreservesKernel.iso F P.asHom).inv ≫
        F.map (factorProjection P A T W hAT hAW i) ≫
        (PreservesKernel.iso F (A i).asHom).hom := by
  have h := congrArg (fun m => F.map m)
    (familyIso_hom_π P A T W hAT hTA hAW hdiv htotal i)
  simp only [F.map_comp] at h
  simp only [mapFamilyIso, Iso.trans_hom, Iso.symm_hom, biproduct.mapIso_hom,
    Category.assoc, biproduct.map_π, Functor.mapBiproduct_hom, biproduct.lift_π_assoc]
  rw [← Category.assoc (F.map (familyIso P A T W hAT hTA hAW hdiv htotal).hom)
    (F.map (biproduct.π (fun k => kernel (A k).asHom) i)), h]
  simp only [Category.assoc]

/-- **The transported inverse adds the original factor inclusions through the comparisons.**
For additive $F:C\to D$ preserving the actual product and primary kernels, the inverse
on the $i$th summand is $\kappa_{A_i}^{-1}\,F(\iota_i)\,\kappa_P$.
Here $\iota_i:\ker A_i\to\ker P$ is the original inclusion associated to
$T_iA_i=P$; no new inclusion or augmentation is chosen.

Source: derived here.
-/
@[reassoc] theorem ι_mapFamilyIso_inv (i : Fin n) :
    biproduct.ι (fun k => kernel (F.map (A k).asHom)) i ≫
        (mapFamilyIso F P A T W hAT hTA hAW hdiv htotal).inv =
      (PreservesKernel.iso F (A i).asHom).inv ≫
        F.map (factorInclusion P A T hTA i) ≫ (PreservesKernel.iso F P.asHom).hom := by
  have h := congrArg (fun m => F.map m)
    (ι_familyIso_inv P A T W hAT hTA hAW hdiv htotal i)
  simp only [F.map_comp] at h
  simp only [mapFamilyIso, Iso.trans_inv, Iso.symm_inv, biproduct.mapIso_inv,
    Category.assoc, biproduct.ι_map_assoc, Functor.mapBiproduct_inv,
    biproduct.ι_desc_assoc]
  rw [← Category.assoc (F.map (biproduct.ι (fun k => kernel (A k).asHom) i))
    (F.map (familyIso P A T W hAT hTA hAW hdiv htotal).inv), h]
  simp only [Category.assoc]

/-- **The original kernel projector intertwines with the transported biproduct projector.**
For additive $F:C\to D$ preserving only the product and primary kernels of the weighted
factorization, write $e_i=p_i\iota_i$ on $\ker P$. Then $F(e_i)$, followed by
$\kappa_P$, is $\kappa_P$ followed by the $i$th projector obtained from the actual
transported decomposition. This uses the original ordered projection-inclusion composite.

Source: derived here.
-/
@[reassoc] theorem map_familyProjector (i : Fin n) :
    F.map (familyProjector P A T W hAT hTA hAW i).asHom ≫
        (PreservesKernel.iso F P.asHom).hom =
      (PreservesKernel.iso F P.asHom).hom ≫
        (mapFamilyIso F P A T W hAT hTA hAW hdiv htotal).hom ≫
        biproduct.π (fun k => kernel (F.map (A k).asHom)) i ≫
        biproduct.ι (fun k => kernel (F.map (A k).asHom)) i ≫
        (mapFamilyIso F P A T W hAT hTA hAW hdiv htotal).inv := by
  have hp := mapFamilyIso_hom_π F P A T W hAT hTA hAW hdiv htotal i
  have hi := ι_mapFamilyIso_inv F P A T W hAT hTA hAW hdiv htotal i
  simp only [familyProjector, End.of_asHom, F.map_comp, Category.assoc]
  rw [← Category.assoc (mapFamilyIso F P A T W hAT hTA hAW hdiv htotal).hom
    (biproduct.π (fun k => kernel (F.map (A k).asHom)) i), hp]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [hi]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- **The whole transported product-kernel decomposition retains the original inverse sum.**
For additive $F:C\to D$ preserving the actual kernels of a structural weighted
factorization, the inverse $\bigoplus_i\ker F(A_i)\to\ker F(P)$ is the native
biproduct descent of $\kappa_{A_i}^{-1}F(\iota_i)\kappa_P$. Thus the original
factor-kernel inclusions determine the full inverse after coefficient transport.

Source: derived here.
-/
theorem mapFamilyIso_inv_eq_desc :
    (mapFamilyIso F P A T W hAT hTA hAW hdiv htotal).inv =
      biproduct.desc (fun i => (PreservesKernel.iso F (A i).asHom).inv ≫
        F.map (factorInclusion P A T hTA i) ≫ (PreservesKernel.iso F P.asHom).hom) := by
  apply biproduct.hom_ext'
  intro i
  rw [ι_mapFamilyIso_inv, biproduct.ι_desc]

end CategoryTheory.Limits.WeightedKernel
