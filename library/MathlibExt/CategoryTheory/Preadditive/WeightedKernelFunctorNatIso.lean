/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.CategoryTheory.Preadditive.WeightedKernelCoefficientInterchange

/-!
# Actual coefficient-isomorphism transport of weighted kernel decompositions

Let $F:C\to D$ be additive and preserve the actual product and primary kernels of an
original weighted factorization. A given natural isomorphism $e:F\cong G$ earns additivity
of $G$ and its preservation of precisely those same kernels. Native kernel isomorphisms of
the components of $e$ then conjugate the transported weighted decomposition and its inverse.
No expected decomposition or preservation at unrelated arrows is supplied.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.WeightedKernel

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasKernels C]
variable {D : Type uD} [Category.{vD} D] [Preadditive D] [HasKernels D]
variable [HasFiniteBiproducts C] [HasFiniteBiproducts D]
variable (F G : C ⥤ D) [F.Additive] (e : F ≅ G)
variable {X : C} {n : ℕ} (P : End X) (A T W : Fin n → End X)
variable (hAT : ∀ i, A i * T i = P) (hTA : ∀ i, T i * A i = P)
variable (hAW : ∀ i, Commute (A i) (W i))
variable (hdiv : ∀ i j, i ≠ j → ∃ d : End X, T j = d * A i)
variable (htotal : ∑ i, W i * T i = 1)
variable [PreservesLimit (parallelPair P.asHom 0) F]
variable [∀ i, PreservesLimit (parallelPair (A i).asHom 0) F]

local instance natIsoTargetAdditive : G.Additive := Functor.additive_of_iso e

local instance natIsoTargetProductKernel :
    PreservesLimit (parallelPair P.asHom 0) G :=
  preservesLimit_of_natIso (parallelPair P.asHom 0) e

local instance natIsoTargetFactorKernel (i : Fin n) :
    PreservesLimit (parallelPair (A i).asHom 0) G :=
  preservesLimit_of_natIso (parallelPair (A i).asHom 0) e

/-- **A given coefficient natural isomorphism gives the actual finite kernel square.**
For additive $F:C\to D$ preserving only the product and factor kernels, a given
$e:F\cong G$ earns the needed target additivity and kernel preservation. The native
product-kernel isomorphism followed by the $G$-decomposition equals the $F$-decomposition
followed by the biproduct of the native primary-kernel isomorphisms of $e_X$.

Source: derived here.
-/
@[reassoc] theorem mapFamilyIso_natIso :
    (kernel.mapIso (F.map P.asHom) (G.map P.asHom)
      (asIso (e.hom.app X)) (asIso (e.hom.app X)) (e.hom.naturality P.asHom)).hom ≫
        (mapFamilyIso G P A T W hAT hTA hAW hdiv htotal).hom =
      (mapFamilyIso F P A T W hAT hTA hAW hdiv htotal).hom ≫
        (biproduct.mapIso (fun i => kernel.mapIso (F.map (A i).asHom)
          (G.map (A i).asHom) (asIso (e.hom.app X)) (asIso (e.hom.app X))
          (e.hom.naturality (A i).asHom))).hom := by
  simpa only [kernel.mapIso_hom, asIso_hom, biproduct.mapIso_hom] using
    mapFamilyIso_natTrans F G e.hom P A T W hAT hTA hAW hdiv htotal

/-- **The original inverse sum is natural under the actual coefficient isomorphism.**
For preadditive $C,D$ with kernels and finite biproducts, fix a weighted factorization
in $C$ and an additive $F:C\to D$ preserving only its actual product and factor kernels.
Under a given $e:F\cong G$, the biproduct of native primary-kernel isomorphisms followed by the
$G$-inverse equals the $F$-inverse followed by the native product-kernel isomorphism.
Both inverses retain their original inclusion sums.

Source: derived here.
-/
@[reassoc] theorem mapFamilyIso_inv_natIso :
    (biproduct.mapIso (fun i => kernel.mapIso (F.map (A i).asHom)
        (G.map (A i).asHom) (asIso (e.hom.app X)) (asIso (e.hom.app X))
        (e.hom.naturality (A i).asHom))).hom ≫
        (mapFamilyIso G P A T W hAT hTA hAW hdiv htotal).inv =
      (mapFamilyIso F P A T W hAT hTA hAW hdiv htotal).inv ≫
        (kernel.mapIso (F.map P.asHom) (G.map P.asHom)
          (asIso (e.hom.app X)) (asIso (e.hom.app X)) (e.hom.naturality P.asHom)).hom := by
  simpa only [kernel.mapIso_hom, asIso_hom, biproduct.mapIso_hom] using
    mapFamilyIso_inv_natTrans F G e.hom P A T W hAT hTA hAW hdiv htotal

/-- **A coefficient isomorphism conjugates the actual transported decomposition.**
For preadditive $C,D$ with kernels and finite biproducts, an original weighted factorization
in $C$, additive $F:C\to D$ preserving its actual kernels, and given $e:F\cong G$,
all target assumptions are earned. The $G$-decomposition is the inverse native product
kernel isomorphism, the original $F$-decomposition, and the biproduct of native primary
kernel isomorphisms. The outcome is constructed, rather than supplied as a comparison premise.

Source: derived here.
-/
theorem mapFamilyIso_conjugate_natIso :
    mapFamilyIso G P A T W hAT hTA hAW hdiv htotal =
      (kernel.mapIso (F.map P.asHom) (G.map P.asHom)
        (asIso (e.hom.app X)) (asIso (e.hom.app X))
        (e.hom.naturality P.asHom)).symm ≪≫
      mapFamilyIso F P A T W hAT hTA hAW hdiv htotal ≪≫
      biproduct.mapIso (fun i => kernel.mapIso (F.map (A i).asHom)
        (G.map (A i).asHom) (asIso (e.hom.app X)) (asIso (e.hom.app X))
        (e.hom.naturality (A i).asHom)) := by
  apply Iso.ext
  apply (cancel_epi (kernel.mapIso (F.map P.asHom) (G.map P.asHom)
    (asIso (e.hom.app X)) (asIso (e.hom.app X))
    (e.hom.naturality P.asHom)).hom).mp
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  exact mapFamilyIso_natIso F G e P A T W hAT hTA hAW hdiv htotal

end CategoryTheory.Limits.WeightedKernel
