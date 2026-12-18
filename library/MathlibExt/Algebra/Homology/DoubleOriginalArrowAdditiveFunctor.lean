/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.DoubleOriginalArrowMap
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialNativeDoubleAdditiveFunctor

/-!
# Actual original-arrow native double maps and arbitrary additive functors

The existing native double/functor Iso exchanges with the native map of
an original arrow square. Both components are the actual images of the
original source/target maps, so the square is proved at the native double
terms. No preservation of kernels, cokernels or homology is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v uD vD

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasZeroObject D]
  (F : C ⥤ D) [F.Additive] {X₀ X₁ Y₀ Y₁ : C}
  {f : X₀ ⟶ X₁} {g : Y₀ ⟶ Y₁}

/-- **Actual original-arrow native double map exchanges with every additive functor.**
Local data: $C,D$ are preadditive with zero objects and independent universes,
$F:C\to D$ (and $G$ if named) is additive, and $f:X_0\to X_1$, $g:Y_0\to Y_1$ are original arrows.
The native double/functor Iso is
$e_{F,f}:F_*\operatorname{double}(f)\cong\operatorname{double}(Ff)$;
the original input square is $(p,q)$, and $\theta:F\to G$ is arbitrary where named.

Fix preadditive $C,D$ with zero objects and independent universes, additive $F:C\to D$,
original $f:X_0\to X_1$, $g:Y_0\to Y_1$, and $p:X_0\to Y_0$, $q:X_1\to Y_1$
with $f;q=p;g$. Let $e_f:F_*\operatorname{double}(f)\cong\operatorname{double}(Ff)$
be the existing native double/functor Iso. Then
$F_*(\operatorname{doubleMap}(p,q));e_g=e_f;\operatorname{doubleMap}(Fp,Fq)$,
using the actual image original arrow square.

Source: derived here.
-/
theorem doubleOriginalArrowMap_functor_exchange (p : X₀ ⟶ Y₀) (q : X₁ ⟶ Y₁)
    (w : f ≫ q = p ≫ g) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (doubleOriginalArrowMap p q w) ≫
        (doubleAdditiveFunctorIso F g).hom =
      (doubleAdditiveFunctorIso F f).hom ≫
        doubleOriginalArrowMap (F.map p) (F.map q)
          (by simpa only [← F.map_comp] using F.congr_map w) := by
  apply to_double_hom_ext
  · change F.map ((doubleOriginalArrowMap p q w).f 0) ≫
        (doubleAdditiveFunctorIso F g).hom.f 0 =
      (doubleAdditiveFunctorIso F f).hom.f 0 ≫
        (doubleOriginalArrowMap (F.map p) (F.map q)
          (by simpa only [← F.map_comp] using F.congr_map w)).f 0
    rw [doubleOriginalArrowMap_zero, doubleOriginalArrowMap_zero,
      doubleAdditiveFunctorIso_hom_zero, doubleAdditiveFunctorIso_hom_zero,
      doubleAdditiveTermIso_zero, doubleAdditiveTermIso_zero]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv, F.map_comp,
      Category.assoc, Functor.map_inv_hom'_assoc, Iso.inv_hom_id_assoc]
  · change F.map ((doubleOriginalArrowMap p q w).f 1) ≫
        (doubleAdditiveFunctorIso F g).hom.f 1 =
      (doubleAdditiveFunctorIso F f).hom.f 1 ≫
        (doubleOriginalArrowMap (F.map p) (F.map q)
          (by simpa only [← F.map_comp] using F.congr_map w)).f 1
    rw [doubleOriginalArrowMap_one, doubleOriginalArrowMap_one,
      doubleAdditiveFunctorIso_hom_one, doubleAdditiveFunctorIso_hom_one,
      doubleAdditiveTermIso_one, doubleAdditiveTermIso_one]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv, F.map_comp,
      Category.assoc, Functor.map_inv_hom'_assoc, Iso.inv_hom_id_assoc]

/-- **The actual original-arrow additive-functor exchange retains native homology.**
Local data: $C,D$ are preadditive with zero objects and independent universes,
$F:C\to D$ (and $G$ if named) is additive, and $f:X_0\to X_1$, $g:Y_0\to Y_1$ are original arrows.
The native double/functor Iso is
$e_{F,f}:F_*\operatorname{double}(f)\cong\operatorname{double}(Ff)$;
the original input square is $(p,q)$, and $\theta:F\to G$ is arbitrary where named.

Fix $C,D,F,f,g,p,q,w,e_f,e_g$ as above, suppose $D$ has native homology and let $n\in\mathbb Z$.
Applying $H^n$ to the actual exchange square gives the same original-arrow comparison
on the actual native homology objects. No image-of-homology identification is asserted.

Source: derived here.
-/
theorem doubleOriginalArrowMap_functor_homology_exchange [CategoryWithHomology D]
    (p : X₀ ⟶ Y₀) (q : X₁ ⟶ Y₁) (w : f ≫ q = p ≫ g) (n : ℤ) :
    homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (doubleOriginalArrowMap p q w)) n ≫
      homologyMap (doubleAdditiveFunctorIso F g).hom n =
    homologyMap (doubleAdditiveFunctorIso F f).hom n ≫
      homologyMap (doubleOriginalArrowMap (F.map p) (F.map q)
        (by simpa only [← F.map_comp] using F.congr_map w)) n := by
  have h := congrArg (fun a => homologyMap a n) (doubleOriginalArrowMap_functor_exchange F p q w)
  simpa only [homologyMap_comp] using h

end HomologicalComplex
