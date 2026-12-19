/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.KInjective.NativeKernelConeFunctor
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import Mathlib.CategoryTheory.Shift.CommShift
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import MathlibExt.Algebra.Homology.KInjective.AdditiveConeComponents

/-!
# Additive images of actual path and kernel models

An arbitrary additive functor on the underlying preadditive categories has
a native mapped-complex shift comparison and a native cone comparison. Their
actual components construct an Isomorphism from the image of a target path to
the path of the mapped target, and from the image of the shifted comparison cone
to the shifted cone of the mapped comparison.

The computed canonical kernel models then give an actual kernel-model image
Isomorphism. Its compatibility with those same cone-model computations is an
equality of Isomorphisms. The construction supplies no preservation of
K-injectivity for arbitrary additive functors.

Category carrier and morphism universes are independent. Canonical kernel
objects use only the stated parallel-pair limits; no infinite-product or derived
category existence hypothesis is used.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD

namespace CochainComplex

section Construction

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasBinaryBiproducts C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasBinaryBiproducts D]

private def identityConeIso {K L : CochainComplex D ℤ} (e : K ≅ L) :
    mappingCone (𝟙 K) ≅ mappingCone (𝟙 L) where
  hom := mappingCone.map (𝟙 K) (𝟙 L) e.hom e.hom (by simp)
  inv := mappingCone.map (𝟙 L) (𝟙 K) e.inv e.inv (by simp)
  hom_inv_id := by
    rw [← mappingCone.map_comp]
    simp only [Iso.hom_inv_id, mappingCone.map_id]
  inv_hom_id := by
    rw [← mappingCone.map_comp]
    simp only [Iso.inv_hom_id, mappingCone.map_id]

/-- **The actual additive image of a contractible target path.**

**Hypotheses.** Let `C,D` be preadditive with binary biproducts and independent
universes, let `F : C ⥤ D` be additive, and let `J : CochainComplex C ℤ`.
Write \(H=F_*\) for the actual mapped-complex functor and
\(P(J)=\operatorname{Cone}(\operatorname{id}_{J[-1]})\).

The native cone comparison and the actual native shift Iso construct
\(H(P(J))\cong P(H(J))\). The shift component is the canonical mapped-complex
shift Iso, rather than a supplied path-Isomorphism hypothesis.

Source: derived here. -/
def additiveMappedPathIso (F : C ⥤ D) [F.Additive] (J : CochainComplex C ℤ) :
    (F.mapHomologicalComplex (.up ℤ)).obj (injectiveModelPath J) ≅
      injectiveModelPath ((F.mapHomologicalComplex (.up ℤ)).obj J) := by
  let H := F.mapHomologicalComplex (.up ℤ)
  let e₀ : H.obj (injectiveModelPath J) ≅ mappingCone (𝟙 (H.obj (J⟦(-1 : ℤ)⟧))) := by
    simpa only [injectiveModelPath, Functor.map_id] using
      mappingCone.mapHomologicalComplexIso (𝟙 (J⟦(-1 : ℤ)⟧)) F
  exact e₀ ≪≫ identityConeIso ((H.commShiftIso (-1)).app J)

/-- **The actual additive image of the shifted comparison cone.**

**Hypotheses.** Let `C,D` be preadditive with binary biproducts, let
`F : C ⥤ D` be additive, and let `g : I ⟶ J` be an actual integer-indexed
cochain comparison. Set \(H=F_*\).

The canonical native shift and cone comparisons construct
\(H(\operatorname{Cone}(g)[-1])\cong\operatorname{Cone}(H(g))[-1]\).
Both maps are the native additive comparison maps of the original complex
and comparison `g`.

Source: derived here. -/
def additiveMappedComparisonConeIso (F : C ⥤ D) [F.Additive]
    {I J : CochainComplex C ℤ} (g : I ⟶ J) :
    (F.mapHomologicalComplex (.up ℤ)).obj ((mappingCone g)⟦(-1 : ℤ)⟧) ≅
      (mappingCone ((F.mapHomologicalComplex (.up ℤ)).map g))⟦(-1 : ℤ)⟧ :=
  ((F.mapHomologicalComplex (.up ℤ)).commShiftIso (-1)).app (mappingCone g) ≪≫
    (shiftFunctor (CochainComplex D ℤ) (-1 : ℤ)).mapIso
      (mappingCone.mapHomologicalComplexIso g F)

private theorem mappedShiftTermIso_inv (F : C ⥤ D) [F.Additive]
    (K : CochainComplex C ℤ) (n i m : ℤ) (hm : m = i + n) :
    F.map (K.shiftFunctorObjXIso n i m hm).inv =
      (((F.mapHomologicalComplex (.up ℤ)).obj K).shiftFunctorObjXIso n i m hm).inv := by
  subst m
  simp [CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq]

private theorem coneTriangle_third_component {I J : CochainComplex C ℤ}
    (g : I ⟶ J) (q : ℤ) :
    (mappingCone.triangle g).mor₃.f q =
      -(mappingCone.fst g).1.v q (q + 1) rfl ≫
        (I.shiftFunctorObjXIso 1 q (q + 1) rfl).inv := by
  rw [mappingCone.ext_from_iff (φ := g) (i := q + 1) (j := q) (hij := rfl)]
  constructor
  · simp [Category.assoc, mappingCone.inl_v_triangle_mor₃_f]
  · simp [Category.assoc, mappingCone.inr_f_triangle_mor₃_f]

private theorem mappedConeTriangle_third (F : C ⥤ D) [F.Additive]
    {I J : CochainComplex C ℤ} (g : I ⟶ J) :
    (mappingCone.mapHomologicalComplexIso g F).hom ≫
        (mappingCone.triangle ((F.mapHomologicalComplex (.up ℤ)).map g)).mor₃ =
      (F.mapHomologicalComplex (.up ℤ)).map (mappingCone.triangle g).mor₃ ≫
        ((F.mapHomologicalComplex (.up ℤ)).commShiftIso 1).hom.app I := by
  ext q
  change (mappingCone.mapHomologicalComplexIso g F).hom.f q ≫
      (mappingCone.triangle ((F.mapHomologicalComplex (.up ℤ)).map g)).mor₃.f q =
    F.map ((mappingCone.triangle g).mor₃.f q) ≫
      (((F.mapHomologicalComplex (.up ℤ)).commShiftIso 1).hom.app I).f q
  rw [Functor.mapHomologicalComplex_commShiftIso_hom_app_f]
  rw [coneTriangle_third_component, coneTriangle_third_component]
  simp only [Category.comp_id, Functor.map_comp, Functor.map_neg, mappedShiftTermIso_inv]
  rw [← Category.assoc, Preadditive.comp_neg, additiveConeComparison_fst_component,
    Preadditive.neg_comp]

private def additivePathShiftCancel :
    shiftFunctor (CochainComplex C ℤ) (-1 : ℤ) ⋙
      shiftFunctor (CochainComplex C ℤ) (1 : ℤ) ≅ 𝟭 (CochainComplex C ℤ) :=
  shiftFunctorCompIsoId (CochainComplex C ℤ) (-1 : ℤ) (1 : ℤ) (by decide)

/-- **The actual mapped path retains its original projection.**

**Hypotheses.** Let `C,D` be preadditive with binary biproducts and independent
universes, let `F : C ⥤ D` be additive, and let `J : CochainComplex C ℤ`.
Write \(H=F_*\), \(P(J)=\operatorname{Cone}(\operatorname{id}_{J[-1]})\),
and \(p_J:P(J)\to J\) for the original native third map followed by
actual shift cancellation. Let \(a_J:H(P(J))\cong P(H(J))\) be the
constructed additive path comparison.

The actual projection equation is \(p_{H(J)}\circ a_J=H(p_J)\).
It retains the native negative first projection and the canonical shift
cancellation, with no path-Isomorphism hypothesis or KI preservation premise.

Source: derived here. -/
@[reassoc]
theorem additiveMappedPathIso_projection (F : C ⥤ D) [F.Additive]
    (J : CochainComplex C ℤ) :
    (additiveMappedPathIso F J).hom ≫
        injectiveModelPathProjection ((F.mapHomologicalComplex (.up ℤ)).obj J) =
      (F.mapHomologicalComplex (.up ℤ)).map (injectiveModelPathProjection J) := by
  let H := F.mapHomologicalComplex (.up ℤ)
  let U := J⟦(-1 : ℤ)⟧
  let χ := (H.commShiftIso (-1)).app J
  let e₀ : H.obj (injectiveModelPath J) ≅ mappingCone (𝟙 (H.obj U)) := by
    simpa only [injectiveModelPath, Functor.map_id] using
      mappingCone.mapHomologicalComplexIso (𝟙 U) F
  have hc : e₀.hom ≫ (mappingCone.triangle (𝟙 (H.obj U))).mor₃ =
      H.map (mappingCone.triangle (𝟙 U)).mor₃ ≫ (H.commShiftIso 1).hom.app U := by
    simpa only [Functor.map_id] using mappedConeTriangle_third F (𝟙 U)
  have hi : (identityConeIso χ).hom ≫
      (mappingCone.triangle (𝟙 ((H.obj J)⟦(-1 : ℤ)⟧))).mor₃ =
      (mappingCone.triangle (𝟙 (H.obj U))).mor₃ ≫ χ.hom⟦(1 : ℤ)⟧' := by
    change mappingCone.map (𝟙 (H.obj U)) (𝟙 ((H.obj J)⟦(-1 : ℤ)⟧))
        χ.hom χ.hom (by simp) ≫ _ = _
    rw [mappingCone.map_eq_mapOfHomotopy]
    exact mappingCone.triangleMapOfHomotopy_comm₃ (Homotopy.ofEq (by simp))
  have hs : H.map ((additivePathShiftCancel (C := C)).app J).hom =
      (H.commShiftIso 1).hom.app U ≫ χ.hom⟦(1 : ℤ)⟧' ≫
        ((additivePathShiftCancel (C := D)).app (H.obj J)).hom :=
    Functor.map_shiftFunctorCompIsoId_hom_app H J (-1) 1 (by decide)
  change (e₀.hom ≫ (identityConeIso χ).hom) ≫
      ((mappingCone.triangle (𝟙 ((H.obj J)⟦(-1 : ℤ)⟧))).mor₃ ≫
        ((additivePathShiftCancel (C := D)).app (H.obj J)).hom) =
    H.map ((mappingCone.triangle (𝟙 U)).mor₃ ≫
      ((additivePathShiftCancel (C := C)).app J).hom)
  calc
    _ = e₀.hom ≫ ((identityConeIso χ).hom ≫
        (mappingCone.triangle (𝟙 ((H.obj J)⟦(-1 : ℤ)⟧))).mor₃) ≫
        ((additivePathShiftCancel (C := D)).app (H.obj J)).hom := by
      simp only [Category.assoc]
    _ = e₀.hom ≫ ((mappingCone.triangle (𝟙 (H.obj U))).mor₃ ≫ χ.hom⟦(1 : ℤ)⟧') ≫
        ((additivePathShiftCancel (C := D)).app (H.obj J)).hom := by rw [hi]
    _ = (e₀.hom ≫ (mappingCone.triangle (𝟙 (H.obj U))).mor₃) ≫ χ.hom⟦(1 : ℤ)⟧' ≫
        ((additivePathShiftCancel (C := D)).app (H.obj J)).hom := by
      simp only [Category.assoc]
    _ = H.map (mappingCone.triangle (𝟙 U)).mor₃ ≫
        ((H.commShiftIso 1).hom.app U ≫ χ.hom⟦(1 : ℤ)⟧' ≫
          ((additivePathShiftCancel (C := D)).app (H.obj J)).hom) := by
      rw [hc]; simp only [Category.assoc]
    _ = H.map (mappingCone.triangle (𝟙 U)).mor₃ ≫
        H.map ((additivePathShiftCancel (C := C)).app J).hom := by rw [← hs]
    _ = H.map ((mappingCone.triangle (𝟙 U)).mor₃ ≫
        ((additivePathShiftCancel (C := C)).app J).hom) := (H.map_comp _ _).symm

end Construction

section KernelModels

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasBinaryBiproducts C]
  [HasLimitsOfShape WalkingParallelPair C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasBinaryBiproducts D]
  [HasLimitsOfShape WalkingParallelPair D]

/-- **The actual additive image of a computed path-kernel model.**

**Hypotheses.** Let `C,D` be preadditive with binary biproducts and limits of
parallel-pair diagrams, let `F : C ⥤ D` be additive, and let `g : I ⟶ J`
be an actual cochain map. Set \(H=F_*\) and \(f_g=(g,p_J)\).

The computed canonical kernel Isos and native shift/cone comparisons construct
\(H(\ker(f_g))\cong\ker(f_{H(g)})\). The source and target are the actual
canonical kernel objects of the two constructed path augmentations.

Source: derived here. -/
def additiveMappedPathKernelIso (F : C ⥤ D) [F.Additive]
    {I J : CochainComplex C ℤ} (g : I ⟶ J) :
    (F.mapHomologicalComplex (.up ℤ)).obj (kernel (injectiveModelFibration g)) ≅
      kernel (injectiveModelFibration ((F.mapHomologicalComplex (.up ℤ)).map g)) :=
  (F.mapHomologicalComplex (.up ℤ)).mapIso (injectiveModelFibrationKernelIso g) ≪≫
    additiveMappedComparisonConeIso F g ≪≫
      (injectiveModelFibrationKernelIso ((F.mapHomologicalComplex (.up ℤ)).map g)).symm

/-- **The mapped kernel Iso retains its original cone-model computation.**

**Hypotheses.** Let `C,D` be preadditive with binary biproducts and limits of
parallel-pair diagrams, let `F : C ⥤ D` be additive, and let `g : I ⟶ J`
be a cochain comparison. Set \(H=F_*\), let \(e_g\) and \(e_{H(g)}\)
be the computed kernel Isos, and let \(c_g\) be the actual mapped-cone Iso.

For the constructed mapped-kernel Iso \(k_g\), the exact identity is
\(e_{H(g)}\circ k_g=c_g\circ H(e_g)\). Thus the actual native cone/shift
computation is retained by the mapped canonical kernel model.

Source: derived here. -/
theorem additiveMappedPathKernelIso_cone_model (F : C ⥤ D) [F.Additive]
    {I J : CochainComplex C ℤ} (g : I ⟶ J) :
    additiveMappedPathKernelIso F g ≪≫
        injectiveModelFibrationKernelIso ((F.mapHomologicalComplex (.up ℤ)).map g) =
      (F.mapHomologicalComplex (.up ℤ)).mapIso (injectiveModelFibrationKernelIso g) ≪≫
        additiveMappedComparisonConeIso F g := by
  simp [additiveMappedPathKernelIso, Iso.trans_assoc]

end KernelModels

end CochainComplex
