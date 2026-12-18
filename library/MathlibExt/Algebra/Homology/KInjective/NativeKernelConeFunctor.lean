/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.KInjective.CanonicalKernelPathFunctor

/-!
# Native cone maps of canonical path kernels

The actual native functor on cochain arrows sends `g` to `mappingCone (g⟦-1⟧')`
and a commuting square to its native strict cone map. The original signed cone
candidate of the path augmentation is natural for these actual maps.

The computed canonical kernels are naturally isomorphic to this native cone
functor. Composing with the earlier computed cone-model Isomorphism identifies
the comparison components with the actual native shift Isomorphisms. All source
and target maps are retained, including noninvertible coefficient squares.

Construction needs only preadditivity and binary biproducts; canonical-kernel
identification uses limits of parallel-pair diagrams. No global replacement or
K-injectivity transfer is asserted.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace CochainComplex

section Construction

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]

private theorem shiftedArrowSquare {g g' : Arrow (CochainComplex C ℤ)} (s : g ⟶ g') :
    (g.hom⟦(-1 : ℤ)⟧') ≫ (s.right⟦(-1 : ℤ)⟧') =
      (s.left⟦(-1 : ℤ)⟧') ≫ (g'.hom⟦(-1 : ℤ)⟧') := by
  simpa only [Functor.map_comp] using
    congrArg (fun f : g.left ⟶ g'.right => f⟦(-1 : ℤ)⟧') s.w.symm

/-- **The native shifted-arrow cone functor.**

**Hypotheses.** Let `C` be preadditive with binary biproducts. Actual cochain
arrows and commuting coefficient squares form the native Arrow category.

The object is \(N(g)=\operatorname{Cone}(g[-1])\). The map of a square
\((a,b):g\to g'\) is the actual native cone map with coefficients
\(a[-1],b[-1]\). Its laws are the native cone-map identity and composition.

Source: derived here. -/
def injectiveModelNativeConeFunctor :
    Arrow (CochainComplex C ℤ) ⥤ CochainComplex C ℤ where
  obj g := mappingCone (g.hom⟦(-1 : ℤ)⟧')
  map {g g'} s := mappingCone.map (g.hom⟦(-1 : ℤ)⟧') (g'.hom⟦(-1 : ℤ)⟧')
    (s.left⟦(-1 : ℤ)⟧') (s.right⟦(-1 : ℤ)⟧') (shiftedArrowSquare s)
  map_id g := by simp only [Functor.map_id, mappingCone.map_id]
  map_comp s t := by
    simp only [Functor.map_comp]
    rw [mappingCone.map_comp] <;> simp

private def nativeKernelShiftCancel :
    shiftFunctor (CochainComplex C ℤ) (-1 : ℤ) ⋙
      shiftFunctor (CochainComplex C ℤ) (1 : ℤ) ≅ 𝟭 (CochainComplex C ℤ) :=
  shiftFunctorCompIsoId (CochainComplex C ℤ) (-1 : ℤ) (1 : ℤ) (by decide)

private def nativeKernelBoundary (g : Arrow (CochainComplex C ℤ)) :
    (injectiveModelNativeConeFunctor (C := C)).obj g ⟶ g.left :=
  (mappingCone.triangle (g.hom⟦(-1 : ℤ)⟧')).mor₃ ≫
    ((nativeKernelShiftCancel (C := C)).app g.left).hom

private def nativeKernelToPath (g : Arrow (CochainComplex C ℤ)) :
    (injectiveModelNativeConeFunctor (C := C)).obj g ⟶ injectiveModelPath g.right :=
  mappingCone.map (g.hom⟦(-1 : ℤ)⟧') (𝟙 (g.right⟦(-1 : ℤ)⟧))
    (g.hom⟦(-1 : ℤ)⟧') (𝟙 (g.right⟦(-1 : ℤ)⟧)) (by simp)

private theorem nativeKernelBoundary_naturality
    {g g' : Arrow (CochainComplex C ℤ)} (s : g ⟶ g') :
    (injectiveModelNativeConeFunctor (C := C)).map s ≫ nativeKernelBoundary g' =
      nativeKernelBoundary g ≫ s.left := by
  have hm : (injectiveModelNativeConeFunctor (C := C)).map s ≫
      (mappingCone.triangle (g'.hom⟦(-1 : ℤ)⟧')).mor₃ =
      (mappingCone.triangle (g.hom⟦(-1 : ℤ)⟧')).mor₃ ≫
        (s.left⟦(-1 : ℤ)⟧')⟦(1 : ℤ)⟧' := by
    change mappingCone.map (g.hom⟦(-1 : ℤ)⟧') (g'.hom⟦(-1 : ℤ)⟧')
        (s.left⟦(-1 : ℤ)⟧') (s.right⟦(-1 : ℤ)⟧') (shiftedArrowSquare s) ≫ _ = _
    rw [mappingCone.map_eq_mapOfHomotopy]
    exact mappingCone.triangleMapOfHomotopy_comm₃ (Homotopy.ofEq (shiftedArrowSquare s))
  have hn : (s.left⟦(-1 : ℤ)⟧')⟦(1 : ℤ)⟧' ≫
      ((nativeKernelShiftCancel (C := C)).app g'.left).hom =
      ((nativeKernelShiftCancel (C := C)).app g.left).hom ≫ s.left :=
    (nativeKernelShiftCancel (C := C)).hom.naturality s.left
  change (injectiveModelNativeConeFunctor (C := C)).map s ≫
      ((mappingCone.triangle (g'.hom⟦(-1 : ℤ)⟧')).mor₃ ≫
        ((nativeKernelShiftCancel (C := C)).app g'.left).hom) =
    ((mappingCone.triangle (g.hom⟦(-1 : ℤ)⟧')).mor₃ ≫
      ((nativeKernelShiftCancel (C := C)).app g.left).hom) ≫ s.left
  calc
    _ = ((injectiveModelNativeConeFunctor (C := C)).map s ≫
        (mappingCone.triangle (g'.hom⟦(-1 : ℤ)⟧')).mor₃) ≫
        ((nativeKernelShiftCancel (C := C)).app g'.left).hom := (Category.assoc _ _ _).symm
    _ = ((mappingCone.triangle (g.hom⟦(-1 : ℤ)⟧')).mor₃ ≫
        (s.left⟦(-1 : ℤ)⟧')⟦(1 : ℤ)⟧') ≫
        ((nativeKernelShiftCancel (C := C)).app g'.left).hom :=
      congrArg (fun f => f ≫ ((nativeKernelShiftCancel (C := C)).app g'.left).hom) hm
    _ = (mappingCone.triangle (g.hom⟦(-1 : ℤ)⟧')).mor₃ ≫
        ((s.left⟦(-1 : ℤ)⟧')⟦(1 : ℤ)⟧' ≫
          ((nativeKernelShiftCancel (C := C)).app g'.left).hom) := Category.assoc _ _ _
    _ = (mappingCone.triangle (g.hom⟦(-1 : ℤ)⟧')).mor₃ ≫
        (((nativeKernelShiftCancel (C := C)).app g.left).hom ≫ s.left) :=
      congrArg (fun f => (mappingCone.triangle (g.hom⟦(-1 : ℤ)⟧')).mor₃ ≫ f) hn
    _ = ((mappingCone.triangle (g.hom⟦(-1 : ℤ)⟧')).mor₃ ≫
        ((nativeKernelShiftCancel (C := C)).app g.left).hom) ≫ s.left :=
      (Category.assoc _ _ _).symm

private theorem nativeKernelToPath_naturality
    {g g' : Arrow (CochainComplex C ℤ)} (s : g ⟶ g') :
    (injectiveModelNativeConeFunctor (C := C)).map s ≫ nativeKernelToPath g' =
      nativeKernelToPath g ≫ (injectiveModelPathFunctor (C := C)).map s.right := by
  change mappingCone.map (g.hom⟦(-1 : ℤ)⟧') (g'.hom⟦(-1 : ℤ)⟧')
      (s.left⟦(-1 : ℤ)⟧') (s.right⟦(-1 : ℤ)⟧') _ ≫
      mappingCone.map (g'.hom⟦(-1 : ℤ)⟧') (𝟙 (g'.right⟦(-1 : ℤ)⟧))
        (g'.hom⟦(-1 : ℤ)⟧') (𝟙 (g'.right⟦(-1 : ℤ)⟧)) _ =
    mappingCone.map (g.hom⟦(-1 : ℤ)⟧') (𝟙 (g.right⟦(-1 : ℤ)⟧))
      (g.hom⟦(-1 : ℤ)⟧') (𝟙 (g.right⟦(-1 : ℤ)⟧)) _ ≫
      mappingCone.map (𝟙 (g.right⟦(-1 : ℤ)⟧)) (𝟙 (g'.right⟦(-1 : ℤ)⟧))
        (s.right⟦(-1 : ℤ)⟧') (s.right⟦(-1 : ℤ)⟧') _
  rw [← mappingCone.map_comp, ← mappingCone.map_comp]
  simpa only [Category.id_comp, Category.comp_id, shiftedArrowSquare s]

/-- **The actual signed kernel candidate is coefficient-natural.**

**Hypotheses.** Let `C` be preadditive with binary biproducts and let `s:g ⟶ g'`
be an arbitrary actual cochain-arrow square. Let `N` be the native shifted-cone
functor, `A` the actual augmentation functor, and `κ_g` the original signed
candidate of `f_g=(g,p_J)`.

The exact square is \(\kappa_{g'}\circ N(s)=A(s)_{\rm left}\circ\kappa_g\).
It uses the native third-map identity and strict cone-map composition, keeping
the original coefficients and negative boundary.

Source: derived here. -/
@[reassoc]
theorem injectiveModelKernelCandidate_naturality
    {g g' : Arrow (CochainComplex C ℤ)} (s : g ⟶ g') :
    (injectiveModelNativeConeFunctor (C := C)).map s ≫
        injectiveModelKernelCandidate g'.hom =
      injectiveModelKernelCandidate g.hom ≫
        ((injectiveModelAugmentationFunctor (C := C)).map s).left := by
  have hb : (injectiveModelNativeConeFunctor (C := C)).map s ≫
      (-nativeKernelBoundary g') = (-nativeKernelBoundary g) ≫ s.left := by
    rw [Preadditive.comp_neg, nativeKernelBoundary_naturality, Preadditive.neg_comp]
  have hm := nativeKernelToPath_naturality s
  apply biprod.hom_ext
  · simpa [injectiveModelKernelCandidate, injectiveModelAugmentationFunctor,
      nativeKernelBoundary, Category.assoc] using hb
  · simpa [injectiveModelKernelCandidate, injectiveModelAugmentationFunctor,
      nativeKernelToPath, Category.assoc] using hm

end Construction

section KernelComparison

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  [HasLimitsOfShape WalkingParallelPair C]

private def nativeKernelModelIso (g : Arrow (CochainComplex C ℤ)) :
    kernel (injectiveModelFibration g.hom) ≅ mappingCone (g.hom⟦(-1 : ℤ)⟧') :=
  injectiveModelFibrationKernelIso g.hom ≪≫ (mappingCone.shiftIso g.hom (-1))

private theorem nativeKernelModelIso_inv (g : Arrow (CochainComplex C ℤ)) :
    (nativeKernelModelIso g).inv =
      kernel.lift (injectiveModelFibration g.hom) (injectiveModelKernelCandidate g.hom)
        (injectiveModelKernelCandidate_comp g.hom) := by
  simp only [nativeKernelModelIso, injectiveModelFibrationKernelIso, Iso.trans_inv,
    Iso.symm_inv, Category.assoc, Iso.inv_hom_id_assoc]
  rfl

private theorem nativeKernelModelIso_naturality
    {g g' : Arrow (CochainComplex C ℤ)} (s : g ⟶ g') :
    (injectiveModelKernelFunctor (C := C)).map s ≫ (nativeKernelModelIso g').hom =
      (nativeKernelModelIso g).hom ≫ (injectiveModelNativeConeFunctor (C := C)).map s := by
  have hl : (injectiveModelNativeConeFunctor (C := C)).map s ≫
      (nativeKernelModelIso g').inv =
      (nativeKernelModelIso g).inv ≫ (injectiveModelKernelFunctor (C := C)).map s := by
    rw [nativeKernelModelIso_inv, nativeKernelModelIso_inv]
    apply kernel.hom_ext
    simpa [injectiveModelKernelFunctor, Category.assoc] using
      injectiveModelKernelCandidate_naturality s
  apply (cancel_mono (nativeKernelModelIso g').inv).mp
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hl]
  simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- **Canonical kernels identify naturally with native cone maps.**

**Hypotheses.** Let `C` be preadditive with binary biproducts and limits of
parallel-pair diagrams. Let `K` be the actual canonical kernel functor of path
augmentations and `N` the native functor \(g\mapsto\operatorname{Cone}(g[-1])\).

The computed kernel Isos give \(K\cong N\), and every coefficient square
is exactly the actual native cone-map square. The inverse components are the
original `kernel.lift` of `κ_g`, proved coefficient-natural above.

Source: derived here. -/
def injectiveModelNativeKernelConeFunctorIso :
    injectiveModelKernelFunctor (C := C) ≅ injectiveModelNativeConeFunctor (C := C) :=
  NatIso.ofComponents nativeKernelModelIso (by
    intro g g' s
    exact nativeKernelModelIso_naturality s)

/-- **The prior computed cone model has native shift components.**

**Hypotheses.** Let `C` be preadditive with binary biproducts and limits of
parallel-pair diagrams. Let `V` be the prior computed \(\operatorname{Cone}(g)[-1]\)
model functor, `K` the actual kernel functor, and `N` the native shifted-arrow
cone functor. Use their computed kernel comparisons above.

The actual composite \(V\cong K\cong N\) has component equal to the
native \(\operatorname{shiftIso}(g,-1)\). This identifies its coefficient
maps with the native cone-map presentation through the actual shift Isos.

Source: derived here. -/
def injectiveModelCanonicalToNativeConeFunctorIso :
    injectiveModelCanonicalConeFunctor (C := C) ≅
      injectiveModelNativeConeFunctor (C := C) :=
  (injectiveModelKernelConeFunctorIso (C := C)).symm ≪≫
    injectiveModelNativeKernelConeFunctorIso

@[simp]
theorem injectiveModelCanonicalToNativeConeFunctorIso_app
    (g : Arrow (CochainComplex C ℤ)) :
    (injectiveModelCanonicalToNativeConeFunctorIso (C := C)).app g =
      mappingCone.shiftIso g.hom (-1) := by
  apply Iso.ext
  simp [injectiveModelCanonicalToNativeConeFunctorIso,
    injectiveModelKernelConeFunctorIso, injectiveModelNativeKernelConeFunctorIso,
    nativeKernelModelIso, Category.assoc]

end KernelComparison

end CochainComplex
