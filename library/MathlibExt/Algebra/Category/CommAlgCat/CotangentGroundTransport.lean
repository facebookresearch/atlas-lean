/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.ChangeOfRings
public import MathlibExt.Algebra.Category.CommAlgCat.PolynomialGroundTransport
public import MathlibExt.Algebra.Category.CommAlgCat.CotangentFunctorTransport
public import MathlibExt.RingTheory.Kaehler.CoefficientRingSquare

/-!
# Actual canonical cotangent transport for original ground-ring squares

The original ring square k→A to K→B produces actual canonical polynomial
level maps. Their structural and augmentation equations have already been
proved from the genuine augmented construction. The native semilinear
differential/tensor provider therefore gives the actual coefficient maps.
Generator extensionality and the original operator equations prove their
whole simplicial naturality. Native restriction and its scalar-extension
adjunction give the genuine B-linear simplicial map.

All tensors, scalar actions, resolution operators and polynomial maps are
the original ones. Identity and composition use the native scalar-extension
unitor/compositor; no desired comparison, exactness or flatness is input.
The native alternating and Moore comparisons then construct an actual
normalized chain map and its derived-category image. A derived base-change
isomorphism or transitivity triangle is a separate theorem.

The displayed ring-arrow category uses one stable common carrier universe;
original independent universes enter that category by the existing explicit
ULift adapter. Reference: Stacks Project 92.6--92.7; Loday 3.5.4--3.5.8.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite AlgebraicTopology
open scoped Simplicial TensorProduct ChangeOfRings

universe w d

namespace CommAlgCat.CotangentGroundTransport

open PolynomialGroundTransport PolynomialRingArrowFixedGround

variable (k : Type w) [CommRing k] (A : CommAlgCat.{w} k)

/-- The actual degreewise presentations of the original terminal augmented model. -/
abbrev presentation (i : SimplexCategoryᵒᵖ) : Over A :=
  (Over.lift ((polynomialResolutionOverFunctor.{w, 0} k A).obj (Over.mk (𝟙 A))).left
    ((polynomialResolutionOverFunctor.{w, 0} k A).obj (Over.mk (𝟙 A))).hom).obj i

/-- The already defined canonical cotangent simplicial object. -/
abbrev canonicalSimplicial : SimplicialObject (ModuleCat.{w} A) :=
  (polynomialCotangentSimplicialFunctor.{w, 0} k A).obj (Over.mk (𝟙 A))

variable {k A} {K : Type w} [CommRing K] {B : CommAlgCat.{w} K}

/-- The original right component of the ring square, with the original algebra carriers. -/
abbrev coefficientRingMap (f : (toArrow k).obj A ⟶ (toArrow K).obj B) : A →+* B :=
  f.right.hom

/-- The native semilinear composition uses the actual composite ring square. -/
instance coefficientRingMapCompTriple {K' : Type w} [CommRing K'] {C : CommAlgCat.{w} K'}
    (f : (toArrow k).obj A ⟶ (toArrow K).obj B)
    (g : (toArrow K).obj B ⟶ (toArrow K').obj C) :
    RingHomCompTriple (coefficientRingMap f) (coefficientRingMap g)
      (coefficientRingMap (f ≫ g)) := ⟨rfl⟩

/-- The actual three original ring maps form the earned degreewise coefficient square. -/
def coefficientSquare (f : (toArrow k).obj A ⟶ (toArrow K).obj B)
    (i : SimplexCategoryᵒᵖ) :
    letI := cotangentAlgebra.{w, 0} k A (presentation k A i)
    letI := cotangentAlgebra.{w, 0} K B (presentation K B i)
    KaehlerDifferential.CoefficientRingSquare k K
      (presentation k A i).left (presentation K B i).left A B := by
  letI := cotangentAlgebra.{w, 0} k A (presentation k A i)
  letI := cotangentAlgebra.{w, 0} K B (presentation K B i)
  exact
    { ground := f.left.hom
      algebra := ringMap f i
      coefficient := coefficientRingMap f
      ground_commutes := ringMap_ground_commutes f i
      augmentation_commutes := by
        change (coefficientRingMap f).comp
            ((polynomialResolution k A).hom.app i).hom.toRingHom =
          ((polynomialResolution K B).hom.app i).hom.toRingHom.comp (ringMap f i)
        exact ringMap_augmentation_commutes f i }

/-- Native semilinear differential/tensor transport between the actual canonical levels. -/
def coefficientMap (f : (toArrow k).obj A ⟶ (toArrow K).obj B)
    (i : SimplexCategoryᵒᵖ) :
    (canonicalSimplicial k A).obj i →ₛₗ[coefficientRingMap f] (canonicalSimplicial K B).obj i := by
  letI := cotangentAlgebra.{w, 0} k A (presentation k A i)
  letI := cotangentAlgebra.{w, 0} K B (presentation K B i)
  exact KaehlerDifferential.coefficientMapOfRingSquare (coefficientSquare f i)

/-- The characteristic map uses the original coefficient and original polynomial map. -/
@[simp]
theorem coefficientMap_tensor (f : (toArrow k).obj A ⟶ (toArrow K).obj B)
    (i : SimplexCategoryᵒᵖ) (a : A) (p : (polynomialResolution k A).left.obj i) :
    coefficientMap f i (cotangentTensor.{w, 0} k A (presentation k A i) a p) =
      cotangentTensor.{w, 0} K B (presentation K B i) ((coefficientRingMap f) a) (ringMap f i p) := by
  letI := cotangentAlgebra.{w, 0} k A (presentation k A i)
  letI := cotangentAlgebra.{w, 0} K B (presentation K B i)
  exact KaehlerDifferential.coefficientMapOfRingSquare_tmul_D (coefficientSquare f i) a p

/-- The original algebra-operator equation proves the whole semilinear naturality law. -/
theorem coefficientMap_naturality (f : (toArrow k).obj A ⟶ (toArrow K).obj B)
    {i j : SimplexCategoryᵒᵖ} (θ : i ⟶ j) :
    (coefficientMap f j).comp ((canonicalSimplicial k A).map θ).hom =
      ((canonicalSimplicial K B).map θ).hom.comp (coefficientMap f i) := by
  letI := cotangentAlgebra.{w, 0} k A (presentation k A i)
  letI := cotangentAlgebra.{w, 0} K B (presentation K B j)
  apply KaehlerDifferential.coefficientSemilinear_hom_ext
  intro p
  change coefficientMap f j (((canonicalSimplicial k A).map θ).hom
      (cotangentTensor.{w, 0} k A (presentation k A i) 1 p)) =
    ((canonicalSimplicial K B).map θ).hom
      (coefficientMap f i (cotangentTensor.{w, 0} k A (presentation k A i) 1 p))
  let PA := (polynomialResolutionOverFunctor.{w, 0} k A).obj (Over.mk (𝟙 A))
  let PB := (polynomialResolutionOverFunctor.{w, 0} K B).obj (Over.mk (𝟙 B))
  let x : (canonicalSimplicial k A).obj i := cotangentTensor.{w, 0} k A (presentation k A i) 1 p
  let dA := ((canonicalSimplicial k A).map θ).hom
  let dB := ((canonicalSimplicial K B).map θ).hom
  have hA : dA x = cotangentTensor.{w, 0} k A (presentation k A j) 1
      (((polynomialResolution k A).left.map θ).hom p) :=
    cotangentSimplicial_map_tensor.{w, 0} k A PA θ 1 p
  have hB : dB (cotangentTensor.{w, 0} K B (presentation K B i) ((coefficientRingMap f) 1)
      (ringMap f i p)) = cotangentTensor.{w, 0} K B (presentation K B j) ((coefficientRingMap f) 1)
      (((polynomialResolution K B).left.map θ).hom (ringMap f i p)) :=
    cotangentSimplicial_map_tensor.{w, 0} K B PB θ ((coefficientRingMap f) 1) (ringMap f i p)
  have hR := RingHom.congr_fun (ringMap_naturality f θ) p
  have hi := coefficientMap_tensor f i (1 : A) p
  have hj := coefficientMap_tensor f j (1 : A) (((polynomialResolution k A).left.map θ).hom p)
  exact (congrArg (coefficientMap f j) hA).trans
    (hj.trans ((congrArg (cotangentTensor.{w, 0} K B (presentation K B j) ((coefficientRingMap f) 1))
      hR).trans (hB.symm.trans (congrArg dB hi.symm))))

/-- Original identity squares induce the original coefficient identities. -/
@[simp]
theorem coefficientMap_id (i : SimplexCategoryᵒᵖ) :
    coefficientMap (𝟙 ((toArrow k).obj A)) i =
      (LinearMap.id : (canonicalSimplicial k A).obj i →ₗ[A]
        (canonicalSimplicial k A).obj i) := by
  letI := cotangentAlgebra.{w, 0} k A (presentation k A i)
  apply KaehlerDifferential.coefficientSemilinear_hom_ext
  intro p
  let x : (canonicalSimplicial k A).obj i := cotangentTensor.{w, 0} k A (presentation k A i) 1 p
  change coefficientMap (𝟙 ((toArrow k).obj A)) i x = x
  have ht := coefficientMap_tensor (𝟙 ((toArrow k).obj A)) i (1 : A) p
  have h := congrArg (fun g => g.left.app i |>.right.hom p) (resolutionMap_id (k := k) (A := A))
  change ringMap (𝟙 ((toArrow k).obj A)) i p = p at h
  exact ht.trans
    ((congrArg (fun a : A => cotangentTensor.{w, 0} k A (presentation k A i) a
      (ringMap (𝟙 ((toArrow k).obj A)) i p))
      (map_one (coefficientRingMap (𝟙 ((toArrow k).obj A))))).trans
      (congrArg (cotangentTensor.{w, 0} k A (presentation k A i) 1) h))

/-- Original composite squares induce actual composites of the semilinear maps. -/
theorem coefficientMap_comp {K' : Type w} [CommRing K'] {C : CommAlgCat.{w} K'}
    (f : (toArrow k).obj A ⟶ (toArrow K).obj B)
    (g : (toArrow K).obj B ⟶ (toArrow K').obj C) (i : SimplexCategoryᵒᵖ) :
    coefficientMap (f ≫ g) i = (coefficientMap g i).comp (coefficientMap f i) := by
  letI := cotangentAlgebra.{w, 0} k A (presentation k A i)
  letI := cotangentAlgebra.{w, 0} K' C (presentation K' C i)
  apply KaehlerDifferential.coefficientSemilinear_hom_ext
  intro p
  let x : (canonicalSimplicial k A).obj i := cotangentTensor.{w, 0} k A (presentation k A i) 1 p
  change coefficientMap (f ≫ g) i x = coefficientMap g i (coefficientMap f i x)
  have hi := coefficientMap_tensor f i (1 : A) p
  have hj := coefficientMap_tensor g i ((coefficientRingMap f) 1) (ringMap f i p)
  have ht := coefficientMap_tensor (f ≫ g) i (1 : A) p
  have h := congrArg (fun h => h.left.app i |>.right.hom p) (resolutionMap_comp f g)
  change ringMap (f ≫ g) i p = ringMap g i (ringMap f i p) at h
  have hscalar : (coefficientRingMap (f ≫ g)) 1 =
      (coefficientRingMap g) ((coefficientRingMap f) 1) :=
    (map_one _).trans ((congrArg (coefficientRingMap g) (map_one (coefficientRingMap f))).trans
      (map_one (coefficientRingMap g))).symm
  exact ht.trans
    ((congrArg (fun a : C => cotangentTensor.{w, 0} K' C (presentation K' C i) a
      (ringMap (f ≫ g) i p)) hscalar).trans
      ((congrArg (cotangentTensor.{w, 0} K' C (presentation K' C i)
        ((coefficientRingMap g) ((coefficientRingMap f) 1))) h).trans
        (hj.symm.trans (congrArg (coefficientMap g i) hi.symm))))

/-- Native restriction bundles the original semilinear maps as an actual simplicial map. -/
def restrictSimplicialMap (f : (toArrow k).obj A ⟶ (toArrow K).obj B) :
    canonicalSimplicial k A ⟶ canonicalSimplicial K B ⋙
      ModuleCat.restrictScalars (coefficientRingMap f) where
  app i := ModuleCat.semilinearMapAddEquiv (coefficientRingMap f)
    ((canonicalSimplicial k A).obj i) ((canonicalSimplicial K B).obj i) (coefficientMap f i)
  naturality {i j} θ := by
    apply ModuleCat.hom_ext
    ext x
    exact LinearMap.congr_fun (coefficientMap_naturality f θ) x

/-- The native scalar-extension adjunction constructs the genuine B-linear simplicial map. -/
def simplicialMap (f : (toArrow k).obj A ⟶ (toArrow K).obj B) :
    canonicalSimplicial k A ⋙ ModuleCat.extendScalars (coefficientRingMap f) ⟶
      canonicalSimplicial K B :=
  Functor.whiskerRight (restrictSimplicialMap f) (ModuleCat.extendScalars (coefficientRingMap f)) ≫
    (Functor.associator (canonicalSimplicial K B) (ModuleCat.restrictScalars (coefficientRingMap f))
      (ModuleCat.extendScalars (coefficientRingMap f))).hom ≫
    Functor.whiskerLeft (canonicalSimplicial K B)
      (ModuleCat.extendRestrictScalarsAdj (coefficientRingMap f)).counit ≫
    (Functor.rightUnitor (canonicalSimplicial K B)).hom

/-- The actual adjunction sends a unit tensor to the original semilinear value. -/
@[simp]
theorem simplicialMap_one_tmul (f : (toArrow k).obj A ⟶ (toArrow K).obj B)
    (i : SimplexCategoryᵒᵖ) (x : (canonicalSimplicial k A).obj i) :
    (simplicialMap f).app i ((1 : B) ⊗ₜ[A, coefficientRingMap f] x) = coefficientMap f i x := by
  let σ := coefficientRingMap f
  let M := (canonicalSimplicial k A).obj i
  let N := (canonicalSimplicial K B).obj i
  let u : M ⟶ (ModuleCat.restrictScalars σ).obj N := (restrictSimplicialMap f).app i
  let c : (ModuleCat.extendScalars σ).obj ((ModuleCat.restrictScalars σ).obj N) ⟶ N :=
    (ModuleCat.extendRestrictScalarsAdj σ).counit.app N
  have hu : ((ModuleCat.extendScalars σ).map u).hom ((1 : B) ⊗ₜ[A, σ] x) =
      (1 : B) ⊗ₜ[A, σ] u.hom x := ModuleCat.ExtendScalars.map_tmul σ u 1 x
  have hc : c.hom ((1 : B) ⊗ₜ[A, σ] u.hom x) = u.hom x :=
    ModuleCat.extendRestrictScalarsAdj_counit_app_apply_one_tmul σ N (u.hom x)
  change c.hom (((ModuleCat.extendScalars σ).map u).hom ((1 : B) ⊗ₜ[A, σ] x)) =
    coefficientMap f i x
  exact (congrArg c.hom hu).trans hc

/-- The genuine extended map has the nested coefficient/differential tensor formula. -/
theorem simplicialMap_tensor (f : (toArrow k).obj A ⟶ (toArrow K).obj B)
    (i : SimplexCategoryᵒᵖ) (b : B) (a : A)
    (p : (polynomialResolution k A).left.obj i) :
    (simplicialMap f).app i
      (b ⊗ₜ[A, coefficientRingMap f] cotangentTensor.{w, 0} k A (presentation k A i) a p) =
        cotangentTensor.{w, 0} K B (presentation K B i) (b * (coefficientRingMap f) a) (ringMap f i p) := by
  letI := cotangentAlgebra.{w, 0} k A (presentation k A i)
  letI := cotangentAlgebra.{w, 0} K B (presentation K B i)
  let σ := coefficientRingMap f
  let M := (canonicalSimplicial k A).obj i
  let N := (canonicalSimplicial K B).obj i
  let u : M ⟶ (ModuleCat.restrictScalars σ).obj N := (restrictSimplicialMap f).app i
  let c : (ModuleCat.extendScalars σ).obj ((ModuleCat.restrictScalars σ).obj N) ⟶ N :=
    (ModuleCat.extendRestrictScalarsAdj σ).counit.app N
  let x : M := cotangentTensor.{w, 0} k A (presentation k A i) a p
  have hMap : ((ModuleCat.extendScalars σ).map u).hom (b ⊗ₜ[A, σ] x) =
      b ⊗ₜ[A, σ] u.hom x := ModuleCat.ExtendScalars.map_tmul σ u b x
  have hCounit : c.hom (b ⊗ₜ[A, σ] u.hom x) =
      N.isModule.smul b (coefficientMap f i x) := by
    letI : Algebra A B := σ.toAlgebra
    change (ModuleCat.ExtendRestrictScalarsAdj.Counit.map σ :
        (ModuleCat.restrictScalars σ ⋙ ModuleCat.extendScalars σ).obj N ⟶ N)
      (b ⊗ₜ[A] u.hom x) = N.isModule.smul b (u.hom x)
    simp only [ModuleCat.ExtendRestrictScalarsAdj.Counit.map]
    letI : Module A N := ((ModuleCat.restrictScalars σ).obj N).isModule
    change (TensorProduct.lift _ (b ⊗ₜ[A] u.hom x) : N) = _
    exact TensorProduct.lift.tmul b (u.hom x)
  have hBaseChange :
      KaehlerDifferential.coefficientBaseChangeMapOfRingSquare (coefficientSquare f i)
        (b ⊗ₜ[A, σ] x) = N.isModule.smul b (coefficientMap f i x) := by
    let P := (presentation k A i).left
    let Q := (presentation K B i).left
    let s := coefficientSquare f i
    letI : Algebra A B := s.coefficient.toAlgebra
    letI : Module A (KaehlerDifferential.Coefficient K Q B) :=
      Module.compHom (KaehlerDifferential.Coefficient K Q B) s.coefficient
    letI : IsScalarTower A B (KaehlerDifferential.Coefficient K Q B) :=
      IsScalarTower.of_compHom A B (KaehlerDifferential.Coefficient K Q B)
    change KaehlerDifferential.coefficientBaseChangeMapOfRingSquare s
        (b ⊗ₜ[A] (a ⊗ₜ[P] KaehlerDifferential.D k P p)) =
      b • KaehlerDifferential.coefficientMapOfRingSquare s
        (a ⊗ₜ[P] KaehlerDifferential.D k P p)
    dsimp only [KaehlerDifferential.coefficientBaseChangeMapOfRingSquare]
    simp only [LinearMap.liftBaseChange_tmul]
    rfl
  change c.hom (((ModuleCat.extendScalars σ).map u).hom (b ⊗ₜ[A, σ] x)) = _
  exact ((congrArg c.hom hMap).trans hCounit).trans
    (hBaseChange.symm.trans
      (KaehlerDifferential.coefficientBaseChangeMapOfRingSquare_tmul_D
        (coefficientSquare f i) b a p))

/-- Identity transport is the actual native scalar-extension unitor. -/
theorem simplicialMap_id :
    simplicialMap (k := k) (A := A) (K := k) (B := A) (𝟙 ((toArrow k).obj A)) =
      Functor.whiskerLeft (canonicalSimplicial k A) (ModuleCat.extendScalarsId.{w, w} A).hom ≫
        (Functor.rightUnitor (canonicalSimplicial k A)).hom := by
  apply NatTrans.ext
  funext i
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  change (simplicialMap (k := k) (A := A) (K := k) (B := A) (𝟙 ((toArrow k).obj A))).app i ((1 : A) ⊗ₜ[A] x) =
    (ModuleCat.extendScalarsId.{w, w} A).hom.app ((canonicalSimplicial k A).obj i)
      ((1 : A) ⊗ₜ[A] x)
  erw [simplicialMap_one_tmul, coefficientMap_id,
    ModuleCat.extendScalarsId_hom_app_one_tmul]
  rfl

/-- The native compositor, associator, and two actual transport maps, with their original endpoints. -/
def simplicialComposite {K' : Type w} [CommRing K'] {C : CommAlgCat.{w} K'}
    (f : (toArrow k).obj A ⟶ (toArrow K).obj B)
    (g : (toArrow K).obj B ⟶ (toArrow K').obj C) :
    canonicalSimplicial k A ⋙ ModuleCat.extendScalars (coefficientRingMap (f ≫ g)) ⟶
      canonicalSimplicial K' C := by
  let E₁₂ : ModuleCat.{w} A ⥤ ModuleCat.{w} B :=
    ModuleCat.extendScalars (coefficientRingMap f)
  let E₂₃ : ModuleCat.{w} B ⥤ ModuleCat.{w} C :=
    ModuleCat.extendScalars (coefficientRingMap g)
  let E₁₃ : ModuleCat.{w} A ⥤ ModuleCat.{w} C :=
    ModuleCat.extendScalars (coefficientRingMap (f ≫ g))
  let c : canonicalSimplicial k A ⋙ E₁₃ ⟶ canonicalSimplicial k A ⋙ (E₁₂ ⋙ E₂₃) :=
    Functor.whiskerLeft (canonicalSimplicial k A)
      (ModuleCat.extendScalarsComp.{w, w} (coefficientRingMap f) (coefficientRingMap g)).hom
  let a : canonicalSimplicial k A ⋙ (E₁₂ ⋙ E₂₃) ⟶ (canonicalSimplicial k A ⋙ E₁₂) ⋙ E₂₃ :=
    (Functor.associator (canonicalSimplicial k A) E₁₂ E₂₃).inv
  let m : (canonicalSimplicial k A ⋙ E₁₂) ⋙ E₂₃ ⟶ canonicalSimplicial K B ⋙ E₂₃ :=
    Functor.whiskerRight (simplicialMap (k := k) (A := A) (K := K) (B := B) f) E₂₃
  exact c ≫ a ≫ m ≫ simplicialMap (k := K) (A := B) (K := K') (B := C) g

/-- Evaluation exposes the native compositor and the same two actual coefficient maps. -/
theorem simplicialComposite_app {K' : Type w} [CommRing K'] {C : CommAlgCat.{w} K'}
    (f : (toArrow k).obj A ⟶ (toArrow K).obj B)
    (g : (toArrow K).obj B ⟶ (toArrow K').obj C) (i : SimplexCategoryᵒᵖ) :
    (simplicialComposite f g).app i =
      (ModuleCat.extendScalarsComp.{w, w} (coefficientRingMap f) (coefficientRingMap g)).hom.app
        ((canonicalSimplicial k A).obj i) ≫
      (ModuleCat.extendScalars (coefficientRingMap g)).map ((simplicialMap f).app i) ≫
      (simplicialMap g).app i := rfl

/-- The original composite has the native unit-tensor value of its two actual maps. -/
theorem simplicialComposite_one_tmul {K' : Type w} [CommRing K'] {C : CommAlgCat.{w} K'}
    (f : (toArrow k).obj A ⟶ (toArrow K).obj B)
    (g : (toArrow K).obj B ⟶ (toArrow K').obj C)
    (i : SimplexCategoryᵒᵖ) (x : (canonicalSimplicial k A).obj i) :
    (simplicialComposite f g).app i
        ((1 : C) ⊗ₜ[A, coefficientRingMap (f ≫ g)] x) =
      coefficientMap g i (coefficientMap f i x) := by
  let M : ModuleCat.{w} A := (canonicalSimplicial k A).obj i
  let N : ModuleCat.{w} B := (canonicalSimplicial K B).obj i
  let T : ModuleCat.{w} C := (canonicalSimplicial K' C).obj i
  let σ₁₂ := coefficientRingMap f
  let σ₂₃ := coefficientRingMap g
  let σ₁₃ := coefficientRingMap (f ≫ g)
  let u : (ModuleCat.extendScalars σ₁₂).obj M ⟶ N := (simplicialMap f).app i
  let v : (ModuleCat.extendScalars σ₂₃).obj N ⟶ T := (simplicialMap g).app i
  let c := (ModuleCat.extendScalarsComp.{w, w} σ₁₂ σ₂₃).hom.app M
  have hc := ModuleCat.extendScalarsComp_hom_app_one_tmul σ₁₂ σ₂₃ M x
  have hm := ModuleCat.ExtendScalars.map_tmul σ₂₃ u (1 : C) ((1 : B) ⊗ₜ[A, σ₁₂] x)
  have h₁ := simplicialMap_one_tmul f i x
  have h₂ := simplicialMap_one_tmul g i (u.hom ((1 : B) ⊗ₜ[A, σ₁₂] x))
  have hmap := congrArg
    (fun z : (ModuleCat.extendScalars σ₁₃).obj M ⟶ T =>
      z.hom ((1 : C) ⊗ₜ[A, σ₁₃] x)) (simplicialComposite_app f g i)
  have h₃ := congrArg ((ModuleCat.extendScalars σ₂₃).map u).hom hc
  have h₄ := congrArg v.hom h₃
  have h₅ := congrArg v.hom hm
  exact hmap.trans (h₄.trans (h₅.trans (h₂.trans (congrArg (coefficientMap g i) h₁))))

/-- Composite transport is the actual native scalar-extension compositor and original maps. -/
theorem simplicialMap_comp {K' : Type w} [CommRing K'] {C : CommAlgCat.{w} K'}
    (f : (toArrow k).obj A ⟶ (toArrow K).obj B)
    (g : (toArrow K).obj B ⟶ (toArrow K').obj C) :
    @Eq (canonicalSimplicial k A ⋙ ModuleCat.extendScalars (coefficientRingMap (f ≫ g)) ⟶
      canonicalSimplicial K' C)
      (simplicialMap (k := k) (A := A) (K := K') (B := C) (f ≫ g))
      (simplicialComposite (k := k) (A := A) (K := K) (B := B) (K' := K') (C := C) f g) := by
  apply NatTrans.ext
  funext i
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  have h₁ := simplicialMap_one_tmul (k := k) (A := A) (K := K') (B := C) (f ≫ g) i x
  have h₂ := LinearMap.congr_fun (coefficientMap_comp f g i) x
  have h₃ := simplicialComposite_one_tmul f g i x
  exact h₁.trans (h₂.trans h₃.symm)

/-- The actual ground-square map specializes to the existing canonical fixed-ground map. -/
theorem simplicialMap_fixed_ground {B : CommAlgCat.{w} k} (g : A ⟶ B) :
    (simplicialMap (k := k) (A := A) (K := k) (B := B) ((toArrow k).map g) :
      canonicalSimplicial k A ⋙ ModuleCat.extendScalars g.hom.toRingHom ⟶ canonicalSimplicial k B) =
        cotangentCanonicalSimplicialTargetMap.{w, 0} k g := by
  apply NatTrans.ext
  funext i
  apply ((ModuleCat.extendRestrictScalarsAdj g.hom.toRingHom).homEquiv _ _).injective
  apply ModuleCat.hom_ext
  letI := cotangentAlgebra.{w, 0} k A (presentation k A i)
  let a : (presentation k A i).left →ₐ[k] A := (presentation k A i).hom.hom
  letI : IsScalarTower k (presentation k A i).left A := IsScalarTower.of_algHom a
  apply KaehlerDifferential.coefficient_hom_ext k (presentation k A i).left A
  intro p
  let P := (polynomialResolutionOverFunctor.{w, 0} k A).obj (Over.mk (𝟙 A))
  let PB := cotangentAugmentedTarget.{w, 0} k g P
  have ht : (cotangentSimplicialTargetIso.{w, 0} k g P).hom.app i
      ((1 : B) ⊗ₜ[A, g.hom.toRingHom]
        cotangentTensor.{w, 0} k A (presentation k A i) 1 p) =
      cotangentTensor.{w, 0} k B ((Over.lift PB.left PB.hom).obj i) 1 p := by
    let q : Over A := (Over.lift P.left P.hom).obj i
    let v := ((cotangentFunctor.{w, 0} k B).map
      ((cotangentOverLiftTargetIso.{w, 0} k g P).hom.app i)).hom
    have hu :
        ((cotangentTargetBaseChangeIso.{w, 0} k g).hom.app q).hom
          ((1 : B) ⊗ₜ[A, g.hom.toRingHom] cotangentTensor.{w, 0} k A q 1 p) =
        cotangentTensor.{w, 0} k B ((Over.map g).obj q) 1 p := by
      letI : Algebra q.left A := cotangentAlgebra.{w, 0} k A q
      letI : SMulCommClass q.left A A := ⟨by
        intro r a b
        simp only [Algebra.smul_def, smul_eq_mul, RingHom.algebraMap_toAlgebra]
        exact mul_left_comm _ _ _⟩
      let Ωq := ModuleCat.of q.left (KaehlerDifferential k q.left)
      let e := (ModuleCat.extendScalarsComp q.hom.hom.toRingHom g.hom.toRingHom).app Ωq
      let Dp := KaehlerDifferential.D k q.left p
      let N : ModuleCat.{w} A := (ModuleCat.extendScalars q.hom.hom.toRingHom).obj Ωq
      let z : N := (1 : A) ⊗ₜ[q.left, q.hom.hom.toRingHom] Dp
      let x : (ModuleCat.extendScalars
          (g.hom.toRingHom.comp q.hom.hom.toRingHom)).obj Ωq :=
        (1 : B) ⊗ₜ[q.left, g.hom.toRingHom.comp q.hom.hom.toRingHom] Dp
      have h : e.hom.hom x = (1 : B) ⊗ₜ[A, g.hom.toRingHom] z :=
        ModuleCat.extendScalarsComp_hom_app_one_tmul q.hom.hom.toRingHom
          g.hom.toRingHom Ωq Dp
      unfold cotangentTargetBaseChangeIso
      change e.inv.hom ((1 : B) ⊗ₜ[A, g.hom.toRingHom] z) = x
      exact (congrArg e.inv.hom h.symm).trans (congrArg (fun f => f.hom x) e.hom_inv_id)
    have hv := cotangentMap_tensor.{w, 0} k B
      ((cotangentOverLiftTargetIso.{w, 0} k g P).hom.app i) 1 p
    exact (congrArg v hu).trans hv
  have hlegacy : (cotangentCanonicalSimplicialTargetMap.{w, 0} k g).app i
      ((1 : B) ⊗ₜ[A, g.hom.toRingHom]
        cotangentTensor.{w, 0} k A (presentation k A i) 1 p) =
      cotangentTensor.{w, 0} k B (presentation k B i) 1
        (((polynomialResolutionMap k g).left.app i).hom p) := by
    let v := ((cotangentSimplicialMap.{w, 0} k B
      (polynomialResolutionTargetMap.{w, 0} k g)).app i).hom
    let qf : ((Over.lift PB.left PB.hom).obj i) ⟶ presentation k B i :=
      (Over.liftDiagramMap B (polynomialResolutionTargetMap.{w, 0} k g)).app i
    have hv := cotangentMap_tensor.{w, 0} k B qf 1 p
    exact (congrArg v ht).trans hv
  have hmap : ringMap ((toArrow k).map g) i p =
      ((polynomialResolutionMap k g).left.app i).hom p := by
    have h := congrArg (fun q => q.left.app i |>.right.hom p) (resolutionMap_fixed_ground g)
    exact h
  change (simplicialMap (k := k) (A := A) (K := k) (B := B) ((toArrow k).map g)).app i
    ((1 : B) ⊗ₜ[A, g.hom.toRingHom]
      cotangentTensor.{w, 0} k A (presentation k A i) 1 p) = _
  let x : (canonicalSimplicial k A).obj i := cotangentTensor.{w, 0} k A (presentation k A i) 1 p
  have hnew := (simplicialMap_one_tmul ((toArrow k).map g) i x).trans
    (coefficientMap_tensor ((toArrow k).map g) i 1 p)
  have hvalue := hnew.trans
    ((congrArg (fun b : B => cotangentTensor.{w, 0} k B (presentation k B i) b
      (ringMap ((toArrow k).map g) i p)) (map_one (coefficientRingMap ((toArrow k).map g)))).trans
      (congrArg (cotangentTensor.{w, 0} k B (presentation k B i) 1) hmap))
  have hadj := ModuleCat.extendRestrictScalarsAdj_homEquiv_apply (f := g.hom.toRingHom)
    ((cotangentCanonicalSimplicialTargetMap.{w, 0} k g).app i) x
  exact hvalue.trans (hadj.trans hlegacy).symm

/-- Native normalization comparison constructs the actual ground-changing cotangent chain map. -/
def chainMap (f : (toArrow k).obj A ⟶ (toArrow K).obj B) :
    ((ModuleCat.extendScalars (coefficientRingMap f)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (cotangentComplex k A) ⟶ cotangentComplex K B :=
  ((ModuleCat.extendScalars (coefficientRingMap f)).mapHomologicalComplex (ComplexShape.down ℕ)).map
      (inclusionOfMooreComplexMap (canonicalSimplicial k A)) ≫
    (alternatingFaceMapComplexCompMapHomologicalComplexIso
      (ModuleCat.extendScalars (coefficientRingMap f))).hom.app (canonicalSimplicial k A) ≫
    (alternatingFaceMapComplex (ModuleCat.{w} B)).map (simplicialMap f) ≫
    DoldKan.PInftyToNormalizedMooreComplex (canonicalSimplicial K B)

/-- Fixed-ground chain transport is the existing original inclusion/alternating/projection map. -/
theorem chainMap_fixed_ground {B : CommAlgCat.{w} k} (g : A ⟶ B) :
    chainMap ((toArrow k).map g) = cotangentCanonicalChainTargetMap.{w, 0} k g := by
  unfold chainMap
  rw [simplicialMap_fixed_ground]
  rfl

variable [HasDerivedCategory.{d} (ModuleCat.{w} B)]

/-- The actual derived-category image uses the original negative-degree embedding. -/
def derivedMap (f : (toArrow k).obj A ⟶ (toArrow K).obj B) :
    DerivedCategory.Q.obj
      ((((ModuleCat.extendScalars (coefficientRingMap f)).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj (cotangentComplex k A)).extend
          ComplexShape.embeddingDownNat) ⟶ cotangentDerived K B :=
  DerivedCategory.Q.map (HomologicalComplex.extendMap (chainMap f) ComplexShape.embeddingDownNat)

/-- The actual derived images also agree for every original fixed-ground algebra map. -/
theorem derivedMap_fixed_ground {B : CommAlgCat.{w} k}
    [HasDerivedCategory.{d} (ModuleCat.{w} B)] (g : A ⟶ B) :
    derivedMap ((toArrow k).map g) = cotangentDerivedTargetMap k g := by
  unfold derivedMap cotangentDerivedTargetMap
  rw [chainMap_fixed_ground]
  rfl

end CommAlgCat.CotangentGroundTransport

end
