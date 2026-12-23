/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.Bifunctor
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import MathlibExt.Algebra.Homology.FirstQuadrantTotalQuasiIso
public import MathlibExt.Algebra.Homology.FirstColumnTotalIso
public import MathlibExt.Algebra.Homology.TotalFlipNaturality
public import MathlibExt.Algebra.Homology.TotalComplexDownNat
public import MathlibExt.Algebra.Homology.TotalComplexSymmetryDownNat

/-!
# Common projective totals for a biadditive functor

Let F : C₁ ⥤ C₂ ⥤ E be biadditive between independent abelian categories.
The bicomplex F(P,Q) of two supplied projective resolutions has its two
original augmentation maps. Assume each partial functor at a projective
input preserves homology. Native preservation of the resolution
quasi-isomorphisms makes every augmented row or column a quasi-isomorphism,
including degree zero. Finite first-quadrant comparisons then give the two
total quasi-isomorphisms.

The single-factor totals are identified with the ordinary mapped resolution
complexes through the actual first-column coprojections and native signed
total flip. No balance isomorphism or exactness at the resolved objects is
an input.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u₁ v₁ u₂ v₂ uE vE

namespace CategoryTheory.Functor

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (F : C₁ ⥤ C₂ ⥤ E) [F.Additive] [∀ X : C₁, (F.obj X).Additive]

local notation "c" => ComplexShape.down ℕ

/-- Evaluation of a biadditive functor is additive in the first variable. -/
instance flipObj_additive (Y : C₂) : (F.flip.obj Y).Additive where
  map_add {X X' f g} := by
    change (F.map (f + g)).app Y = (F.map f).app Y + (F.map g).app Y
    exact congrArg (fun α => α.app Y) (F.map_add (f := f) (g := g))

/-- Standard balance hypotheses: each partial functor at a projective input
preserves homology in the other variable. These are input exactness laws. -/
class ProjectivePartialExact : Prop where
  second (P : C₁) [Projective P] : (F.obj P).PreservesHomology
  first (Q : C₂) [Projective Q] : (F.flip.obj Q).PreservesHomology

private instance projectiveBifunctor_hasTotal (B : HomologicalComplex₂ E c c) :
    B.HasTotal c := HomologicalComplex₂.hasTotalDownNat B

variable {X : C₁} {Y : C₂}

/-- The native bicomplex of the two original projective resolutions. -/
def projectiveResolutionBifunctorBicomplex
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) : HomologicalComplex₂ E c c :=
  ((F.mapBifunctorHomologicalComplex c c).obj P.complex).obj Q.complex

@[simp]
theorem projectiveResolutionBifunctorBicomplex_X_X
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) (p q : ℕ) :
    ((projectiveResolutionBifunctorBicomplex F P Q).X p).X q =
      (F.obj (P.complex.X p)).obj (Q.complex.X q) := rfl

/-- The original first-resolution augmentation as a bicomplex map. -/
def projectiveResolutionBifunctorLeftAugmentation
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) :
    projectiveResolutionBifunctorBicomplex F P Q ⟶
      ((F.mapBifunctorHomologicalComplex c c).obj ((ChainComplex.single₀ C₁).obj X)).obj
        Q.complex :=
  ((F.mapBifunctorHomologicalComplex c c).map P.π).app Q.complex

/-- The original second-resolution augmentation as a bicomplex map. -/
def projectiveResolutionBifunctorRightAugmentation
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) :
    projectiveResolutionBifunctorBicomplex F P Q ⟶
      ((F.mapBifunctorHomologicalComplex c c).obj P.complex).obj
        ((ChainComplex.single₀ C₂).obj Y) :=
  ((F.mapBifunctorHomologicalComplex c c).obj P.complex).map Q.π

@[simp]
theorem projectiveResolutionBifunctorLeftAugmentation_f_f
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) (p q : ℕ) :
    ((projectiveResolutionBifunctorLeftAugmentation F P Q).f p).f q =
      (F.map (P.π.f p)).app (Q.complex.X q) := rfl

@[simp]
theorem projectiveResolutionBifunctorRightAugmentation_f_f
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) (p q : ℕ) :
    ((projectiveResolutionBifunctorRightAugmentation F P Q).f p).f q =
      (F.obj (P.complex.X p)).map (Q.π.f q) := rfl

/-- The finite-antidiagonal total of the original double resolution. -/
def projectiveResolutionBifunctorTotal
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) : ChainComplex E ℕ :=
  (projectiveResolutionBifunctorBicomplex F P Q).total c

/-- The total obtained by augmenting the first resolution. -/
def projectiveResolutionBifunctorLeftTotal
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) : ChainComplex E ℕ :=
  (((F.mapBifunctorHomologicalComplex c c).obj ((ChainComplex.single₀ C₁).obj X)).obj
    Q.complex).total c

/-- The total obtained by augmenting the second resolution. -/
def projectiveResolutionBifunctorRightTotal
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) : ChainComplex E ℕ :=
  (((F.mapBifunctorHomologicalComplex c c).obj P.complex).obj
    ((ChainComplex.single₀ C₂).obj Y)).total c

/-- The native total map of the second-resolution augmentation. -/
def projectiveResolutionBifunctorRightTotalAugmentation
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) :
    projectiveResolutionBifunctorTotal F P Q ⟶ projectiveResolutionBifunctorRightTotal F P Q :=
  HomologicalComplex₂.total.map (projectiveResolutionBifunctorRightAugmentation F P Q) c

/-- The first-resolution total augmentation through native signed total flips. -/
def projectiveResolutionBifunctorLeftTotalAugmentation
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) :
    projectiveResolutionBifunctorTotal F P Q ⟶ projectiveResolutionBifunctorLeftTotal F P Q := by
  let B := projectiveResolutionBifunctorBicomplex F P Q
  let B' := ((F.mapBifunctorHomologicalComplex c c).obj
    ((ChainComplex.single₀ C₁).obj X)).obj Q.complex
  exact (B.totalFlipIso c).inv ≫ HomologicalComplex₂.total.map
    ((HomologicalComplex₂.flipFunctor E c c).map
      (projectiveResolutionBifunctorLeftAugmentation F P Q)) c ≫ (B'.totalFlipIso c).hom

/-- The flip-transported first augmentation is the original native total map. -/
theorem projectiveResolutionBifunctorLeftTotalAugmentation_eq_native
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) :
    projectiveResolutionBifunctorLeftTotalAugmentation F P Q =
      HomologicalComplex₂.total.map (projectiveResolutionBifunctorLeftAugmentation F P Q) c := by
  let B := projectiveResolutionBifunctorBicomplex F P Q
  let B' := ((F.mapBifunctorHomologicalComplex c c).obj
    ((ChainComplex.single₀ C₁).obj X)).obj Q.complex
  let φ : B ⟶ B' := projectiveResolutionBifunctorLeftAugmentation F P Q
  let ψ : B.flip ⟶ B'.flip := (HomologicalComplex₂.flipFunctor E c c).map φ
  change (B.totalFlipIso c).inv ≫ HomologicalComplex₂.total.map ψ c ≫
    (B'.totalFlipIso c).hom = HomologicalComplex₂.total.map φ c
  have hNat : HomologicalComplex₂.total.map ψ c ≫ (B'.totalFlipIso c).hom =
      (B.totalFlipIso c).hom ≫ HomologicalComplex₂.total.map φ c :=
    HomologicalComplex₂.totalFlipIso_naturality c φ
  have hComp := congrArg (fun f : B.flip.total c ⟶ B'.total c =>
    (B.totalFlipIso c).inv ≫ f) hNat
  exact Eq.trans hComp ((B.totalFlipIso c).inv_hom_id_assoc _)

section ExactAtProjectives

variable [hF : ProjectivePartialExact F]

include hF in
/-- Native homology preservation at each projective first-resolution term
preserves the entire second augmentation, including degree zero. -/
theorem projectiveResolutionBifunctorRightAugmentation_row_quasiIso
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) (p : ℕ) :
    QuasiIso ((projectiveResolutionBifunctorRightAugmentation F P Q).f p) := by
  let _ : Projective (P.complex.X p) := P.projective p
  let _ : (F.obj (P.complex.X p)).PreservesHomology :=
    ProjectivePartialExact.second (F := F) (P.complex.X p)
  change QuasiIso (((F.obj (P.complex.X p)).mapHomologicalComplex c).map Q.π)
  infer_instance

include hF in
/-- Native homology preservation at each projective second-resolution term
preserves the entire first augmentation after flipping, including degree zero. -/
theorem projectiveResolutionBifunctorLeftAugmentation_column_quasiIso
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) (q : ℕ) :
    QuasiIso (((HomologicalComplex₂.flipFunctor E c c).map
      (projectiveResolutionBifunctorLeftAugmentation F P Q)).f q) := by
  let _ : Projective (Q.complex.X q) := Q.projective q
  let _ : (F.flip.obj (Q.complex.X q)).PreservesHomology :=
    ProjectivePartialExact.first (F := F) (Q.complex.X q)
  change QuasiIso (((F.flip.obj (Q.complex.X q)).mapHomologicalComplex c).map P.π)
  infer_instance

include hF in
/-- Each original row is exact in positive resolution degree because its
fixed first-resolution term is projective and its partial functor is exact. -/
theorem projectiveResolutionBifunctorBicomplex_row_exactAt
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) (p q : ℕ) :
    ((projectiveResolutionBifunctorBicomplex F P Q).X p).ExactAt (q + 1) := by
  let _ : Projective (P.complex.X p) := P.projective p
  let G := F.obj (P.complex.X p)
  let _ : G.PreservesHomology := ProjectivePartialExact.second (F := F) (P.complex.X p)
  let _ : PreservesFiniteLimits G := Functor.preservesFiniteLimits_of_preservesHomology G
  let _ : PreservesFiniteColimits G := Functor.preservesFiniteColimits_of_preservesHomology G
  change ((Q.complex.sc (q + 1)).map G).Exact
  exact (show (Q.complex.sc (q + 1)).Exact from Q.complex_exactAt_succ q).map G

include hF in
/-- Each original column is exact in positive resolution degree by the
projective second-resolution term and the corresponding exact partial functor. -/
theorem projectiveResolutionBifunctorBicomplex_column_exactAt
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) (p q : ℕ) :
    ((projectiveResolutionBifunctorBicomplex F P Q).flip.X q).ExactAt (p + 1) := by
  let _ : Projective (Q.complex.X q) := Q.projective q
  let G := F.flip.obj (Q.complex.X q)
  let _ : G.PreservesHomology := ProjectivePartialExact.first (F := F) (Q.complex.X q)
  let _ : PreservesFiniteLimits G := Functor.preservesFiniteLimits_of_preservesHomology G
  let _ : PreservesFiniteColimits G := Functor.preservesFiniteColimits_of_preservesHomology G
  change ((P.complex.sc (p + 1)).map G).Exact
  exact (show (P.complex.sc (p + 1)).Exact from P.complex_exactAt_succ p).map G

include hF in
/-- Finite first-quadrant comparisons make the second total augmentation a
quasi-isomorphism in every total degree. -/
theorem projectiveResolutionBifunctorRightTotalAugmentation_quasiIso
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) :
    QuasiIso (projectiveResolutionBifunctorRightTotalAugmentation F P Q) :=
  HomologicalComplex₂.quasiIso_totalMap_of_objwise_firstQuadrant
    (projectiveResolutionBifunctorRightAugmentation F P Q)
    (fun p => projectiveResolutionBifunctorRightAugmentation_row_quasiIso F P Q p)

include hF in
/-- The flipped finite first-quadrant comparison gives the first total
augmentation quasi-isomorphism with the native sign convention intact. -/
theorem projectiveResolutionBifunctorLeftTotalAugmentation_quasiIso
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) :
    QuasiIso (projectiveResolutionBifunctorLeftTotalAugmentation F P Q) := by
  let B := projectiveResolutionBifunctorBicomplex F P Q
  let B' := ((F.mapBifunctorHomologicalComplex c c).obj
    ((ChainComplex.single₀ C₁).obj X)).obj Q.complex
  let ψ : B.flip ⟶ B'.flip := (HomologicalComplex₂.flipFunctor E c c).map
    (projectiveResolutionBifunctorLeftAugmentation F P Q)
  let _ : QuasiIso (HomologicalComplex₂.total.map ψ c) :=
    HomologicalComplex₂.quasiIso_totalMap_of_objwise_firstQuadrant ψ
      (fun q => projectiveResolutionBifunctorLeftAugmentation_column_quasiIso F P Q q)
  let _ : QuasiIso (HomologicalComplex₂.total.map ψ c ≫ (B'.totalFlipIso c).hom) :=
    _root_.quasiIso_comp (HomologicalComplex₂.total.map ψ c) (B'.totalFlipIso c).hom
  change QuasiIso ((B.totalFlipIso c).inv ≫
    HomologicalComplex₂.total.map ψ c ≫ (B'.totalFlipIso c).hom)
  exact _root_.quasiIso_comp (B.totalFlipIso c).inv
    (HomologicalComplex₂.total.map ψ c ≫ (B'.totalFlipIso c).hom)

include hF in
/-- The two augmented total homologies are compared through the original
common double resolution and its proven total quasi-isomorphisms. -/
def projectiveResolutionBifunctorTotalHomologyIso
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) (n : ℕ) :
    (projectiveResolutionBifunctorRightTotal F P Q).homology n ≅
      (projectiveResolutionBifunctorLeftTotal F P Q).homology n := by
  letI := projectiveResolutionBifunctorRightTotalAugmentation_quasiIso F P Q
  letI := projectiveResolutionBifunctorLeftTotalAugmentation_quasiIso F P Q
  exact (asIso (HomologicalComplex.homologyMap
    (projectiveResolutionBifunctorRightTotalAugmentation F P Q) n)).symm ≪≫
      asIso (HomologicalComplex.homologyMap
        (projectiveResolutionBifunctorLeftTotalAugmentation F P Q) n)

/-- The intermediate total comparison retains its characteristic equation
on the common total, with the original augmentations on both sides. -/
@[reassoc]
theorem projectiveResolutionBifunctorTotalHomologyIso_hom
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) (n : ℕ) :
    HomologicalComplex.homologyMap (projectiveResolutionBifunctorRightTotalAugmentation F P Q) n ≫
      (projectiveResolutionBifunctorTotalHomologyIso F P Q n).hom =
        HomologicalComplex.homologyMap
          (projectiveResolutionBifunctorLeftTotalAugmentation F P Q) n := by
  let _ := projectiveResolutionBifunctorRightTotalAugmentation_quasiIso F P Q
  let _ := projectiveResolutionBifunctorLeftTotalAugmentation_quasiIso F P Q
  change (asIso (HomologicalComplex.homologyMap
    (projectiveResolutionBifunctorRightTotalAugmentation F P Q) n)).hom ≫
      (asIso (HomologicalComplex.homologyMap
        (projectiveResolutionBifunctorRightTotalAugmentation F P Q) n)).inv ≫
          HomologicalComplex.homologyMap
            (projectiveResolutionBifunctorLeftTotalAugmentation F P Q) n = _
  exact (asIso (HomologicalComplex.homologyMap
    (projectiveResolutionBifunctorRightTotalAugmentation F P Q) n)).hom_inv_id_assoc _

end ExactAtProjectives

/-- The first single-factor chart is the actual first-column inclusion. -/
def projectiveResolutionBifunctorLeftSingleTotalIso
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) :
    ((F.obj X).mapHomologicalComplex c).obj Q.complex ≅
      projectiveResolutionBifunctorLeftTotal F P Q := by
  let B := ((F.mapBifunctorHomologicalComplex c c).obj
    ((ChainComplex.single₀ C₁).obj X)).obj Q.complex
  have hz : ∀ p q : ℕ, p ≠ 0 → IsZero ((B.X p).X q) := by
    intro p q hp
    exact (F.flip.obj (Q.complex.X q)).map_isZero
      (HomologicalComplex.isZero_single_obj_X c 0 X p hp)
  change B.X 0 ≅ B.total c
  exact HomologicalComplex₂.firstColumnTotalIso B hz

/-- The second single-factor chart uses the first column after native total flip. -/
def projectiveResolutionBifunctorRightSingleTotalIso
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) :
    ((F.flip.obj Y).mapHomologicalComplex c).obj P.complex ≅
      projectiveResolutionBifunctorRightTotal F P Q := by
  let B := ((F.mapBifunctorHomologicalComplex c c).obj P.complex).obj
    ((ChainComplex.single₀ C₂).obj Y)
  have hz : ∀ p q : ℕ, p ≠ 0 → IsZero ((B.flip.X p).X q) := by
    intro p q hp
    exact (F.obj (P.complex.X q)).map_isZero
      (HomologicalComplex.isZero_single_obj_X c 0 Y p hp)
  change B.flip.X 0 ≅ B.total c
  exact HomologicalComplex₂.firstColumnTotalIso B.flip hz ≪≫ B.totalFlipIso c

@[simp]
theorem projectiveResolutionBifunctorLeftSingleTotalIso_hom_f
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) (n : ℕ) :
    (projectiveResolutionBifunctorLeftSingleTotalIso F P Q).hom.f n =
      (((F.mapBifunctorHomologicalComplex c c).obj ((ChainComplex.single₀ C₁).obj X)).obj
        Q.complex).ιTotal c 0 n n (Nat.zero_add n) := rfl

@[simp]
theorem projectiveResolutionBifunctorRightSingleTotalIso_hom_f
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) (n : ℕ) :
    (projectiveResolutionBifunctorRightSingleTotalIso F P Q).hom.f n =
      (((F.mapBifunctorHomologicalComplex c c).obj P.complex).obj
        ((ChainComplex.single₀ C₂).obj Y)).ιTotal c n 0 n (Nat.add_zero n) := by
  let B := ((F.mapBifunctorHomologicalComplex c c).obj P.complex).obj
    ((ChainComplex.single₀ C₂).obj Y)
  have hz : ∀ p q : ℕ, p ≠ 0 → IsZero ((B.flip.X p).X q) := by
    intro p q hp
    exact (F.obj (P.complex.X q)).map_isZero
      (HomologicalComplex.isZero_single_obj_X c 0 Y p hp)
  let i := HomologicalComplex₂.firstColumnTotalIso B.flip hz
  change i.hom.f n ≫ (B.totalFlipIso c).hom.f n = B.ιTotal c n 0 n (Nat.add_zero n)
  have hColMap : i.hom = HomologicalComplex₂.firstColumnTotalInclusion B.flip :=
    HomologicalComplex₂.firstColumnTotalIso_hom B.flip hz
  have hCol : i.hom.f n = B.flip.ιTotal c 0 n n (Nat.zero_add n) :=
    Eq.trans (congrArg (fun f : B.flip.X 0 ⟶ B.flip.total c => f.f n) hColMap)
      (HomologicalComplex₂.firstColumnTotalInclusion_f B.flip n)
  have hFlip :
      B.flip.ιTotal c 0 n n (Nat.zero_add n) ≫ (B.totalFlipIso c).hom.f n =
        ComplexShape.σ c c c n 0 • B.ιTotal c n 0 n (Nat.add_zero n) :=
    HomologicalComplex₂.ιTotal_totalFlipIso_f_hom B c n 0 n (Nat.zero_add n)
  have hSign : ComplexShape.σ c c c n 0 • B.ιTotal c n 0 n (Nat.add_zero n) =
      B.ιTotal c n 0 n (Nat.add_zero n) := by
    simp only [ComplexShape.σ_down_ℕ, Nat.mul_zero, pow_zero, one_smul]
  have hComp := congrArg (fun f : (B.flip.X 0).X n ⟶ (B.flip.total c).X n =>
    f ≫ (B.totalFlipIso c).hom.f n) hCol
  exact Eq.trans hComp (Eq.trans hFlip hSign)

end CategoryTheory.Functor
