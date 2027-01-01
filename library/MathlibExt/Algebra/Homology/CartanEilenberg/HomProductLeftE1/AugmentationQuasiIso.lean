/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CartanEilenberg.HomProductLeftE1.CoefficientAugmentation
public import MathlibExt.Algebra.Homology.CartanEilenberg.HomProductLeftE1.SignedRowMaps

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex HomologicalComplex₂

universe v u

namespace CategoryTheory.ProjectiveResolution

local notation "cN" => ComplexShape.down ℕ
local notation "cZ" => ComplexShape.down ℤ

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The actual v-first finite total sends the fixed-row augmentation to a
quasi-isomorphism. The flip is used to apply the projective Hom criterion. -/
theorem groupedFixedRowAugmentation_quasiIso (K : ChainComplex C ℕ)
    (hK : ∀ u, Projective (K.X u)) {Y : Cᵒᵖ} {J : ChainComplex Cᵒᵖ ℕ}
    (b : J ⟶ (ChainComplex.single₀ Cᵒᵖ).obj Y) [QuasiIso b] :
    QuasiIso (groupedFixedRowAugmentation K b) := by
  let B := groupedHomBicomplex K
  let f := B.map b
  let φ : (B.obj J).flip ⟶ (B.obj ((ChainComplex.single₀ Cᵒᵖ).obj Y)).flip :=
    (HomologicalComplex₂.flipFunctor (AddCommGrpCat.{v}ᵒᵖ) cN cN).map f
  have hrow (u : ℕ) : QuasiIso (φ.f u) := by
    let F := (preadditiveCoyoneda.obj (op (K.X u))).op
    letI : F.PreservesHomology := oppositeCoyoneda_preservesHomology (K.X u) (hK u)
    change QuasiIso ((F.mapHomologicalComplex cN).map b)
    exact HomologicalComplex.quasiIso_map_of_preservesHomology (c := cN) b F
  have hφ : QuasiIso (total.map φ cN) :=
    quasiIso_totalMap_of_objwise_firstQuadrant φ hrow
  let e := (B.obj J).totalFlipIso cN
  let eTarget := (B.obj ((ChainComplex.single₀ Cᵒᵖ).obj Y)).totalFlipIso cN
  letI : IsIso e.hom := e.isIso_hom
  letI : IsIso eTarget.hom := eTarget.isIso_hom
  have hFlip : total.map φ cN ≫ eTarget.hom = e.hom ≫ (groupedHomTotal K).map b :=
    totalFlipDownNat_naturality f
  have hcomp : QuasiIso (total.map φ cN ≫ eTarget.hom) :=
    (quasiIso_iff_comp_right (total.map φ cN) eTarget.hom).2 hφ
  letI : QuasiIso (e.hom ≫ (groupedHomTotal K).map b) :=
    Eq.mp (congrArg (fun g : (B.obj J).flip.total cN ⟶
      (B.obj ((ChainComplex.single₀ Cᵒᵖ).obj Y)).total cN => QuasiIso g) hFlip) hcomp
  have hb : QuasiIso ((groupedHomTotal K).map b) :=
    quasiIso_of_comp_left e.hom ((groupedHomTotal K).map b)
  let chart := (groupedHomTotalSingleIso K).app Y
  letI : IsIso chart.hom := chart.isIso_hom
  change QuasiIso ((groupedHomTotal K).map b ≫ chart.hom)
  exact (quasiIso_iff_comp_right ((groupedHomTotal K).map b) chart.hom).2 hb

/-- Apply the independent first-quadrant comparison to the actual product E1 map. -/
theorem groupedCoefficientAugmentation_E1_quasiIso
    (K : ChainComplex C ℕ) (hK : ∀ u, Projective (K.X u))
    (I : HomologicalComplex₂ Cᵒᵖ cZ cN) {A : ChainComplex Cᵒᵖ ℤ}
    (a : I.flip.X 0 ⟶ A) (ha : ∀ q : ℤ, (I.X q).d 1 0 ≫ a.f q = 0) (q : ℤ)
    [QuasiIso (coefficientHomologyResolutionAugmentation I a ha q)] :
    QuasiIso (productCoefficientE1Map (groupedCoefficientAugmentation K I a ha) q) := by
  let f := homologyMap (groupedCoefficientAugmentation K I a ha) q
  let e := originalCoefficientHomologyIso K hK A q
  letI : QuasiIso (groupedFixedRowAugmentation K
      (coefficientHomologyResolutionAugmentation I a ha q)) :=
    groupedFixedRowAugmentation_quasiIso K hK (coefficientHomologyResolutionAugmentation I a ha q)
  letI : QuasiIso (f ≫ e.hom) := by
    change QuasiIso (homologyMap (groupedCoefficientAugmentation K I a ha) q ≫
      (originalCoefficientHomologyIso K hK A q).hom)
    rw [groupedCoefficientAugmentation_homologyMap K hK I a ha q]
    infer_instance
  letI : QuasiIso f := quasiIso_of_comp_right f e.hom
  exact productCoefficientE1Map_quasiIso (groupedCoefficientAugmentation K I a ha) q

end CategoryTheory.ProjectiveResolution
