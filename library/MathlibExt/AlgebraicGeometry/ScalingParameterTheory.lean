/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.HodgeModuliSchemes
import MathlibExt.AlgebraicGeometry.GenericSectionMaps
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mon

/-!
# Scaling the affine parameter by a rank-one frame

A frame in rank one acts on the structure sheaf by a unit, which is read off by applying
its automorphism to the section `1`. Multiplying this unit by the parameter on every test
scheme represents the action on the affine line. This is the parameter part of the scaling
in Simpson, *The Hodge filtration on nonabelian cohomology*, §4.
-/

public noncomputable section

namespace WantedExt.AlgebraicGeometry.AdmissibleRelativeLambdaFamiliesWanted

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open MathlibExt.AlgebraicGeometry PerverseSheaves GeneralLinearFrameSchemes HodgeModuliSchemes
open CoherentCurveLinearSeries CurveVectorBundles GenericSectionMaps

-- An endomorphism of the structure sheaf is multiplication by its value at one.
private def endScalar (S : ComplexScheme) : End (structureModule S.left) ≃* Γ(S.left, ⊤) where
  toFun f := homSection S f.asHom
  invFun a := .of (sectionHom S (structureModule S.left) a)
  left_inv f := End.ext (sectionHom_homSection S (structureModule S.left) f.asHom)
  right_inv a := homSection_sectionHom S (structureModule S.left) a
  map_mul' f g := by
    let F : Γ(S.left, ⊤) →ₗ[Γ(S.left, ⊤)] Γ(S.left, ⊤) := (f.asHom.val.app (op ⊤)).hom
    let a : Γ(S.left, ⊤) := homSection S g.asHom
    change F a = F 1 * a
    calc
      F a = F (a • (1 : Γ(S.left, ⊤))) := by rw [smul_eq_mul, mul_one]
      _ = F 1 * a := by rw [F.map_smul, smul_eq_mul, mul_comm]

private def frameUnits (S : ComplexScheme) : Aut (trivialBundle S.left 1) ≃* Γ(S.left, ⊤)ˣ :=
  (Aut.autMulEquivOfIso (trivialBundleOneIso S.left)).trans
    ((Aut.unitsEndEquivAut _).symm.trans (Units.mapEquiv (endScalar S)))

private theorem frameUnits_val (S : ComplexScheme) (g : Aut (trivialBundle S.left 1)) :
    frameCoordinate S 1 g 0 0 = (frameUnits S g : Γ(S.left, ⊤)) := by
  have hp : coordinateProjection S 1 0 = (trivialBundleOneIso S.left).hom := by
    apply Sigma.hom_ext
    intro i
    obtain rfl := Subsingleton.elim i (0 : Fin 1)
    simp [coordinateProjection, trivialBundleOneIso]
  unfold frameCoordinate
  rw [hp]
  rfl

private def pointUnits (F : FrameTheory 1) (S : ComplexScheme) :
    (S ⟶ frameScheme 1) ≃* Γ(S.left, ⊤)ˣ :=
  ({ toEquiv := F.points S
     map_mul' := F.multiply S } : (S ⟶ frameScheme 1) ≃* _).trans (frameUnits S)

private theorem pointUnits_coordinate (F : FrameTheory 1) (S : ComplexScheme)
    (g : S ⟶ frameScheme 1) :
    g.left.appTop.hom (coordinate 1 0 0) = (pointUnits F S g : Γ(S.left, ⊤)) :=
  (F.coordinates S g 0 0).trans (frameUnits_val S _)

-- Reading a map to Spec on its coordinate ring also records its action on constants.
private def onRing {S : Scheme} {B : CommRingCat} (f : S ⟶ Spec B) : B ⟶ Γ(S, ⊤) :=
  (Scheme.ΓSpecIso B).inv ≫ f.appTop

private theorem onRing_comp {S : Scheme} {A B : CommRingCat} (f : S ⟶ Spec B) (i : A ⟶ B) :
    onRing (f ≫ Spec.map i) = i ≫ onRing f := by
  simp only [onRing, Scheme.Hom.comp_appTop, Scheme.ΓSpecIso_inv_naturality_assoc]

private abbrev polyC : CommRingCat.of ℂ ⟶ CommRingCat.of (Polynomial ℂ) :=
  CommRingCat.ofHom Polynomial.C

private theorem onRing_constants {S : ComplexScheme} (t : S ⟶ parameterLine) :
    polyC ≫ onRing t.left = onRing S.hom :=
  (onRing_comp t.left polyC).symm.trans (congrArg onRing (Over.w t))

private def parameterValue {S : ComplexScheme} (t : S ⟶ parameterLine) : Γ(S.left, ⊤) :=
  t.left.appTop.hom parameterCoordinate

private theorem parameter_ext {S : ComplexScheme} {t u : S ⟶ parameterLine}
    (h : parameterValue t = parameterValue u) : t = u := by
  ext1
  apply ext_to_Spec
  change onRing t.left = onRing u.left
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext _ h
  intro c
  exact congrArg (fun f : CommRingCat.of ℂ ⟶ Γ(S.left, ⊤) ↦ f.hom c)
    ((onRing_constants t).trans (onRing_constants u).symm)

private def parameterPoint (S : ComplexScheme) (a : Γ(S.left, ⊤)) : S ⟶ parameterLine := by
  let φ := CommRingCat.ofHom (Polynomial.eval₂RingHom (onRing S.hom).hom a)
  let f := (ΓSpec.adjunction.homEquiv S.left (op (CommRingCat.of (Polynomial ℂ)))) φ.op
  refine Over.homMk f ?_
  apply ext_to_Spec
  change onRing (f ≫ Spec.map polyC) = onRing S.hom
  rw [onRing_comp, show onRing f = φ from ΓSpecIso_inv_ΓSpec_adjunction_homEquiv φ]
  ext c
  change Polynomial.eval₂ _ a (Polynomial.C c) = _
  simp

private theorem parameterValue_point (S : ComplexScheme) (a : Γ(S.left, ⊤)) :
    parameterValue (parameterPoint S a) = a := by
  let φ := CommRingCat.ofHom (Polynomial.eval₂RingHom (onRing S.hom).hom a)
  change (onRing ((ΓSpec.adjunction.homEquiv S.left (op (CommRingCat.of (Polynomial ℂ))))
    φ.op)).hom Polynomial.X = a
  rw [show onRing _ = φ from ΓSpecIso_inv_ΓSpec_adjunction_homEquiv φ]
  simp [φ]

private def scaleParameter : frameScheme 1 ⊗ parameterLine ⟶ parameterLine :=
  parameterPoint _ ((fst (frameScheme 1) parameterLine).left.appTop.hom (coordinate 1 0 0) *
    parameterValue (snd (frameScheme 1) parameterLine))

private theorem parameterValue_scale (F : FrameTheory 1) {S : ComplexScheme} (g : S ⟶ frameScheme 1)
    (t : S ⟶ parameterLine) : parameterValue (lift g t ≫ scaleParameter) =
      (pointUnits F S g : Γ(S.left, ⊤)) * parameterValue t := by
  let p := lift g t
  change p.left.appTop.hom (parameterValue (parameterPoint _ _)) = _
  rw [parameterValue_point, map_mul, ← pointUnits_coordinate]
  change (p ≫ fst _ _).left.appTop.hom _ * parameterValue (p ≫ snd _ _) = _
  simp [p, parameterValue]

private theorem pair_ext {X Y Z : ComplexScheme} {f g : X ⊗ Y ⟶ Z}
    (h : ∀ (S : ComplexScheme) (x : S ⟶ X) (y : S ⟶ Y), lift x y ≫ f = lift x y ≫ g) :
    f = g := by simpa using h _ (fst X Y) (snd X Y)

@[instance_reducible] private def parameterAction (F : FrameTheory 1) :
    ModObj (frameScheme 1) parameterLine where
  smul := scaleParameter
  one_smul := by
    change η[frameScheme 1] ▷ parameterLine ≫ scaleParameter = (λ_ parameterLine).hom
    apply pair_ext
    intro S e t
    rw [← Category.assoc, lift_whiskerRight, lift_leftUnitor_hom]
    apply parameter_ext
    rw [parameterValue_scale F, Subsingleton.elim e (toUnit S)]
    change (↑(pointUnits F S 1) : Γ(S.left, ⊤)) * parameterValue t = _
    simp
  mul_smul := by
    change μ[frameScheme 1] ▷ parameterLine ≫ scaleParameter =
      (α_ _ _ _).hom ≫ (frameScheme 1 ◁ scaleParameter) ≫ scaleParameter
    apply pair_ext
    intro S gh t
    obtain ⟨⟨g, h⟩, rfl⟩ := liftEquiv.surjective gh
    simp only [liftEquiv_apply, ← Category.assoc, lift_whiskerRight, lift_lift_associator_hom,
      lift_whiskerLeft]
    apply parameter_ext
    simp only [parameterValue_scale F, ← Hom.mul_def, map_mul, Units.val_mul, _root_.mul_assoc]

/-- Native GL1 units and scalar action, fixed by actual matrix coordinates. -/
@[instance_reducible] def scalingParameterTheory [FrameTheory 1] : ScalingParameterTheory where
  units S := (pointUnits inferInstance S).toEquiv
  coordinate := pointUnits_coordinate inferInstance
  naturality {S T} f g := by
    apply Units.ext
    change (pointUnits _ S (f ≫ g) : Γ(S.left, ⊤)) = f.left.appTop.hom (pointUnits _ T g).val
    exact (pointUnits_coordinate _ S (f ≫ g)).symm.trans
      (congrArg f.left.appTop.hom (pointUnits_coordinate _ T g))
  action := parameterAction inferInstance
  multiply _ := parameterValue_scale inferInstance

end WantedExt.AlgebraicGeometry.AdmissibleRelativeLambdaFamiliesWanted
