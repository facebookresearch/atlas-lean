/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.HitchinFamilyMap.CurveCover

/-!
# Affine base change of sections of a line bundle

For a proper flat complex scheme and a quasi-compact quasi-separated parameter open,
extension of scalars on global sections gives the sections of the pullback line bundle. The
comparison is normalized on pure tensors by the native pullback of sections.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections (localPullbackOn)
open MathlibExt.AlgebraicGeometry.IntegrableHiggsBundles
open scoped TensorProduct

@[expose] public noncomputable section
namespace AlgebraicGeometry.LineSectionBaseChange

variable {C T : ComplexScheme}

/-- Sections on the preimage of a parameter open, with its ring of functions acting by pullback. -/
abbrev target (M : C.left.Modules) (U : T.left.Opens) :=
  (((Scheme.Modules.pushforward (snd C T)).obj
    ((Scheme.Modules.pullback (fst C T)).obj M)).val.obj (op U))

private theorem constants_eq (U : T.left.Opens) (c : ℂ) :
    (fst C T).appLE ⊤ ((snd C T) ⁻¹ᵁ U) (by simp) (globalScalarMap C.hom c) =
      (snd C T).app U ((constants T U) c) := by
  have w : fst C T ≫ C.hom = snd C T ≫ T.hom := (Over.w prod.fst).trans (Over.w prod.snd).symm
  let W := (snd C T) ⁻¹ᵁ U
  have ec : C.hom.appTop = C.hom.appLE ⊤ ⊤ (by simp) := C.hom.appLE_eq_app.symm
  have et : (snd C T).app U = (snd C T).appLE U W le_rfl := (snd C T).appLE_eq_app.symm
  have eqn : C.hom.appTop ≫ (fst C T).appLE ⊤ W (by simp) =
      T.hom.appLE ⊤ U (by simp) ≫ (snd C T).app U := by
    rw [ec, et]
    exact ((fst C T).appLE_comp_appLE C.hom ⊤ ⊤ W _ _).trans
      ((congrArg (fun k : (prod C T).left ⟶ Spec (.of ℂ) ↦ k.appLE ⊤ W (by simp)) w).trans
        ((snd C T).appLE_comp_appLE T.hom ⊤ U W _ _).symm)
  exact ConcreteCategory.congr_hom eqn ((Scheme.ΓSpecIso (.of ℂ)).inv c)

private theorem full_weights {J : Type} [IsProper C.hom] [Flat C.hom] (M : C.left.Modules)
    (hm : IsLineBundle M) (U : T.left.Opens) (hc : IsCompact (X := T.left) U)
    (hs : IsQuasiSeparated (α := T.left) U) :
    let _sc := (constants T U).hom.toAlgebra
    ∀ b : Module.Basis J ℂ Γ(T.left, U), Function.Bijective (Finsupp.liftAddHom
      (fun j ↦ (snd C T).app U (b j) • pullAddHom (fst C T) M ⊤ ((snd C T) ⁻¹ᵁ U) (by simp))) := by
  intro _sc b
  let W := snd C T ⁻¹ᵁ U
  have transfer (W' : (prod C T).left.Opens) (h : W' = rect (⊤ : C.left.Opens) U) :
      Function.Bijective (Finsupp.liftAddHom (fun j ↦
        (snd C T).appLE U W' (h ▸ inf_le_right) (b j) •
          pullAddHom (fst C T) M ⊤ W' (by simp))) := by
    subst W'
    exact bijective_assemble M hm U hc hs b
  have e : W = rect (⊤ : C.left.Opens) U := by simp [W, rect]
  have eqn : (snd C T).app U = (snd C T).appLE U W le_rfl := (snd C T).appLE_eq_app.symm
  rw [eqn]
  exact transfer W e

private theorem lift_bijective {k A M N J : Type} [Field k] [CommRing A] [Algebra k A]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
    (f : M →ₗ[k] N) (b : Module.Basis J k A)
    (h : Function.Bijective (Finsupp.liftAddHom (fun j ↦ b j • f.toAddMonoidHom))) :
    Function.Bijective (f.liftBaseChange A) := by
  classical
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := M) b
  have eqn : (f.liftBaseChange A).toAddMonoidHom.comp e.symm.toAddMonoidHom =
      Finsupp.liftAddHom (fun j ↦ b j • f.toAddMonoidHom) := by
    apply Finsupp.addHom_ext
    intro j s
    change f.liftBaseChange A (e.symm (Finsupp.single j s)) = _
    have hw : e.symm (Finsupp.single j s) = b j ⊗ₜ[k] s := by
      apply e.injective
      simp [e]
    rw [hw, LinearMap.liftBaseChange_tmul, Finsupp.liftAddHom_apply_single]
    rfl
  apply (Function.Bijective.of_comp_iff _ e.symm.bijective).mp
  exact (congrArg (fun g : (J →₀ M) →+ N ↦ Function.Bijective g) eqn).mpr h

/-- Base change of sections of a line bundle on a proper flat complex scheme over a
quasi-compact quasi-separated parameter open.
The isomorphism sends scalar-one pure tensors to the actual pullback and restriction. -/
theorem affine_equiv [IsProper C.hom] [Flat C.hom] (M : C.left.Modules)
    (hm : IsLineBundle M) (U : T.left.Opens) (hc : IsCompact (X := T.left) U)
    (hs : IsQuasiSeparated (α := T.left) U) :
    let _sc := (constants T U).hom.toAlgebra
    ∃ e : Γ(T.left, U) ⊗[ℂ] ((sectionsFunctor C.hom).obj M) ≃ₗ[Γ(T.left, U)] target M U,
      ∀ s, e (1 ⊗ₜ[ℂ] s) = localPullbackOn (fst C T) M ⊤ (snd C T ⁻¹ᵁ U) (by simp) s := by
  intro _sc
  let A := Γ(T.left, U)
  let N := target M U
  let _km : Module ℂ N := Module.compHom N (algebraMap ℂ A)
  have _tower : IsScalarTower ℂ A N := IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)
  let t := pullAddHom (fst C T) M ⊤ (snd C T ⁻¹ᵁ U) (by simp)
  let l : (sectionsFunctor C.hom).obj M →ₗ[ℂ] N :=
    { toFun := t, map_add' := map_add t
      map_smul' := fun c s ↦ (pull_smul _ M _ (globalScalarMap C.hom c) s).trans
        (congrArg (· • t s) (constants_eq U c)) }
  let b := Module.Free.chooseBasis ℂ A
  have h := full_weights M hm U hc hs b
  have hb : Function.Bijective (Finsupp.liftAddHom (fun j ↦ b j • l.toAddMonoidHom)) := by
    have eqn : Finsupp.liftAddHom (fun j ↦ b j • l.toAddMonoidHom) =
        Finsupp.liftAddHom (fun j ↦ (snd C T).app U (b j) • t) := by
      apply Finsupp.addHom_ext
      intro j s
      simp only [Finsupp.liftAddHom_apply_single]
      exact (Finsupp.liftAddHom_apply_single (fun j ↦ (snd C T).app U (b j) • t)
        j (s : Γ(M, ⊤))).symm
    exact eqn ▸ h
  exact ⟨LinearEquiv.ofBijective _ (lift_bijective l b hb), l.liftBaseChange_one_tmul A⟩

end AlgebraicGeometry.LineSectionBaseChange
