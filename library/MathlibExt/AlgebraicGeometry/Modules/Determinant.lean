/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CurveVectorBundles
public import MathlibExt.AlgebraicGeometry.Modules.ExteriorPower
public import MathlibExt.AlgebraicGeometry.Modules.KaehlerDifferential
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import MathlibExt.AlgebraicGeometry.LineBundleTensor
import MathlibExt.AlgebraicGeometry.Modules.KaehlerDifferentialLocallyFree

/-!
# The top exterior power of a vector bundle is a line bundle

On a scheme, the `n`-th exterior power of a sheaf of modules that is locally free of rank `n` is a
line bundle. In particular, for a morphism to an affine scheme that is smooth of relative dimension
`n`, the `n`-th exterior power of the sheaf of relative differentials is a line bundle.

## Main results

* `MathlibExt.AlgebraicGeometry.CurveVectorBundles.IsVectorBundle.isLineBundle_det`: the top
  exterior power of a vector bundle is a line bundle.
* `AlgebraicGeometry.Scheme.Hom.isLineBundle_topDifferentials`: the top relative differentials of a
  smooth morphism to an affine scheme form a line bundle.
-/

public noncomputable section

universe u

namespace Module.Basis

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}

private theorem ιMulti_eq_det_smul (b : Basis (Fin n) R M) (v : Fin n → M) :
    exteriorPower.ιMulti R n v = b.det v • exteriorPower.ιMulti R n b := by
  have h : exteriorPower.ιMulti R n = b.det.smulRight (exteriorPower.ιMulti R n b) := by
    refine b.ext_alternating fun i hi ↦ ?_
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective i (Finite.injective_iff_bijective.1 hi)
    change exteriorPower.ιMulti R n (b ∘ σ) = b.det (b ∘ σ) • exteriorPower.ιMulti R n b
    simp [AlternatingMap.map_perm, Basis.det_self]
  exact congr($h v)

-- The wedge of a basis indexed by `Fin n` generates the `n`-th exterior power freely.
private def wedgeEquiv (b : Basis (Fin n) R M) : R ≃ₗ[R] ⋀[R]^n M :=
  have h : (LinearMap.toSpanSingleton R _ (exteriorPower.ιMulti R n b)).comp
      (exteriorPower.alternatingMapLinearEquiv b.det) = LinearMap.id :=
    exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ by
      simp [b.ιMulti_eq_det_smul v, Basis.det_self])
  { toFun r := r • exteriorPower.ιMulti R n b
    invFun := exteriorPower.alternatingMapLinearEquiv b.det
    map_add' r s := add_smul r s _
    map_smul' r s := mul_smul r s _
    left_inv r := by simp [Basis.det_self]
    right_inv x := congr($h x) }

end Module.Basis

namespace PresheafOfModules

open CategoryTheory

private local instance instCommRingObj {D : Type*} [Category* D] (O : Dᵒᵖ ⥤ CommRingCat.{u})
    (X : Dᵒᵖ) : CommRing ((O ⋙ forget₂ CommRingCat RingCat).obj X) :=
  inferInstanceAs (CommRing (O.obj X))

-- If the sections of `N` over the objects `F.obj X` have bases of `n` elements that are compatible
-- with restriction, their wedges identify the pushforward of the `n`-th exterior power of `N` with
-- the unit presheaf, in the form in which it appears in the counit of sheafification.
private def unitIsoPushforwardExtPow {C D : Type*} [Category* C] [Category* D]
    {J : GrothendieckTopology C} (S : Sheaf J RingCat.{u}) {O : Dᵒᵖ ⥤ CommRingCat.{u}} {F : C ⥤ D}
    (φ : S.obj ⟶ F.op ⋙ O ⋙ forget₂ CommRingCat RingCat) [IsIso φ] {n : ℕ}
    (N : PresheafOfModules.{u} (O ⋙ forget₂ CommRingCat RingCat))
    (b : ∀ X : Cᵒᵖ, Module.Basis (Fin n) ((O ⋙ forget₂ CommRingCat RingCat).obj (F.op.obj X))
      (N.obj (F.op.obj X)))
    (hb : ∀ ⦃X X' : Cᵒᵖ⦄ (f : X ⟶ X') (i : Fin n), N.map (F.op.map f) (b X i) = b X' i) :
    (SheafOfModules.forget S ⋙ restrictScalars (𝟙 S.obj)).obj (SheafOfModules.unit S) ≅
      (pushforward φ).obj (extPow n N) :=
  let P := (pushforward φ).obj (extPow n N)
  let w (X : Cᵒᵖ) : P.obj X := exteriorPower.ιMulti _ n (b X)
  have hw {X X' : Cᵒᵖ} (f : X ⟶ X') : P.map f (w X) = w X' :=
    (extPow_map_ιMulti n N (F.op.map f) (b X)).trans (congrArg _ (funext (hb f)))
  have hbij (X : Cᵒᵖ) :
      Function.Bijective (LinearMap.toSpanSingleton (S.obj.obj X) (P.obj X) (w X)) :=
    (b X).wedgeEquiv.bijective.comp (ConcreteCategory.bijective_of_isIso (φ.app X))
  isoMk (fun X ↦ (LinearEquiv.ofBijective _ (hbij X)).toModuleIso) fun X X' f ↦
    ModuleCat.hom_ext (LinearMap.ext fun r ↦ by
      change S.obj.map f (show S.obj.obj X from r) • w X' =
        P.map f ((show S.obj.obj X from r) • w X)
      rw [map_smul, hw f]
      rfl)

end PresheafOfModules

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles

open CategoryTheory Opposite _root_.AlgebraicGeometry
open CoherentCurveLinearSeries LineBundleTensor

/-- **The determinant of a vector bundle is a line bundle.** The `n`-th exterior power of a sheaf of
modules on a scheme that is locally free of rank `n` is a line bundle. -/
theorem IsVectorBundle.isLineBundle_det {Y : Scheme.{u}} {M : Y.Modules} {n : ℕ}
    (hM : IsVectorBundle M n) : IsLineBundle (Scheme.Modules.det n M) := by
  rw [isLineBundle_iff_restrict]
  intro y
  obtain ⟨V, hyV, e, hb⟩ := hM.exists_basis y
  choose b hbe using hb
  have hres {W W' : (V : Scheme.{u}).Opensᵒᵖ} (f : W ⟶ W') (i : Fin n) :
      M.presheaf.map (V.ι.opensFunctor.op.map f) (b _ (V.ι_image_le W.unop) i) =
        b _ (V.ι_image_le W'.unop) i := by
    rw [hbe, hbe, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  exact ⟨V, hyV, ⟨(sheafificationRestrictIso V.ι).app _ ≪≫
    (PresheafOfModules.sheafification (𝟙 _)).mapIso
      (PresheafOfModules.unitIsoPushforwardExtPow (V : Scheme.{u}).ringCatSheaf
        (restrictRingMap V.ι) M.val (fun W ↦ b _ (V.ι_image_le W.unop)) fun _ _ f ↦ hres f).symm ≪≫
    (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 _)).counit).app
      (SheafOfModules.unit _)⟩⟩

end MathlibExt.AlgebraicGeometry.CurveVectorBundles

namespace AlgebraicGeometry

open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

/-- **The top differentials of a smooth morphism form a line bundle.** For a morphism
`f : Y ⟶ Spec R` that is smooth of relative dimension `n`, the `n`-th exterior power of the sheaf
of relative Kähler differentials of `f` is a line bundle. -/
theorem Scheme.Hom.isLineBundle_topDifferentials {R : Type u} [CommRing R] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of R)) (n : ℕ) [SmoothOfRelativeDimension n f] :
    IsLineBundle (f.topDifferentials n) :=
  (f.isVectorBundle_kaehler n).isLineBundle_det

end AlgebraicGeometry
