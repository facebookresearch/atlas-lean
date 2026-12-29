/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DFTestCoherence

/-!
# Factoring a test through a pullback

The inverse comparison transports a section of a composite pullback to the iterated
pullback. These formulas track the unit, composition and naturality on sections.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry
open CoherentCurveLinearSeries AlgebraicLineBundleFamilies LineBundleTaskContracts
open GeometricHiggsFamilies NativeTensorComparisons ModuleTensorPullbackSections
open scoped TensorProduct

namespace AlgebraicGeometry.Scheme.Modules.TestSection

universe u

variable {X Y Z : Scheme.{u}} {L M N L' M' : X.Modules} {U : X.Opens}
  {p : Y ⟶ X} {q : Z ⟶ X}

variable {R : Scheme.{u}} {r : R ⟶ X} (a : Z ⟶ Y) (e : a ≫ p = q)

/-- An isomorphism acts injectively on test sections by
`ConcreteCategory.bijective_of_isIso` on the pullback. -/
theorem map_injective (p : Y ⟶ X) (φ : L ⟶ M) [IsIso φ] :
    Function.Injective (map p φ) :=
  (ConcreteCategory.bijective_of_isIso (((pullback p).map φ).app ⊤)).1

/-- An isomorphism of modules sends any test section framing the pullback of the source to a
frame of the pulled-back target. -/
theorem map_frame (p : Y ⟶ X) (φ : L ⟶ M) [IsIso φ] {s : TestSection L p}
    (h : IsFrameOn s ⊤) : IsFrameOn (map p φ s) ⊤ :=
  isFrameOn_iso_app ((pullback p).map φ) h

/-- For `a ≫ p = q`, factoring a frame on the test `q` through `p` gives a frame on the test
`a`. -/
theorem factor_frame {s : TestSection L q} (h : IsFrameOn s ⊤) :
    IsFrameOn (factor p a e s) ⊤ := isFrameOn_iso_app (compare L a e).inv h

/-- The inverse comparison on test sections respects scalars by `Hom.app_smul`. -/
theorem factor_smul (b : Γ(Z, ⊤)) (s : TestSection L q) :
    factor p a e (b • s) = b • factor p a e s :=
  Hom.app_smul (compare L a e).inv b s

/-- For `a ≫ p = q`, applying the pullback of a module map to a section factored through `p`
gives the factorization of its image on `q`. -/
theorem map_factor (φ : L ⟶ M) (s : TestSection L q) :
    map a ((pullback p).map φ) (factor p a e s) = factor p a e (map q φ s) := by
  subst q
  have h := (pullbackComp a p).inv.naturality φ
  change (((pullback a).map ((pullback p).map φ)).app ⊤
    (((pullbackComp a p).inv.app L).app ⊤ s)) =
    ((pullbackComp a p).inv.app M).app ⊤ (((pullback (a ≫ p)).map φ).app ⊤ s)
  exact congrArg (fun g => Hom.app g ⊤ s) h.symm

/-- For `a ≫ p = q` and `g ≫ q = r`, factoring a section on `r` first through `p` and then
through `a` agrees, via the pullback comparison, with factoring through `q`. -/
theorem map_compare (g : R ⟶ Z) (d : g ≫ q = r) (s : TestSection L r) :
    map g (compare L a e).hom
      (factor a g rfl (factor p (g ≫ a) (by rw [Category.assoc, e, d]) s)) =
        factor q g d s := by
  have he :
      (compare L (g ≫ a) (p := p) (q := r) (by rw [Category.assoc, e, d])).inv ≫
        (pullbackComp g a).inv.app ((pullback p).obj L) ≫ (pullback g).map (compare L a e).hom =
      (compare L g d).inv := by
    apply (cancel_mono (compare L g d).hom).mp
    rw [Category.assoc, Category.assoc ((pullbackComp g a).inv.app _), compare_assoc,
      Iso.inv_hom_id_app_assoc,
      Iso.inv_hom_id, Iso.inv_hom_id]
  exact congrArg (fun φ => Hom.app φ ⊤ s) he

/-- For `a ≫ p = q` and `g ≫ q = r`, restricting a section factored through `p` along `g` gives
the factorization through `p` of the restricted section, with test map `g ≫ a`. -/
theorem res_factor (g : R ⟶ Z) (d : g ≫ q = r) (s : TestSection L q) :
    res g rfl (factor p a e s) =
      factor p (g ≫ a) (by rw [Category.assoc, e, d]) (res g d s) := by
  apply factor_injective _ a g rfl
  apply map_injective g (compare L a e).hom
  rw [map_compare a e g d, factor_res, factor_res, map_eval, factor, ← ConcreteCategory.comp_apply,
    ← Hom.comp_app, Iso.inv_hom_id]
  rfl

/-- Factoring a test section through the identity of the base recovers the section under the
identity pullback isomorphism. -/
theorem factor_id (p : Y ⟶ X) (s : TestSection L p) :
    map p ((pullbackId X).hom.app L) (factor (𝟙 X) p (Category.comp_id p) s) = s := by
  have h := NatTrans.congr_app (pseudofunctor_left_unitality p) L
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
    eqToHom_app] at h
  erw [Category.comp_id ((pullback p).map _)] at h
  unfold map factor
  rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, compare, Iso.trans_inv, Iso.app_inv,
    Category.assoc]
  erw [h]
  simp
  rfl

end AlgebraicGeometry.Scheme.Modules.TestSection
