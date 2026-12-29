/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AnalyticExtensionSections
public import Mathlib.CategoryTheory.Linear.Basic

/-!
# Complex constants acting on analytic modules

The modules over the holomorphic functions on the complex points of a scheme form a complex linear
category. The analytic pullback turns the endomorphisms of an algebraic module given by complex
constants into those of the analytic module.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.AnalyticLinearity

open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open MathlibExt.AlgebraicGeometry.AnalyticRealization
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open MathlibExt.AlgebraicGeometry.AffineModuleVanishing
open MathlibExt.AlgebraicGeometry.AnalyticExtension
open MathlibExt.AlgebraicGeometry.AnalyticFunctionSheaf
open MathlibExt.AlgebraicGeometry.AnalyticLocalParameters
open MathlibExt.AlgebraicGeometry.AnalyticPullbackSections
open MathlibExt.Algebra.Category.ModuleCat.SectionRestriction

variable (X : ComplexScheme) (d : ℕ) [AnalyticManifold X d] [RegularFunctions X d]

/-! ### Constants -/

/-- The constant holomorphic functions on an open set. -/
def constSec (U : Opens (space X)) : ℂ →+* (holomorphicRingSheaf X d).obj.obj (op U) :=
  (regularOn d (V := ⊤) (N := U) fun _ _ ↦ trivial).comp
    (ComplexPoints.constHom (y := X.hom) ⊤)

variable {X d}

theorem total_constSec {U : Opens (space X)} (r : ℂ) {q : space X} (hq : q ∈ U) :
    total (constSec X d U r) q = r := by
  have h₁ : ComplexPoints.Mem q (⊤ : X.left.Opens) := ComplexPoints.mem_top _
  have h₂ : total (constSec X d U r) q = ev (ComplexPoints.constHom (y := X.hom) ⊤ r) q :=
    total_regularOn _ _ hq
  rw [h₂, ev_of_mem _ h₁]
  exact ComplexPoints.eval_constHom r q h₁

theorem map_constSec {U V : Opens (space X)} (h : V ≤ U) (r : ℂ) :
    (holomorphicRingSheaf X d).obj.map (homOfLE h).op (constSec X d U r) = constSec X d V r :=
  eq_of_total_eq fun q hq ↦ by
    rw [total_map h _ hq, total_constSec r (h hq), total_constSec r hq]

theorem regular_constHom {V : X.left.Opens} (r : ℂ) :
    regular X d (ComplexPoints.constHom (y := X.hom) V r) = constSec X d (analyticOpen X V) r :=
  eq_of_total_eq fun q hq ↦ by
    rw [total_constSec r hq, ← ev_eq_total, ev_of_mem _ (mem_analyticOpen.1 hq)]
    exact ComplexPoints.eval_constHom r q _

private theorem constSec_mul_comm {U : Opens (space X)} (r : ℂ)
    (a : (holomorphicRingSheaf X d).obj.obj (op U)) :
    constSec X d U r * a = a * constSec X d U r :=
  eq_of_total_eq fun q _ ↦ by rw [total_mul, total_mul, mul_comm]

/-- The endomorphism of an analytic module given by a complex constant. -/
def scalM (M : AnalyticModules X d) (r : ℂ) : M ⟶ M where
  val := PresheafOfModules.homMk
    { app U := AddCommGrpCat.ofHom
        { toFun s := constSec X d U.unop r • (show M.val.obj (op U.unop) from s)
          map_zero' := smul_zero _
          map_add' s t := smul_add _ _ _ }
      naturality U V i := by
        ext s
        refine Eq.trans ?_ (res_smul' (M := M) i.unop.le (constSec X d U.unop r) s).symm
        rw [map_constSec]
        rfl }
    fun U a s ↦ by
      change constSec X d U.unop r • (a • s) = a • (constSec X d U.unop r • s)
      rw [smul_smul, smul_smul, constSec_mul_comm]

theorem scalM_app (M : AnalyticModules X d) (r : ℂ) {U : Opens (space X)}
    (s : M.val.obj (op U)) : (scalM M r).val.app (op U) s = constSec X d U r • s := by
  exact rfl

theorem scalM_comp {M N : AnalyticModules X d} (φ : M ⟶ N) (r : ℂ) :
    scalM M r ≫ φ = φ ≫ scalM N r := by
  ext U s
  exact (φ.val.app U).hom.map_smul (constSec X d U.unop r) s

variable (X d) in
/-- The complex linear structure of the category of analytic modules. -/
@[reducible]
def linear : Linear ℂ (AnalyticModules X d) where
  homModule M N :=
    { smul r φ := φ ≫ scalM N r
      one_smul φ := by
        ext U s
        change constSec X d U.unop 1 • φ.val.app (op U.unop) s = _
        rw [map_one, one_smul]
      mul_smul r r' φ := by
        ext U s
        change constSec X d U.unop (r * r') • φ.val.app (op U.unop) s =
          constSec X d U.unop r • (constSec X d U.unop r' • φ.val.app (op U.unop) s)
        rw [map_mul, mul_smul]
      smul_zero r := Limits.zero_comp
      smul_add r φ ψ := Preadditive.add_comp _ _ _ _ _ _
      add_smul r r' φ := by
        ext U s
        change constSec X d U.unop (r + r') • φ.val.app (op U.unop) s =
          constSec X d U.unop r • φ.val.app (op U.unop) s +
            constSec X d U.unop r' • φ.val.app (op U.unop) s
        rw [map_add, add_smul]
      zero_smul φ := by
        ext U s
        change constSec X d U.unop 0 • φ.val.app (op U.unop) s = 0
        rw [map_zero, zero_smul] }
  smul_comp M N P r φ ψ := by
    change (φ ≫ scalM N r) ≫ ψ = (φ ≫ ψ) ≫ scalM P r
    rw [Category.assoc, scalM_comp, Category.assoc]
  comp_smul M N P φ r ψ := (Category.assoc _ _ _).symm

theorem smul_id_eq (M : AnalyticModules X d) (r : ℂ) :
    letI := linear X d
    r • 𝟙 M = scalM M r :=
  Category.id_comp _

/-! ### Constants on algebraic modules -/

/-- An endomorphism of an algebraic module that acts as a complex constant acts as this constant on
the analytic pullback. -/
theorem pullback_map_eq_scalM {F : X.left.Modules} (φ : F ⟶ F) (r : ℂ)
    (h : ∀ (V : X.left.Opens) (a : F.val.obj (op V)), φ.val.app (op V) a =
      (show X.left.ringCatSheaf.obj.obj (op V) from
        ComplexPoints.constHom (y := X.hom) V r) • a) :
    (pullback X d).map φ = scalM ((pullback X d).obj F) r := by
  refine hom_ext_can fun V a ↦ ?_
  rw [← can_map, h, can_smul, regular_constHom]
  exact (scalM_app _ r (can a)).symm

omit [AnalyticManifold X d] [RegularFunctions X d] in
theorem mulExt_constHom_app {Z : Scheme.{0}} (f : Z ⟶ X.left) [IsOpenImmersion f] (r : ℂ)
    (V : X.left.Opens) (a : (extFun f).val.obj (op V)) :
    (mulExt f (ComplexPoints.constHom (y := X.hom) f.opensRange r)).val.app (op V) a =
      (show X.left.ringCatSheaf.obj.obj (op V) from
        ComplexPoints.constHom (y := X.hom) V r) • a := by
  refine fn_injective ?_
  rw [fn_mulExt, fn_smul, ComplexPoints.map_constHom, ComplexPoints.map_constHom]

/-- An element of a ring acts on the module associated with a module over the ring as on the
sections. -/
theorem tilde_map_smul_app {R : CommRingCat.{0}} (M : ModuleCat.{0} R) (a : R)
    (U : (Spec R).Opens) (s : Γ(tilde M, U)) : (tilde.map (a • 𝟙 M)).app U s = a • s := by
  refine Subtype.ext (funext fun y ↦ ?_)
  have h₁ : IsLocalizedModule.map y.1.asIdeal.primeCompl
      (LocalizedModule.mkLinearMap y.1.asIdeal.primeCompl M)
      (LocalizedModule.mkLinearMap y.1.asIdeal.primeCompl M) (a • LinearMap.id) =
        a • LinearMap.id := by
    rw [map_smul, IsLocalizedModule.map_id]
  refine (congr($h₁ (s.1 y)) : _ = a • s.1 y).trans ?_
  exact (algebraMap_smul (Localization.AtPrime y.1.asIdeal) a (s.1 y)).symm

omit [AnalyticManifold X d] [RegularFunctions X d] in
/-- The pullback of a constant along the inclusion of an affine open subset, as a morphism from a
spectrum. -/
private theorem app_constHom {W : X.left.Opens} (hW : IsAffineOpen W) (V : X.left.Opens) (r : ℂ) :
    hW.fromSpec.app V (ComplexPoints.constHom (y := X.hom) V r) =
      (Spec Γ(X.left, W)).presheaf.map (hW.fromSpec ⁻¹ᵁ V).leTop.op
        ((Scheme.ΓSpecIso Γ(X.left, W)).inv (ComplexPoints.constHom (y := X.hom) W r)) := by
  have h₁ (V : X.left.Opens) : hW.fromSpec.app V (ComplexPoints.constHom (y := X.hom) V r) =
      (Spec Γ(X.left, W)).presheaf.map
        (homOfLE (hW.fromSpec.preimage_mono (le_top : V ≤ ⊤))).op
          (hW.fromSpec.app ⊤ (ComplexPoints.constHom (y := X.hom) ⊤ r)) := by
    rw [← ComplexPoints.map_constHom (y := X.hom) (le_top : V ≤ ⊤) r]
    exact congr($(hW.fromSpec.naturality (homOfLE (le_top : V ≤ ⊤)).op)
      (ComplexPoints.constHom (y := X.hom) ⊤ r))
  have h₂ : hW.fromSpec ⁻¹ᵁ V ≤ hW.fromSpec ⁻¹ᵁ W := by
    rw [hW.fromSpec_preimage_self]
    exact le_top
  have h₃ := congrArg ((Spec Γ(X.left, W)).presheaf.map (homOfLE h₂).op) (h₁ W)
  rw [hW.fromSpec_app_self, map_map] at h₃
  rw [h₁ V]
  refine h₃.symm.trans ?_
  rw [CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

/-- Extension from an affine open subset turns the scalar endomorphisms given by complex constants
into the endomorphisms given by the constants. -/
theorem tilde_pushforward_map_app {W : X.left.Opens} (hW : IsAffineOpen W)
    (M : ModuleCat.{0} Γ(X.left, W)) (r : ℂ) (V : X.left.Opens)
    (s : ((tilde.functor _ ⋙ Scheme.Modules.pushforward hW.fromSpec).obj M).val.obj (op V)) :
    ((tilde.functor _ ⋙ Scheme.Modules.pushforward hW.fromSpec).map
      ((ComplexPoints.constHom (y := X.hom) W r) • 𝟙 M)).val.app (op V) s =
        (show X.left.ringCatSheaf.obj.obj (op V) from
          ComplexPoints.constHom (y := X.hom) V r) • s := by
  have h₁ := tilde_map_smul_app M (ComplexPoints.constHom (y := X.hom) W r)
    (hW.fromSpec ⁻¹ᵁ V) s
  refine h₁.trans ((Scheme.Modules.smul_Spec_def (M := tilde M) (U := hW.fromSpec ⁻¹ᵁ V) _ s).trans
    ?_)
  exact congrArg (fun c : Γ(Spec Γ(X.left, W), hW.fromSpec ⁻¹ᵁ V) ↦
    c • (show Γ(tilde M, hW.fromSpec ⁻¹ᵁ V) from s)) (app_constHom hW V r).symm

/-- The ring of functions on an affine open subset, as a module over itself, extends to the module
of functions on the open subset. -/
def extFunIso {W : X.left.Opens} (hW : IsAffineOpen W) :
    (tilde.functor _ ⋙ Scheme.Modules.pushforward hW.fromSpec).obj
      (ModuleCat.of Γ(X.left, W) Γ(X.left, W)) ≅ extFun hW.fromSpec :=
  (Scheme.Modules.pushforward hW.fromSpec).mapIso
    (tildeSelf ≪≫ (Scheme.Modules.restrictUnitIso hW.fromSpec).symm)

end MathlibExt.AlgebraicGeometry.AnalyticLinearity
