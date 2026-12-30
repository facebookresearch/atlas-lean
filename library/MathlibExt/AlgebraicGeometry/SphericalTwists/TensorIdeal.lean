/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SphericalTwists.TensorSheaf
public import MathlibExt.AlgebraicGeometry.SphericalTwists.SectionMap
public import MathlibExt.AlgebraicGeometry.SphericalTwists.UnitComparison
public import MathlibExt.Algebra.Homology.DerivedCategory.KernelFunctor

/-!
# Tensoring with an ideal sheaf

The multiplication map from the sheafified tensor product of a module sheaf with an ideal sheaf to
the module sheaf (`μ`), its values on sections (`exists_μ`) and its injectivity for flat module
sheaves (`μ_mono`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
  TopologicalSpace AlgebraicGeometry TensorProduct

universe u

namespace MathlibExt.AlgebraicGeometry.TensorIdeal

open TensorSheaf UnitComparison SectionMap PullbackSections KernelFunctor PullbackStalk

noncomputable section

variable {Y : Scheme.{u}}

-- The sheafification adjunction.
abbrev sadj (Y : Scheme.{u}) :=
  PresheafOfModules.sheafificationAdjunction.{u} (𝟙 Y.ringCatSheaf.obj)

-- Morphisms out of a sheafification.
def sE (P : PM Y) (F : Y.Modules) : ((A Y).obj P ⟶ F) ≃ (P ⟶ (U Y).obj F) :=
  (sadj Y).homEquiv P F

lemma sE_left {P P' : PM Y} {F : Y.Modules} (g : P ⟶ P') (f : P' ⟶ (U Y).obj F) :
    (sE P F).symm (g ≫ f) = (A Y).map g ≫ (sE P' F).symm f :=
  (sadj Y).homEquiv_naturality_left_symm g f

lemma sE_right {P : PM Y} {F F' : Y.Modules} (f : P ⟶ (U Y).obj F) (g : F ⟶ F') :
    (sE P F').symm (f ≫ (U Y).map g) = (sE P F).symm f ≫ g :=
  (sadj Y).homEquiv_naturality_right_symm f g

variable {I : Y.Modules} (ι : I ⟶ OO Y)

-- The ideal in the unit presheaf.
def ιP : (U Y).obj I ⟶ 𝟙_ (PM Y) := (U Y).map ι

-- Multiplication on presheaves.
def mP (N : Y.Modules) : (U Y).obj N ⊗ (U Y).obj I ⟶ (U Y).obj N :=
  (U Y).obj N ◁ ιP ι ≫ (ρ_ ((U Y).obj N)).hom

/-- **Multiplication of a module sheaf by an ideal.** For a morphism `ι : I ⟶ 𝒪_Y` of module sheaves
on a scheme `Y` and a module sheaf `N`, the morphism `N ⊗ I ⟶ N` from the sheafified tensor product
that sends `n ⊗ i` to `ι i • n`. -/
def μ (N : Y.Modules) : ((tB Y).obj N).obj I ⟶ N := (sE _ N).symm (mP ι N)

lemma μ_naturality {N N' : Y.Modules} (f : N ⟶ N') :
    ((tB Y).map f).app I ≫ μ ι N' = μ ι N ≫ f := by
  refine (sE_left ((U Y).map f ▷ (U Y).obj I) (mP ι N')).symm.trans
    (Eq.trans ?_ (sE_right (mP ι N) f))
  congr 1
  rw [mP, mP, Category.assoc, ← rightUnitor_naturality, whisker_exchange_assoc]

lemma mP_tmul (N : Y.Modules) (W : Y.Opens) (n : Γ(N, W)) (i : Γ(I, W)) :
    (mP ι N).app (op W) (n ⊗ₜ[Γ(Y, W)] i) = (show Γ(Y, W) from ι.app W i) • n := rfl

lemma exists_μ (N : Y.Modules) (W : Y.Opens) (n : Γ(N, W)) (i : Γ(I, W)) :
    ∃ t : Γ(((tB Y).obj N).obj I, W), (μ ι N).app W t = (show Γ(Y, W) from ι.app W i) • n := by
  have h1 : sE _ N (μ ι N) = mP ι N := Equiv.apply_symm_apply _ _
  refine ⟨((sadj Y).unit.app ((U Y).obj N ⊗ (U Y).obj I)).app (op W) (n ⊗ₜ[Γ(Y, W)] i), ?_⟩
  rw [← mP_tmul, ← h1]
  rfl

lemma μ_comp_zero {N F : Y.Modules} (r : N ⟶ F)
    (h : ∀ (W : Y.Opens) (n : Γ(N, W)) (i : Γ(I, W)),
      (show Γ(Y, W) from ι.app W i) • r.app W n = 0) : μ ι N ≫ r = 0 := by
  have h1 : mP ι N ≫ (U Y).map r = 0 := by
    apply PresheafOfModules.hom_ext
    intro W
    refine ModuleCat.MonoidalCategory.tensor_ext (R := Y.sheaf.obj.obj W) fun n i => ?_
    refine (congrArg (r.app W.unop) (mP_tmul ι N W.unop n i)).trans ?_
    refine (Scheme.Modules.Hom.app_smul r _ _).trans ?_
    exact h W.unop n i
  have h2 := sE_right (mP ι N) r
  rw [h1] at h2
  refine h2.symm.trans ?_
  refine ((sadj Y).homEquiv_counit _ _ _).trans ?_
  have h3 : (A Y).map (0 : (U Y).obj N ⊗ (U Y).obj I ⟶ (U Y).obj F) = 0 := (A Y).map_zero _ _
  exact (congrArg (· ≫ (sadj Y).counit.app F) h3).trans zero_comp

lemma μ_mono [Mono ι] (N : Y.Modules) [PreservesFiniteLimits ((tB Y).obj N)] :
    Mono (μ ι N) := by
  have h1 : μ ι N = ((tB Y).obj N).map ι ≫ (sE _ N).symm (ρ_ ((U Y).obj N)).hom :=
    sE_left ((U Y).obj N ◁ ιP ι) (ρ_ ((U Y).obj N)).hom
  have h2 : (sE _ N).symm (ρ_ ((U Y).obj N)).hom =
      (A Y).map (ρ_ ((U Y).obj N)).hom ≫ (cu Y).hom.app N := (sadj Y).homEquiv_counit _ _ _
  have h3 : Mono (((tB Y).obj N).map ι) := inferInstance
  have h4 : Mono ((sE _ N).symm (ρ_ ((U Y).obj N)).hom) := by
    rw [h2]
    infer_instance
  rw [h1]
  exact @mono_comp _ _ _ _ _ _ h3 _ h4

end

end MathlibExt.AlgebraicGeometry.TensorIdeal
