/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua (with Codex assistance)
module

public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Exact functorial injective cokernel steps

An exact natural short sequence `X → J(X) → Σ(X)` with injective `J(X)`
gives a functorial injective resolution. Its terms are `J(Σⁿ(X))` and its
differentials are the quotient map followed by the next augmentation.
The functors in each resolution degree preserve homology.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe v u

namespace CategoryTheory

variable (C : Type u) [Category.{v} C] [Abelian C]

/-- An exact natural injective presentation with an exact cokernel functor. -/
structure FunctorialInjectiveStep where
  cofree : C ⥤ C
  sigma : C ⥤ C
  [cofreeAdditive : cofree.Additive]
  [sigmaAdditive : sigma.Additive]
  [cofreePreservesHomology : cofree.PreservesHomology]
  [sigmaPreservesHomology : sigma.PreservesHomology]
  eta : 𝟭 C ⟶ cofree
  pi : cofree ⟶ sigma
  zero : ∀ X : C, eta.app X ≫ pi.app X = 0
  shortExact : ∀ X : C,
    (ShortComplex.mk (eta.app X) (pi.app X) (zero X)).ShortExact
  injective : ∀ X : C, Injective (cofree.obj X)

attribute [instance] FunctorialInjectiveStep.cofreeAdditive
  FunctorialInjectiveStep.sigmaAdditive
  FunctorialInjectiveStep.cofreePreservesHomology
  FunctorialInjectiveStep.sigmaPreservesHomology

namespace FunctorialInjectiveStep

variable {C} (M : FunctorialInjectiveStep C)

instance eta_mono (X : C) : Mono (M.eta.app X) := (M.shortExact X).mono_f
instance pi_epi (X : C) : Epi (M.pi.app X) := (M.shortExact X).epi_g

@[reassoc (attr := simp)]
theorem eta_pi (X : C) : M.eta.app X ≫ M.pi.app X = 0 := M.zero X

/-- The actual iterated cokernel functor. -/
def syzygyFunctor : ℕ → C ⥤ C
  | 0 => 𝟭 C
  | n + 1 => syzygyFunctor n ⋙ M.sigma

@[simp] theorem syzygyFunctor_zero : M.syzygyFunctor 0 = 𝟭 C := rfl
@[simp] theorem syzygyFunctor_succ (n : ℕ) :
    M.syzygyFunctor (n + 1) = M.syzygyFunctor n ⋙ M.sigma := rfl

instance syzygyFunctor_additive (n : ℕ) : (M.syzygyFunctor n).Additive := by
  induction n with
  | zero => change (𝟭 C).Additive; infer_instance
  | succ n ih =>
      letI := ih
      change (M.syzygyFunctor n ⋙ M.sigma).Additive
      infer_instance

instance cofree_preservesFiniteLimits : PreservesFiniteLimits M.cofree :=
  Functor.preservesFiniteLimits_of_preservesHomology M.cofree

instance cofree_preservesFiniteColimits : PreservesFiniteColimits M.cofree :=
  Functor.preservesFiniteColimits_of_preservesHomology M.cofree

instance sigma_preservesFiniteLimits : PreservesFiniteLimits M.sigma :=
  Functor.preservesFiniteLimits_of_preservesHomology M.sigma

instance sigma_preservesFiniteColimits : PreservesFiniteColimits M.sigma :=
  Functor.preservesFiniteColimits_of_preservesHomology M.sigma

instance syzygyFunctor_preservesFiniteLimits (n : ℕ) :
    PreservesFiniteLimits (M.syzygyFunctor n) := by
  induction n with
  | zero => change PreservesFiniteLimits (𝟭 C); infer_instance
  | succ n ih =>
      letI := ih
      change PreservesFiniteLimits (M.syzygyFunctor n ⋙ M.sigma)
      infer_instance

instance syzygyFunctor_preservesFiniteColimits (n : ℕ) :
    PreservesFiniteColimits (M.syzygyFunctor n) := by
  induction n with
  | zero => change PreservesFiniteColimits (𝟭 C); infer_instance
  | succ n ih =>
      letI := ih
      change PreservesFiniteColimits (M.syzygyFunctor n ⋙ M.sigma)
      infer_instance

/-- The functor in resolution degree `n`. -/
def termFunctor (n : ℕ) : C ⥤ C := M.syzygyFunctor n ⋙ M.cofree

instance termFunctor_additive (n : ℕ) : (M.termFunctor n).Additive := by
  dsimp only [termFunctor]
  infer_instance

instance termFunctor_preservesFiniteLimits (n : ℕ) :
    PreservesFiniteLimits (M.termFunctor n) := by
  dsimp only [termFunctor]
  infer_instance

instance termFunctor_preservesFiniteColimits (n : ℕ) :
    PreservesFiniteColimits (M.termFunctor n) := by
  dsimp only [termFunctor]
  infer_instance

instance termFunctor_preservesHomology (n : ℕ) :
    (M.termFunctor n).PreservesHomology := inferInstance

/-- The differential is the current quotient followed by the next augmentation. -/
def differential (X : C) (n : ℕ) :
    (M.termFunctor n).obj X ⟶ (M.termFunctor (n + 1)).obj X :=
  M.pi.app ((M.syzygyFunctor n).obj X) ≫
    M.eta.app ((M.syzygyFunctor (n + 1)).obj X)

theorem differential_comp_differential (X : C) (n : ℕ) :
    M.differential X n ≫ M.differential X (n + 1) = 0 := by
  let X₀ := (M.syzygyFunctor n).obj X
  let X₁ := M.sigma.obj X₀
  let X₂ := M.sigma.obj X₁
  let p : M.cofree.obj X₀ ⟶ X₁ := M.pi.app X₀
  let e : X₁ ⟶ M.cofree.obj X₁ := M.eta.app X₁
  let q : M.cofree.obj X₁ ⟶ X₂ := M.pi.app X₁
  let e' : X₂ ⟶ M.cofree.obj X₂ := M.eta.app X₂
  have hz : e ≫ q = 0 := M.zero X₁
  change (p ≫ e) ≫ (q ≫ e') = 0
  rw [Category.assoc p e (q ≫ e'), ← Category.assoc e q e', hz, zero_comp, comp_zero]

@[reassoc]
theorem differential_naturality {X Y : C} (f : X ⟶ Y) (n : ℕ) :
    (M.termFunctor n).map f ≫ M.differential Y n =
      M.differential X n ≫ (M.termFunctor (n + 1)).map f := by
  let X' := (M.syzygyFunctor n).obj X
  let Y' := (M.syzygyFunctor n).obj Y
  let g : X' ⟶ Y' := (M.syzygyFunctor n).map f
  let pX : M.cofree.obj X' ⟶ M.sigma.obj X' := M.pi.app X'
  let pY : M.cofree.obj Y' ⟶ M.sigma.obj Y' := M.pi.app Y'
  let eX : M.sigma.obj X' ⟶ M.cofree.obj (M.sigma.obj X') := M.eta.app (M.sigma.obj X')
  let eY : M.sigma.obj Y' ⟶ M.cofree.obj (M.sigma.obj Y') := M.eta.app (M.sigma.obj Y')
  have hp : M.cofree.map g ≫ pY = pX ≫ M.sigma.map g := M.pi.naturality g
  have he : M.sigma.map g ≫ eY = eX ≫ M.cofree.map (M.sigma.map g) :=
    M.eta.naturality (M.sigma.map g)
  change M.cofree.map g ≫ (pY ≫ eY) = (pX ≫ eX) ≫ M.cofree.map (M.sigma.map g)
  rw [← Category.assoc (M.cofree.map g) pY eY, hp, Category.assoc pX (M.sigma.map g) eY,
    he, Category.assoc pX eX (M.cofree.map (M.sigma.map g))]

/-- The resolution differential as a natural transformation of the exact term functors. -/
def differentialNatTrans (n : ℕ) : M.termFunctor n ⟶ M.termFunctor (n + 1) where
  app X := M.differential X n
  naturality := fun {_ _} f => M.differential_naturality f n

/-- The cochain complex of the actual functorial injective resolution. -/
def cocomplex (X : C) : CochainComplex C ℕ :=
  CochainComplex.of (fun n => (M.termFunctor n).obj X) (M.differential X)
    (M.differential_comp_differential X)

@[simp] theorem cocomplex_X (X : C) (n : ℕ) :
    (M.cocomplex X).X n = (M.termFunctor n).obj X := rfl

@[simp] theorem cocomplex_d (X : C) (n : ℕ) :
    (M.cocomplex X).d n (n + 1) = M.differential X n := by
  unfold cocomplex
  exact CochainComplex.of_d (fun k => (M.termFunctor k).obj X) (M.differential X) n

/-- The natural morphism between the actual resolution complexes. -/
def cocomplexMap {X Y : C} (f : X ⟶ Y) : M.cocomplex X ⟶ M.cocomplex Y :=
  CochainComplex.ofHom (X := M.cocomplex X) (Y := M.cocomplex Y)
    (fun n => (M.termFunctor n).map f) (fun n => by
      rw [M.cocomplex_d Y n, M.cocomplex_d X n]
      exact M.differential_naturality f n)

@[simp] theorem cocomplexMap_f {X Y : C} (f : X ⟶ Y) (n : ℕ) :
    (M.cocomplexMap f).f n = (M.termFunctor n).map f := rfl

/-- Resolution as a genuine functor to nonnegative cochain complexes. -/
def resolutionFunctor : C ⥤ CochainComplex C ℕ where
  obj := M.cocomplex
  map := M.cocomplexMap
  map_id X := by
    apply HomologicalComplex.hom_ext
    intro n
    change (M.termFunctor n).map (𝟙 X) = 𝟙 ((M.termFunctor n).obj X)
    exact (M.termFunctor n).map_id X
  map_comp f g := by
    apply HomologicalComplex.hom_ext
    intro n
    change (M.termFunctor n).map (f ≫ g) =
      (M.termFunctor n).map f ≫ (M.termFunctor n).map g
    exact (M.termFunctor n).map_comp f g

instance resolutionFunctor_additive : M.resolutionFunctor.Additive where
  map_add {_ _ f g} := by
    apply HomologicalComplex.hom_ext
    intro n
    change (M.termFunctor n).map (f + g) =
      (M.termFunctor n).map f + (M.termFunctor n).map g
    exact (M.termFunctor n).map_add

instance resolutionFunctor_preservesFiniteLimits : PreservesFiniteLimits M.resolutionFunctor :=
  ⟨by
    intros
    apply HomologicalComplex.preservesLimitsOfShape_of_eval
    intro n
    change PreservesLimitsOfShape _ (M.termFunctor n)
    infer_instance⟩

instance resolutionFunctor_preservesFiniteColimits : PreservesFiniteColimits M.resolutionFunctor :=
  ⟨by
    intros
    apply HomologicalComplex.preservesColimitsOfShape_of_eval
    intro n
    change PreservesColimitsOfShape _ (M.termFunctor n)
    infer_instance⟩

instance resolutionFunctor_preservesHomology : M.resolutionFunctor.PreservesHomology :=
  inferInstance

theorem eta_differential (X : C) : M.eta.app X ≫ M.differential X 0 = 0 := by
  let e : X ⟶ M.cofree.obj X := M.eta.app X
  let p : M.cofree.obj X ⟶ M.sigma.obj X := M.pi.app X
  let e' : M.sigma.obj X ⟶ M.cofree.obj (M.sigma.obj X) := M.eta.app (M.sigma.obj X)
  have hz : e ≫ p = 0 := M.zero X
  change e ≫ (p ≫ e') = 0
  rw [← Category.assoc e p e', hz, zero_comp]

/-- The initial augmented short complex is exact. -/
theorem initial_exact (X : C) :
    (ShortComplex.mk (M.eta.app X) (M.differential X 0) (M.eta_differential X)).Exact := by
  let φ : ShortComplex.mk (M.eta.app X) (M.pi.app X) (M.zero X) ⟶
      ShortComplex.mk (M.eta.app X) (M.differential X 0) (M.eta_differential X) :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := M.eta.app (M.sigma.obj X)
      comm₁₂ := by simp
      comm₂₃ := by
        let g : M.cofree.obj X ⟶ M.cofree.obj (M.sigma.obj X) :=
          M.pi.app X ≫ M.eta.app (M.sigma.obj X)
        change 𝟙 (M.cofree.obj X) ≫ g = g
        exact Category.id_comp g }
  have : Mono φ.τ₃ := inferInstanceAs (Mono (M.eta.app (M.sigma.obj X)))
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1 (M.shortExact X).exact

/-- Consecutive resolution differentials form an exact short complex. -/
theorem differential_exact (X : C) (n : ℕ) :
    (ShortComplex.mk (M.differential X n) (M.differential X (n + 1))
      (M.differential_comp_differential X n)).Exact := by
  let Y := (M.syzygyFunctor (n + 1)).obj X
  let p : (M.termFunctor n).obj X ⟶ Y := M.pi.app ((M.syzygyFunctor n).obj X)
  let e : Y ⟶ (M.termFunctor (n + 1)).obj X := M.eta.app Y
  let q : (M.termFunctor (n + 1)).obj X ⟶ M.sigma.obj Y := M.pi.app Y
  have hz : e ≫ q = 0 := M.zero Y
  let A := ShortComplex.mk (M.differential X n) q (by
    change (p ≫ e) ≫ q = 0
    rw [Category.assoc p e q, hz, comp_zero])
  let B := ShortComplex.mk (M.eta.app Y) (M.pi.app Y) (M.zero Y)
  let φ : A ⟶ B :=
    { τ₁ := p
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by
        change p ≫ e = (p ≫ e) ≫ 𝟙 ((M.termFunctor (n + 1)).obj X)
        exact (Category.comp_id (p ≫ e)).symm
      comm₂₃ := by
        change 𝟙 ((M.termFunctor (n + 1)).obj X) ≫ q = q ≫ 𝟙 (M.sigma.obj Y)
        exact (Category.id_comp q).trans (Category.comp_id q).symm }
  have : Epi φ.τ₁ := inferInstanceAs (Epi (M.pi.app ((M.syzygyFunctor n).obj X)))
  have : IsIso φ.τ₂ := by
    change IsIso (𝟙 ((M.termFunctor (n + 1)).obj X))
    infer_instance
  have : Mono φ.τ₃ := by
    change Mono (𝟙 (M.sigma.obj Y))
    infer_instance
  have hA : A.Exact :=
    (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 (M.shortExact Y).exact
  let ψ : A ⟶ ShortComplex.mk (M.differential X n) (M.differential X (n + 1))
      (M.differential_comp_differential X n) :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := M.eta.app (M.sigma.obj Y)
      comm₁₂ := by simp [A]
      comm₂₃ := by
        let e' : M.sigma.obj Y ⟶ (M.termFunctor (n + 1 + 1)).obj X :=
          M.eta.app (M.sigma.obj Y)
        change 𝟙 ((M.termFunctor (n + 1)).obj X) ≫ (q ≫ e') = q ≫ e'
        exact Category.id_comp (q ≫ e') }
  have : Mono ψ.τ₃ := inferInstanceAs (Mono (M.eta.app (M.sigma.obj Y)))
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).1 hA

theorem cocomplex_exactAt_succ (X : C) (n : ℕ) : (M.cocomplex X).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 1 + 1) (by simp) (by simp)]
  simpa only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor',
    cocomplex, CochainComplex.of_d] using M.differential_exact X n

/-- The actual augmentation from the degree-zero single complex. -/
def augmentation (X : C) : (CochainComplex.single₀ C).obj X ⟶ M.cocomplex X :=
  (CochainComplex.fromSingle₀Equiv (M.cocomplex X) X).symm
    ⟨M.eta.app X, by
      rw [M.cocomplex_d X 0]
      exact M.eta_differential X⟩

@[simp] theorem augmentation_f_zero (X : C) : (M.augmentation X).f 0 = M.eta.app X := by
  unfold augmentation
  exact CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

@[reassoc]
theorem augmentation_naturality {X Y : C} (f : X ⟶ Y) :
    M.augmentation X ≫ M.cocomplexMap f =
      (CochainComplex.single₀ C).map f ≫ M.augmentation Y := by
  apply HomologicalComplex.from_single_hom_ext (j := 0)
  simp only [HomologicalComplex.comp_f, augmentation_f_zero, cocomplexMap_f,
    CochainComplex.single₀_map_f_zero]
  change M.eta.app X ≫ M.cofree.map f = f ≫ M.eta.app Y
  exact (M.eta.naturality f).symm

/-- The resolution is constructed from the displayed maps, with its quasi-isomorphism earned. -/
def injectiveResolution (X : C) : InjectiveResolution X where
  cocomplex := M.cocomplex X
  injective n := M.injective ((M.syzygyFunctor n).obj X)
  ι := M.augmentation X
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
        rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
        · refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).2
            ⟨M.initial_exact X, inferInstance⟩
          exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
            (by
              change 𝟙 X ≫ M.eta.app X = (M.augmentation X).f 0 ≫ 𝟙 _
              exact (Category.id_comp (M.eta.app X)).trans
                ((M.augmentation_f_zero X).symm.trans
                  (Category.comp_id ((M.augmentation X).f 0)).symm))
            (by
              change 𝟙 ((M.termFunctor 0).obj X) ≫ M.differential X 0 =
                (M.cocomplex X).d 0 1 ≫ 𝟙 _
              exact (Category.id_comp (M.differential X 0)).trans
                ((M.cocomplex_d X 0).symm.trans
                  (Category.comp_id ((M.cocomplex X).d 0 1)).symm))
        all_goals rfl
    | succ n =>
        rw [quasiIsoAt_iff_exactAt]
        · exact M.cocomplex_exactAt_succ X n
        · exact CochainComplex.exactAt_succ_single_obj _ _⟩

/-- Enough injectives follows from the actual natural presentation. -/
def enoughInjectives : EnoughInjectives C where
  presentation X := ⟨{ J := M.cofree.obj X, injective := M.injective X, f := M.eta.app X }⟩

/-- The bundled resolution morphism uses the natural term maps. -/
def injectiveResolutionHom {X Y : C} (f : X ⟶ Y) :
    InjectiveResolution.Hom (M.injectiveResolution X) (M.injectiveResolution Y) f where
  hom := M.cocomplexMap f
  ι_f_zero_comp_hom_f_zero := by
    change (M.augmentation X).f 0 ≫ (M.cocomplexMap f).f 0 =
      ((CochainComplex.single₀ C).map f).f 0 ≫ (M.augmentation Y).f 0
    exact congrArg (fun g : (CochainComplex.single₀ C).obj X ⟶ M.cocomplex Y => g.f 0)
      (M.augmentation_naturality f)

end FunctorialInjectiveStep
end CategoryTheory
