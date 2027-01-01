/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.AlgebraicTopology.CechNerve
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.EpiMono

/-!
# Free abelian sheaves and the exactness of the Čech complex

For an object `U` of a site `(C, J)`, `freeSheaf J U` is the free abelian sheaf on `U`; it
represents sections over `U`. For a covering morphism `T ⟶ V` the alternating Čech complex
`⋯ ⟶ ℤ[T ×_V T] ⟶ ℤ[T] ⟶ ℤ[V] ⟶ 0` is exact.
-/

@[expose] public noncomputable section

universe w v u

open CategoryTheory Limits Opposite Simplicial

namespace MathlibExt.AlgebraicGeometry.ProEtaleVanishing

variable {C : Type u} [Category.{v} C]

-- The free abelian presheaf on an object.
def freePresheaf : C ⥤ Cᵒᵖ ⥤ AddCommGrpCat.{max w v} :=
  uliftYoneda.{w} ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free

-- Morphisms out of a free abelian presheaf are sections.
def freePresheafHomEquiv (U : C) (F : Cᵒᵖ ⥤ AddCommGrpCat.{max w v}) :
    (freePresheaf.{w}.obj U ⟶ F) ≃ F.obj (op U) :=
  ((AddCommGrpCat.adj.whiskerRight Cᵒᵖ).homEquiv _ _).trans
    (uliftYonedaEquiv.{w} (F := F ⋙ forget AddCommGrpCat))

section Exactness

-- The simplicial presheaf of abelian groups attached to a simplicial object.
abbrev freeSimplicial (X : SimplicialObject C) :
    SimplicialObject (Cᵒᵖ ⥤ AddCommGrpCat.{max w v}) :=
  ((SimplicialObject.whiskering _ _).obj freePresheaf.{w}).obj X

variable (X : SimplicialObject C) (W : C)

-- The map on `ℤ[Hom(W, X)]` induced by a function on `Hom(W, -)`.
def freeFun {A B : C} (φ : (W ⟶ A) → (W ⟶ B)) :
    (freePresheaf.{w}.obj A).obj (op W) ⟶ (freePresheaf.{w}.obj B).obj (op W) :=
  AddCommGrpCat.free.map (↾fun x : ULift.{w} (W ⟶ A) ↦ ULift.up (φ x.down))

theorem freeFun_comp {A B D : C} (φ : (W ⟶ A) → (W ⟶ B)) (ψ : (W ⟶ B) → (W ⟶ D)) :
    freeFun.{w} W φ ≫ freeFun.{w} W ψ = freeFun.{w} W (ψ ∘ φ) :=
  (AddCommGrpCat.free.map_comp _ _).symm

theorem freeFun_id {A : C} : freeFun.{w} W (id : (W ⟶ A) → (W ⟶ A)) = 𝟙 _ :=
  AddCommGrpCat.free.map_id _

theorem freePresheaf_map_app {A B : C} (f : A ⟶ B) :
    (freePresheaf.{w}.map f).app (op W) = freeFun.{w} W (· ≫ f) := rfl

-- The differential of the alternating face map complex of `freeSimplicial X`, on sections.
theorem d_app (n : ℕ) :
    (((AlgebraicTopology.alternatingFaceMapComplex _).obj (freeSimplicial.{w} X)).d (n + 1) n).app
      (op W) = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • freeFun.{w} W (· ≫ X.δ i) := by
  rw [AlgebraicTopology.alternatingFaceMapComplex_obj_d]
  simp only [AlgebraicTopology.AlternatingFaceMapComplex.objD, NatTrans.app_sum, NatTrans.app_zsmul]
  rfl

variable {X W}

-- A contraction `s` of `Hom(W, X)` gives a contracting homotopy in positive degrees.
theorem freeFun_d_add (n : ℕ) (s : ∀ n, (W ⟶ X _⦋n⦌) → (W ⟶ X _⦋n + 1⦌))
    (h0 : ∀ n x, s n x ≫ X.δ 0 = x)
    (hs : ∀ n (i : Fin (n + 2)) (x : W ⟶ X _⦋n + 1⦌),
      s (n + 1) x ≫ X.δ i.succ = s n (x ≫ X.δ i)) :
    freeFun.{w} W (s (n + 1)) ≫
      (∑ i : Fin (n + 3), (-1 : ℤ) ^ (i : ℕ) • freeFun.{w} W (· ≫ X.δ i)) =
      𝟙 _ - (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • freeFun.{w} W (· ≫ X.δ i)) ≫
        freeFun.{w} W (s n) := by
  rw [Fin.sum_univ_succ, Preadditive.comp_add, Preadditive.comp_sum, Preadditive.sum_comp,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · simp only [Fin.val_zero, pow_zero, one_smul, freeFun_comp]
    rw [← freeFun_id]
    congr 1
    exact funext (h0 (n + 1))
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul, Preadditive.comp_neg,
      Preadditive.comp_zsmul, Preadditive.zsmul_comp, freeFun_comp]
    congr 3
    exact funext (hs n i)

end Exactness

-- A short complex of presheaves of abelian groups is exact if it is so on sections.
theorem exact_of_evaluation {S : ShortComplex (Cᵒᵖ ⥤ AddCommGrpCat.{max w v})}
    (h : ∀ W : C, (S.map ((evaluation _ _).obj (op W))).Exact) : S.Exact := by
  rw [ShortComplex.exact_iff_isZero_homology, Functor.isZero_iff]
  intro W
  exact ((ShortComplex.exact_iff_isZero_homology _).1 (h W.unop)).of_iso
    (S.mapHomologyIso ((evaluation _ _).obj W)).symm

section Cech

variable {T V : C} (f : T ⟶ V) [HasFiniteLimits C]

-- The Čech nerve of a morphism.
abbrev cech : SimplicialObject C := (Arrow.mk f).cechNerve

-- The `i`-th projection of the Čech nerve.
abbrev cechπ (n : ℕ) (i : Fin (n + 1)) : cech f _⦋n⦌ ⟶ T :=
  WidePullback.π (fun _ : Fin (n + 1) ↦ (Arrow.mk f).hom) i

-- The augmentation of the Čech nerve.
abbrev cechBase (n : ℕ) : cech f _⦋n⦌ ⟶ V :=
  WidePullback.base (fun _ : Fin (n + 1) ↦ (Arrow.mk f).hom)

theorem cechπ_comp (n : ℕ) (i : Fin (n + 1)) : cechπ f n i ≫ f = cechBase f n :=
  WidePullback.π_arrow _ i

theorem cech_δ_π (n : ℕ) (i : Fin (n + 2)) (j : Fin (n + 1)) :
    (cech f).δ i ≫ cechπ f n j = cechπ f (n + 1) (i.succAbove j) :=
  WidePullback.lift_π _ _ _ _ _

theorem cech_δ_base (n : ℕ) (i : Fin (n + 2)) :
    (cech f).δ i ≫ cechBase f n = cechBase f (n + 1) :=
  WidePullback.lift_base _ _ _ _

theorem cech_hom_ext {W : C} {n : ℕ} {a b : W ⟶ cech f _⦋n⦌}
    (h : ∀ i, a ≫ cechπ f n i = b ≫ cechπ f n i) : a = b := by
  refine WidePullback.hom_ext _ _ _ h ?_
  have h0 := congrArg (· ≫ f) (h 0)
  simp only [Category.assoc, cechπ_comp] at h0
  exact h0

variable {f} (W : C)

open Classical in
-- A chosen lift to `T` of a morphism to `V` which lifts, and `t` otherwise.
def chosenLift (t : W ⟶ T) (φ : W ⟶ V) : W ⟶ T :=
  if h : ∃ a : W ⟶ T, a ≫ f = φ then h.choose else t

omit [HasFiniteLimits C] in
theorem chosenLift_comp (t : W ⟶ T) (φ : W ⟶ V) (h : ∃ a : W ⟶ T, a ≫ f = φ) :
    chosenLift (f := f) W t φ ≫ f = φ := by
  rw [chosenLift, dite_eq_left h]
  exact h.choose_spec

-- The contraction of the Čech nerve on `Hom(W, -)`.
def cechContraction (t : W ⟶ T) (n : ℕ) (x : W ⟶ cech f _⦋n⦌) : W ⟶ cech f _⦋n + 1⦌ :=
  WidePullback.lift (x ≫ cechBase f n)
    (Fin.cons (chosenLift (f := f) W t (x ≫ cechBase f n)) fun i ↦ x ≫ cechπ f n i) (by
      intro i
      refine Fin.cases ?_ (fun i ↦ ?_) i
      · exact chosenLift_comp W t _ ⟨x ≫ cechπ f n 0, by rw [Category.assoc, cechπ_comp]⟩
      · simp only [Fin.cons_succ, Category.assoc]
        exact congrArg (x ≫ ·) (cechπ_comp f n i))

theorem cechContraction_π_zero (t : W ⟶ T) (n : ℕ) (x : W ⟶ cech f _⦋n⦌) :
    cechContraction W t n x ≫ cechπ f (n + 1) 0 =
      chosenLift (f := f) W t (x ≫ cechBase f n) :=
  WidePullback.lift_π _ _ _ _ _

theorem cechContraction_π_succ (t : W ⟶ T) (n : ℕ) (x : W ⟶ cech f _⦋n⦌) (i : Fin (n + 1)) :
    cechContraction W t n x ≫ cechπ f (n + 1) i.succ = x ≫ cechπ f n i :=
  WidePullback.lift_π _ _ _ _ _

theorem cechContraction_δ_zero (t : W ⟶ T) (n : ℕ) (x : W ⟶ cech f _⦋n⦌) :
    cechContraction W t n x ≫ (cech f).δ 0 = x := by
  refine cech_hom_ext f fun i ↦ ?_
  rw [Category.assoc, cech_δ_π, Fin.succAbove_zero, cechContraction_π_succ]

theorem cechContraction_δ_succ (t : W ⟶ T) (n : ℕ) (i : Fin (n + 2))
    (x : W ⟶ cech f _⦋n + 1⦌) :
    cechContraction W t (n + 1) x ≫ (cech f).δ i.succ =
      cechContraction W t n (x ≫ (cech f).δ i) := by
  refine cech_hom_ext f fun j ↦ ?_
  rw [Category.assoc, cech_δ_π]
  refine Fin.cases ?_ (fun j ↦ ?_) j
  · rw [Fin.succ_succAbove_zero, cechContraction_π_zero, cechContraction_π_zero, Category.assoc,
      cech_δ_base]
  · rw [Fin.succ_succAbove_succ, cechContraction_π_succ, cechContraction_π_succ, Category.assoc,
      cech_δ_π]

theorem cechContraction_δ_one (t : W ⟶ T) (x : W ⟶ cech f _⦋0⦌) :
    cechContraction W t 0 x ≫ (cech f).δ 1 ≫ cechπ f 0 0 =
      chosenLift (f := f) W t (x ≫ cechBase f 0) := by
  rw [cech_δ_π]
  exact cechContraction_π_zero W t 0 x

-- The alternating Čech complex of free abelian presheaves.
abbrev cechPresheafComplex : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{max w v}) ℕ :=
  (AlgebraicTopology.alternatingFaceMapComplex _).obj (freeSimplicial.{w} (cech f))

theorem exists_d_eq_of_d_eq_zero (n : ℕ)
    (x : (freePresheaf.{w}.obj (cech f _⦋n + 1⦌)).obj (op W))
    (hx : (ConcreteCategory.hom (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
      freeFun.{w} W (· ≫ (cech f).δ i))) x = 0) :
    ∃ y, (ConcreteCategory.hom (∑ i : Fin (n + 3), (-1 : ℤ) ^ (i : ℕ) •
      freeFun.{w} W (· ≫ (cech f).δ i))) y = x := by
  by_cases hT : Nonempty (W ⟶ T)
  · obtain ⟨t⟩ := hT
    have h := freeFun_d_add.{w} n (cechContraction (f := f) W t)
      (cechContraction_δ_zero W t) (cechContraction_δ_succ W t)
    refine ⟨freeFun.{w} W (cechContraction W t (n + 1)) x, ?_⟩
    have h1 := congrArg (fun m ↦ (ConcreteCategory.hom m) x) h
    refine h1.trans ?_
    change x - (freeFun.{w} W (cechContraction W t n)) ((ConcreteCategory.hom
      (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • freeFun.{w} W (· ≫ (cech f).δ i))) x) = x
    rw [hx, map_zero, sub_zero]
  · have : IsEmpty (W ⟶ cech f _⦋n + 1⦌) := ⟨fun a ↦ hT ⟨a ≫ cechπ f (n + 1) 0⟩⟩
    have : Subsingleton ((freePresheaf.{w}.obj (cech f _⦋n + 1⦌)).obj (op W)) :=
      inferInstanceAs (Subsingleton (FreeAbelianGroup (ULift.{w} (W ⟶ cech f _⦋n + 1⦌))))
    exact ⟨0, Subsingleton.elim _ _⟩

theorem exists_d_eq_of_base_eq_zero
    (x : (freePresheaf.{w}.obj (cech f _⦋0⦌)).obj (op W))
    (hx : (ConcreteCategory.hom (freeFun.{w} W (· ≫ cechBase f 0))) x = 0) :
    ∃ y, (ConcreteCategory.hom (∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) •
      freeFun.{w} W (· ≫ (cech f).δ i))) y = x := by
  by_cases hT : Nonempty (W ⟶ T)
  · obtain ⟨t⟩ := hT
    refine ⟨freeFun.{w} W (cechContraction W t 0) x, ?_⟩
    -- the section of `T₀ → V` on the image
    let r : (W ⟶ V) → (W ⟶ cech f _⦋0⦌) := fun φ ↦
      WidePullback.lift (chosenLift (f := f) W t φ ≫ f)
        (fun _ ↦ chosenLift (f := f) W t φ) (fun _ ↦ rfl)
    have hr : ∀ φ, r φ ≫ cechπ f 0 0 = chosenLift (f := f) W t φ := fun φ ↦
      WidePullback.lift_π _ _ _ _ _
    have h1 : freeFun.{w} W (cechContraction (f := f) W t 0) ≫
        (∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • freeFun.{w} W (· ≫ (cech f).δ i)) =
        𝟙 _ - freeFun.{w} W (· ≫ cechBase f 0) ≫ freeFun.{w} W r := by
      rw [Fin.sum_univ_two, Preadditive.comp_add]
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
        Preadditive.comp_neg, freeFun_comp, sub_eq_add_neg]
      congr 1
      · rw [← freeFun_id]
        congr 1
        exact funext (cechContraction_δ_zero W t 0)
      · congr 2
        funext x
        refine cech_hom_ext f fun i ↦ ?_
        obtain rfl : i = 0 := Fin.eq_zero i
        change (cechContraction W t 0 x ≫ (cech f).δ 1) ≫ cechπ f 0 0 =
          r (x ≫ cechBase f 0) ≫ cechπ f 0 0
        rw [Category.assoc, cechContraction_δ_one, hr]
    have h2 := congrArg (fun m ↦ (ConcreteCategory.hom m) x) h1
    refine h2.trans ?_
    change x - (freeFun.{w} W r) ((freeFun.{w} W (· ≫ cechBase f 0)) x) = x
    rw [hx, map_zero, sub_zero]
  · have : IsEmpty (W ⟶ cech f _⦋0⦌) := ⟨fun a ↦ hT ⟨a ≫ cechπ f 0 0⟩⟩
    have : Subsingleton ((freePresheaf.{w}.obj (cech f _⦋0⦌)).obj (op W)) :=
      inferInstanceAs (Subsingleton (FreeAbelianGroup (ULift.{w} (W ⟶ cech f _⦋0⦌))))
    exact ⟨0, Subsingleton.elim _ _⟩

variable (f)

-- The Čech complex of free abelian presheaves is exact in positive degrees.
theorem cechPresheafComplex_exact_succ (n : ℕ) :
    (ShortComplex.mk ((cechPresheafComplex.{w} (f := f)).d (n + 2) (n + 1))
      ((cechPresheafComplex.{w} (f := f)).d (n + 1) n)
      (HomologicalComplex.d_comp_d _ _ _ _)).Exact := by
  refine exact_of_evaluation fun W ↦ ?_
  rw [ShortComplex.ab_exact_iff]
  intro x hx
  have hx' : (ConcreteCategory.hom
      (((cechPresheafComplex.{w} (f := f)).d (n + 1) n).app (op W))) x = 0 := hx
  rw [d_app] at hx'
  obtain ⟨y, hy⟩ := exists_d_eq_of_d_eq_zero.{w} W n x hx'
  rw [← d_app] at hy
  exact ⟨y, hy⟩

theorem cechPresheafComplex_d_base : (cechPresheafComplex.{w} (f := f)).d 1 0 ≫
    freePresheaf.{w}.map (cechBase f 0) = 0 := by
  have h : ∀ i : Fin 2, freePresheaf.{w}.map ((cech f).δ i) ≫ freePresheaf.{w}.map (cechBase f 0) =
      freePresheaf.{w}.map (cechBase f 1) := fun i ↦ by
    rw [← cech_δ_base f 0 i, Functor.map_comp]
  have hd : (cechPresheafComplex.{w} (f := f)).d 1 0 =
      freePresheaf.{w}.map ((cech f).δ 0) - freePresheaf.{w}.map ((cech f).δ 1) := by
    rw [AlgebraicTopology.alternatingFaceMapComplex_obj_d]
    refine (Fin.sum_univ_two (fun i : Fin 2 ↦
      (-1 : ℤ) ^ (i : ℕ) • (freeSimplicial.{w} (cech f)).δ i)).trans ?_
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, sub_eq_add_neg]
    rfl
  rw [hd, Preadditive.sub_comp, h, h, sub_self]

-- The Čech complex of free abelian presheaves is exact at `ℤ[T]`.
theorem cechPresheafComplex_exact_zero :
    (ShortComplex.mk ((cechPresheafComplex.{w} (f := f)).d 1 0)
      (freePresheaf.{w}.map (cechBase f 0)) (cechPresheafComplex_d_base f)).Exact := by
  refine exact_of_evaluation fun W ↦ ?_
  rw [ShortComplex.ab_exact_iff]
  intro x hx
  obtain ⟨y, hy⟩ := exists_d_eq_of_base_eq_zero.{w} W x hx
  have hd := d_app.{w} (cech f) W 0
  refine ⟨y, Eq.trans ?_ hy⟩
  exact congrArg (fun m ↦ (ConcreteCategory.hom m) y) hd

end Cech

end MathlibExt.AlgebraicGeometry.ProEtaleVanishing
