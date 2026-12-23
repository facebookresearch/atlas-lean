/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.ExtFamilyComparison
public import Mathlib.CategoryTheory.Triangulated.Yoneda
public import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Comparison of morphism groups along a triangulated functor

For a triangulated functor `F : C ⥤ D` and a family of morphisms `Z' ⟶ F.obj Z`, the objects `A` of
`C` for which the morphisms `Z' ⟶ F.obj (A⟦n⟧)` are the finite sums of the images of morphisms
`Z ⟶ A⟦n⟧` in a unique way (`goodD`). They are closed under shifts and extensions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace MathlibExt.CategoryTheory.Triangulated.HomComparison

open ExtComparison

noncomputable section

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D] (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
  {Z : C} {Z' : D} {B : Type*} (T : B → (Z' ⟶ F.obj Z))

-- The comparison map given by a family of morphisms.
def cmp (A : C) : (B →₀ (Z ⟶ A)) →+ (Z' ⟶ F.obj A) :=
  Finsupp.liftAddHom fun b => AddMonoidHom.mk' (fun x => T b ≫ F.map x) fun x y => by
    rw [F.map_add, Preadditive.comp_add]

lemma cmp_apply (A : C) (x : B →₀ (Z ⟶ A)) : cmp F T A x = x.sum fun b y => T b ≫ F.map y := rfl

lemma cmp_naturality {A A' : C} (f : A ⟶ A') :
    (cmp F T A').comp (rng B (Preadditive.rightComp Z f)) =
      (Preadditive.rightComp Z' (F.map f)).comp (cmp F T A) := by
  ext b x
  have h1 : rng B (Preadditive.rightComp Z f) (Finsupp.single b x) = Finsupp.single b (x ≫ f) :=
    Finsupp.mapRange_single (hf := map_zero _)
  simp only [AddMonoidHom.comp_apply, Finsupp.singleAddHom_apply, h1]
  simp [cmp, Preadditive.rightComp]

lemma bijective_cmp_of_iso {A A' : C} (e : A ≅ A') (h : Function.Bijective (cmp F T A)) :
    Function.Bijective (cmp F T A') := by
  have h1 : Function.Bijective (rng B (Preadditive.rightComp Z e.hom)) := by
    refine ⟨injective_rng B fun x y hxy => ?_,
      fun y => ⟨rng B (Preadditive.rightComp Z e.inv) y, ?_⟩⟩
    · exact (cancel_mono e.hom).1 hxy
    · ext b
      change (y b ≫ e.inv) ≫ e.hom = y b
      simp
  have h2 : Function.Bijective (Preadditive.rightComp Z' (F.map e.hom)) := by
    refine ⟨fun x y hxy => (cancel_mono (F.map e.hom)).1 hxy, fun y => ⟨y ≫ F.map e.inv, ?_⟩⟩
    change (y ≫ F.map e.inv) ≫ F.map e.hom = y
    rw [Category.assoc, ← F.map_comp, e.inv_hom_id, F.map_id, Category.comp_id]
  have h3 := congrArg DFunLike.coe (cmp_naturality F T e.hom)
  refine (Function.Bijective.of_comp_iff _ h1).1 ?_
  change Function.Bijective ((cmp F T A').comp (rng B (Preadditive.rightComp Z e.hom)))
  rw [h3]
  exact h2.comp h

lemma exact_rightComp₂ {T' : Triangle C} (hT : T' ∈ distTriang C) (W : C) :
    Function.Exact (Preadditive.rightComp W T'.mor₁) (Preadditive.rightComp W T'.mor₂) := by
  intro x
  constructor
  · intro hx
    obtain ⟨g, hg⟩ := T'.coyoneda_exact₂ hT x hx
    exact ⟨g, hg.symm⟩
  · rintro ⟨y, rfl⟩
    change (y ≫ T'.mor₁) ≫ T'.mor₂ = 0
    rw [Category.assoc, comp_distTriang_mor_zero₁₂ _ hT, comp_zero]

lemma exact_rightComp₃ {T' : Triangle C} (hT : T' ∈ distTriang C) (W : C) :
    Function.Exact (Preadditive.rightComp W T'.mor₂) (Preadditive.rightComp W T'.mor₃) := by
  intro x
  constructor
  · intro hx
    obtain ⟨g, hg⟩ := T'.coyoneda_exact₃ hT x hx
    exact ⟨g, hg.symm⟩
  · rintro ⟨y, rfl⟩
    change (y ≫ T'.mor₂) ≫ T'.mor₃ = 0
    rw [Category.assoc, comp_distTriang_mor_zero₂₃ _ hT, comp_zero]

lemma bijective_cmp₂ {T' : Triangle C} (hT : T' ∈ distTriang C)
    (h₀ : Function.Bijective (cmp F T (T'.obj₃⟦(-1 : ℤ)⟧)))
    (h₁ : Function.Bijective (cmp F T T'.obj₁)) (h₃ : Function.Bijective (cmp F T T'.obj₃))
    (h₄ : Function.Bijective (cmp F T (T'.obj₁⟦(1 : ℤ)⟧))) :
    Function.Bijective (cmp F T T'.obj₂) := by
  have hT' := inv_rot_of_distTriang _ hT
  have hF := F.map_distinguished _ hT
  have hF' := F.map_distinguished _ hT'
  refine AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (rng B (Preadditive.rightComp Z T'.invRotate.mor₁)) (rng B (Preadditive.rightComp Z T'.mor₁))
    (rng B (Preadditive.rightComp Z T'.mor₂)) (rng B (Preadditive.rightComp Z T'.mor₃))
    (Preadditive.rightComp Z' (F.map T'.invRotate.mor₁)) (Preadditive.rightComp Z' (F.map T'.mor₁))
    (Preadditive.rightComp Z' (F.map T'.mor₂)) (Preadditive.rightComp Z' (F.map T'.mor₃)) _ _ _ _ _
    (cmp_naturality F T T'.invRotate.mor₁).symm (cmp_naturality F T _).symm
    (cmp_naturality F T _).symm (cmp_naturality F T _).symm
    (exact_rng B (exact_rightComp₂ hT' Z)) (exact_rng B (exact_rightComp₂ hT Z))
    (exact_rng B (exact_rightComp₃ hT Z)) (exact_rightComp₂ hF' Z') (exact_rightComp₂ hF Z') ?_
    h₀.2 h₁ h₃ h₄.1
  intro x
  refine Iff.trans ?_ (exact_rightComp₃ hF Z' x)
  change x ≫ F.map T'.mor₃ = 0 ↔ x ≫ F.map T'.mor₃ ≫ (F.commShiftIso (1 : ℤ)).hom.app T'.obj₁ = 0
  constructor
  · intro h
    rw [← Category.assoc, h, zero_comp]
  · intro h
    refine (cancel_mono ((F.commShiftIso (1 : ℤ)).hom.app T'.obj₁)).1 ?_
    rw [Category.assoc, zero_comp]
    exact h

/-- **Objects with bijective comparison maps.** Let `F : C ⥤ D` be a triangulated functor between
pretriangulated categories and `T b : Z' ⟶ F.obj Z` a family of morphisms. The class of the objects
`A` of `C` such that, for every integer `n`, every morphism `Z' ⟶ F.obj (A⟦n⟧)` is
`∑ b, T b ≫ F.map (x b)` for a unique finitely supported family of morphisms `x b : Z ⟶ A⟦n⟧`. -/
def goodD : ObjectProperty C := fun A => ∀ n : ℤ, Function.Bijective (cmp F T (A⟦n⟧))

instance instIsClosedUnderIsomorphismsGoodD : (goodD F T).IsClosedUnderIsomorphisms where
  of_iso e h n := bijective_cmp_of_iso F T ((shiftFunctor C n).mapIso e) (h n)

lemma goodD_shift {A : C} (h : goodD F T A) (m : ℤ) : goodD F T (A⟦m⟧) := fun n =>
  bijective_cmp_of_iso F T ((shiftFunctorAdd C m n).app A) (h (m + n))

/-- **Bijectivity of comparison maps is closed under extensions.** If the class `goodD F T` contains
the first and the third object of a distinguished triangle, it contains the second one. -/
lemma goodD_ext₂ {T' : Triangle C} (hT : T' ∈ distTriang C) (h₁ : goodD F T T'.obj₁)
    (h₃ : goodD F T T'.obj₃) : goodD F T T'.obj₂ := fun n =>
  bijective_cmp₂ F T (Triangle.shift_distinguished T' hT n)
    (bijective_cmp_of_iso F T ((shiftFunctorAdd C n (-1 : ℤ)).app _) (h₃ _)) (h₁ n) (h₃ n)
    (bijective_cmp_of_iso F T ((shiftFunctorAdd C n (1 : ℤ)).app _) (h₁ _))

lemma goodD_of_isZero {A : C} (h : IsZero A) : goodD F T A := by
  intro n
  have h1 : IsZero (A⟦n⟧) := (shiftFunctor C n).map_isZero h
  have h2 : IsZero (F.obj (A⟦n⟧)) := F.map_isZero h1
  exact ⟨fun x y _ => by ext b; exact h1.eq_of_tgt _ _,
    fun y => ⟨0, by rw [map_zero]; exact h2.eq_of_tgt _ _⟩⟩

-- The comparison map only depends on the family up to isomorphism.
lemma bijective_cmp_change {Z₂ : C} {Z₂' : D} {T₂ : B → (Z₂' ⟶ F.obj Z₂)} (a : Z ≅ Z₂)
    (b : Z₂' ≅ Z') (h : ∀ i, b.hom ≫ T i ≫ F.map a.hom = T₂ i) {A : C}
    (hT : Function.Bijective (cmp F T A)) : Function.Bijective (cmp F T₂ A) := by
  let e₁ : (B →₀ (Z₂ ⟶ A)) ≃ (B →₀ (Z ⟶ A)) :=
    Finsupp.mapRange.equiv (a.symm.homFromEquiv) (by simp)
  let e₂ : (Z' ⟶ F.obj A) ≃ (Z₂' ⟶ F.obj A) := b.symm.homFromEquiv
  have h1 : (cmp F T₂ A : _ → _) = e₂ ∘ (cmp F T A) ∘ e₁ := by
    funext x
    have h2 : cmp F T A (e₁ x) = x.sum fun i y => T i ≫ F.map (a.hom ≫ y) :=
      Finsupp.sum_mapRange_index (hf := comp_zero) (fun i => map_zero _)
    change cmp F T₂ A x = b.hom ≫ cmp F T A (e₁ x)
    rw [h2, cmp_apply, Finsupp.sum, Finsupp.sum, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← h, F.map_comp]
    simp only [Category.assoc]
  rw [h1]
  exact e₂.bijective.comp (hT.comp e₁.bijective)

-- The shifted family.
def shiftT (n : ℤ) (b : B) : Z'⟦n⟧ ⟶ F.obj (Z⟦n⟧) :=
  (T b)⟦n⟧' ≫ (F.commShiftIso n).inv.app Z

lemma bijective_cmp_shift {A : C} (n : ℤ) (h : Function.Bijective (cmp F T A)) :
    Function.Bijective (cmp F (shiftT F T n) (A⟦n⟧)) := by
  let e₁ : (B →₀ (Z ⟶ A)) ≃ (B →₀ (Z⟦n⟧ ⟶ A⟦n⟧)) :=
    Finsupp.mapRange.equiv ((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor C n)).homEquiv)
      (Functor.map_zero _ _ _)
  let e₂ : (Z' ⟶ F.obj A) ≃ (Z'⟦n⟧ ⟶ F.obj (A⟦n⟧)) :=
    ((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor D n)).homEquiv).trans
      (((F.commShiftIso n).app A).symm.homToEquiv)
  refine (Function.Bijective.of_comp_iff _ e₁.bijective).1 ?_
  have h1 : (cmp F (shiftT F T n) (A⟦n⟧) : _ → _) ∘ e₁ = e₂ ∘ (cmp F T A) := by
    funext x
    have h2 : cmp F (shiftT F T n) (A⟦n⟧) (e₁ x) =
        x.sum fun i y => shiftT F T n i ≫ F.map (y⟦n⟧') :=
      Finsupp.sum_mapRange_index (hf := Functor.map_zero _ _ _) (fun i => map_zero _)
    change cmp F (shiftT F T n) (A⟦n⟧) (e₁ x) = (cmp F T A x)⟦n⟧' ≫ (F.commShiftIso n).inv.app A
    rw [h2, cmp_apply, Finsupp.sum, Finsupp.sum, Functor.map_sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h3 := (F.commShiftIso n).inv.naturality (x i)
    dsimp at h3
    rw [shiftT, Category.assoc, ← h3, Functor.map_comp, Category.assoc]
  rw [h1]
  exact e₂.bijective.comp h

lemma bijective_cmp_shift_of_goodD {A : C} (h : goodD F T A) (n : ℤ) :
    Function.Bijective (cmp F (shiftT F T n) A) :=
  bijective_cmp_of_iso F _ ((shiftFunctorCompIsoId C (-n) n (by omega)).app A)
    (bijective_cmp_shift F T n (h (-n)))

end

end MathlibExt.CategoryTheory.Triangulated.HomComparison
