/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.CategoryTheory.Triangulated.Subcategory

import Mathlib.Algebra.FiveLemma

/-!
# Objects on which a triangulated functor is bijective from a fixed source

For a functor `F : C ⥤ D` between categories with shifts by integers and an object `A` of `C`,
`homBijective F A` is the class of objects `B` such that `F` is bijective on `A ⟶ B⟦n⟧` for every
integer `n`. When `F` is triangulated, it is a triangulated subcategory closed under isomorphisms.

In a derived category, a triangulated subcategory closed under isomorphisms contains a bounded
complex as soon as it contains each of its terms, placed in degree zero.
-/

public noncomputable section

universe w v₁ v₂ u₁ u₂

namespace MathlibExt.CategoryTheory.Triangulated

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open _root_.CategoryTheory.Pretriangulated

section Definition

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D] [HasShift C ℤ]
  (F : C ⥤ D) (A : C)

/-- The objects `B` such that the functor `F` is bijective on the morphisms from `A` to `B⟦n⟧`,
for every integer `n`. -/
def homBijective : ObjectProperty C := fun B ↦
  ∀ n : ℤ, Function.Bijective (fun f : A ⟶ B⟦n⟧ ↦ F.map f)

/-- `B` lies in `homBijective F A` exactly when `F` is bijective on the morphisms from `A` to every
integer shift of `B`. -/
theorem homBijective_iff (B : C) :
    homBijective F A B ↔ ∀ n : ℤ, Function.Bijective (fun f : A ⟶ B⟦n⟧ ↦ F.map f) :=
  Iff.rfl

omit [HasShift C ℤ] in
private theorem bijective_of_iso {B B' : C} (e : B ≅ B')
    (h : Function.Bijective (fun f : A ⟶ B ↦ F.map f)) :
    Function.Bijective (fun f : A ⟶ B' ↦ F.map f) := by
  constructor
  · intro f g hfg
    have : F.map (f ≫ e.inv) = F.map (g ≫ e.inv) := by
      simp only [F.map_comp]
      exact congrArg (· ≫ F.map e.inv) hfg
    simpa using congrArg (· ≫ e.hom) (h.1 this)
  · intro g
    obtain ⟨f, hf⟩ := h.2 (g ≫ F.map e.inv)
    refine ⟨f ≫ e.hom, ?_⟩
    have hf' : F.map f = g ≫ F.map e.inv := hf
    change F.map (f ≫ e.hom) = g
    rw [F.map_comp, hf', Category.assoc, ← F.map_comp, e.inv_hom_id, F.map_id, Category.comp_id]

/-- If `B` lies in `homBijective F A`, then `F` is bijective on the morphisms from `A` to `B`. -/
theorem homBijective.bijective {F : C ⥤ D} {A B : C} (h : homBijective F A B) :
    Function.Bijective (fun f : A ⟶ B ↦ F.map f) :=
  bijective_of_iso F A ((shiftFunctorZero C ℤ).app B) (h 0)

instance homBijective_isClosedUnderIsomorphisms :
    (homBijective F A).IsClosedUnderIsomorphisms where
  of_iso e h n := bijective_of_iso F A ((shiftFunctor C n).mapIso e) (h n)

instance homBijective_isStableUnderShift : (homBijective F A).IsStableUnderShift ℤ where
  isStableUnderShiftBy a :=
    { le_shift := fun B h n ↦
        bijective_of_iso F A ((shiftFunctorAdd C a n).app B) (h (a + n)) }

end Definition

section Triangulated

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Preadditive C] [Preadditive D] [HasZeroObject C] [HasZeroObject D]
  [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]
  (F : C ⥤ D) (A : C)

private theorem exact_comp (T : Triangle C) (hT : T ∈ distTriang C) (X : C) :
    Function.Exact (Preadditive.rightComp X T.mor₁) (Preadditive.rightComp X T.mor₂) := by
  intro g
  constructor
  · intro hg
    obtain ⟨f, hf⟩ := T.coyoneda_exact₂ hT g hg
    exact ⟨f, hf.symm⟩
  · rintro ⟨f, rfl⟩
    simp [Preadditive.rightComp, comp_distTriang_mor_zero₁₂ T hT]

variable [F.CommShift ℤ] [F.IsTriangulated]

private theorem bijective_of_triangle (T : Triangle C) (hT : T ∈ distTriang C)
    (h₀ : Function.Bijective (fun f : A ⟶ T.obj₃⟦(-1 : ℤ)⟧ ↦ F.map f))
    (h₁ : Function.Bijective (fun f : A ⟶ T.obj₁ ↦ F.map f))
    (h₃ : Function.Bijective (fun f : A ⟶ T.obj₃ ↦ F.map f))
    (h₄ : Function.Bijective (fun f : A ⟶ T.obj₁⟦(1 : ℤ)⟧ ↦ F.map f)) :
    Function.Bijective (fun f : A ⟶ T.obj₂ ↦ F.map f) := by
  let φ (B : C) : (A ⟶ B) →+ (F.obj A ⟶ F.obj B) := F.mapAddHom
  have hinv := inv_rot_of_distTriang _ hT
  have hrot := rot_of_distTriang _ hT
  have hc {B B' : C} (g : B ⟶ B') :
      (Preadditive.rightComp (F.obj A) (F.map g)).comp (φ B) =
        (φ B').comp (Preadditive.rightComp A g) := by
    ext f
    simp [φ, Preadditive.rightComp]
  exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (Preadditive.rightComp A T.invRotate.mor₁) (Preadditive.rightComp A T.mor₁)
    (Preadditive.rightComp A T.mor₂) (Preadditive.rightComp A T.mor₃)
    (Preadditive.rightComp (F.obj A) (F.map T.invRotate.mor₁))
    (Preadditive.rightComp (F.obj A) (F.map T.mor₁))
    (Preadditive.rightComp (F.obj A) (F.map T.mor₂))
    (Preadditive.rightComp (F.obj A) (F.map T.mor₃))
    (φ _) (φ _) (φ _) (φ _) (φ _)
    (hc _) (hc _) (hc _) (hc _)
    (exact_comp _ hinv A) (exact_comp _ hT A) (exact_comp _ hrot A)
    (exact_comp _ (F.map_distinguished _ hinv) (F.obj A))
    (exact_comp _ (F.map_distinguished _ hT) (F.obj A))
    (exact_comp _ (F.map_distinguished _ hrot) (F.obj A))
    h₀.2 h₁ h₃ h₄.1

instance homBijective_isTriangulatedClosed₂ : (homBijective F A).IsTriangulatedClosed₂ :=
  ObjectProperty.IsTriangulatedClosed₂.mk' fun T hT h₁ h₃ n ↦ by
    have hs : ∀ (B : C) (_ : homBijective F A B) (m : ℤ),
        Function.Bijective (fun f : A ⟶ (B⟦n⟧)⟦m⟧ ↦ F.map f) := fun B hB m ↦
      bijective_of_iso F A ((shiftFunctorAdd C n m).app B) (hB (n + m))
    exact bijective_of_triangle F A _ (Triangle.shift_distinguished T hT n)
      (hs _ h₃ (-1)) (h₁ n) (h₃ n) (hs _ h₁ 1)

instance homBijective_isTriangulated : (homBijective F A).IsTriangulated where
  exists_zero := by
    obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := C)
    have hZ : IsZero Z := ⟨hZ.1, hZ.2⟩
    refine ⟨Z, hZ, fun n ↦ ?_⟩
    have h : IsZero (Z⟦n⟧) := (shiftFunctor C n).map_isZero hZ
    have h' : IsZero (F.obj (Z⟦n⟧)) := F.map_isZero h
    exact ⟨fun f g _ ↦ h.eq_of_tgt f g, fun g ↦ ⟨0, h'.eq_of_tgt _ g⟩⟩

end Triangulated

section Bounded

variable {𝒜 : Type u₁} [Category.{v₁} 𝒜] [Abelian 𝒜] [HasDerivedCategory.{w} 𝒜]

/-- The inclusion of the last term of a complex that vanishes above degree `b`. -/
private def topTerm (K : CochainComplex 𝒜 ℤ) (b : ℤ) [K.IsStrictlyLE b] :
    (HomologicalComplex.single 𝒜 (ComplexShape.up ℤ) b).obj (K.X b) ⟶ K :=
  HomologicalComplex.mkHomFromSingle (𝟙 (K.X b)) fun k hk ↦
    (K.isZero_of_isStrictlyLE b k (by simp only [ComplexShape.up_Rel] at hk; lia)).eq_of_tgt _ _

omit [HasDerivedCategory.{w} 𝒜] in
private theorem isIso_topTerm_f (K : CochainComplex 𝒜 ℤ) (b : ℤ) [K.IsStrictlyLE b] :
    IsIso ((topTerm K b).f b) := by
  rw [topTerm, HomologicalComplex.mkHomFromSingle_f, Category.comp_id]
  infer_instance

omit [HasDerivedCategory.{w} 𝒜] in
private theorem topTerm_shortExact (K : CochainComplex 𝒜 ℤ) (b : ℤ) [K.IsStrictlyLE b] :
    (ShortComplex.mk (topTerm K b) (cokernel.π (topTerm K b))
      (cokernel.condition _)).ShortExact := by
  have : Mono (topTerm K b) := by
    have (i : ℤ) : Mono ((topTerm K b).f i) := by
      by_cases hi : i = b
      · subst hi
        have := isIso_topTerm_f K i
        infer_instance
      · exact ⟨fun _ _ _ ↦ (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi).eq_of_tgt _ _⟩
    exact HomologicalComplex.mono_of_mono_f _ this
  have hc : IsColimit (CokernelCofork.ofπ (cokernel.π (topTerm K b)) (cokernel.condition _)) :=
    cokernelIsCokernel _
  exact { exact := ShortComplex.exact_of_g_is_cokernel _ hc }

/-- A triangulated subcategory of a derived category that is closed under isomorphisms contains
every bounded complex whose terms, placed in degree zero, all lie in it. -/
theorem Q_obj_mem_of_bounded (P : ObjectProperty (DerivedCategory 𝒜)) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] (K : CochainComplex 𝒜 ℤ) (a b : ℤ)
    [K.IsStrictlyGE a] [K.IsStrictlyLE b]
    (h : ∀ i : ℤ, P ((DerivedCategory.singleFunctor 𝒜 0).obj (K.X i))) :
    P (DerivedCategory.Q.obj K) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, b < a + m := ⟨(b - a + 1).toNat, by lia⟩
  induction m generalizing K b with
  | zero =>
    have hK : IsZero K := by
      rw [IsZero.iff_id_eq_zero]
      ext i
      by_cases hi : i < a
      · exact (K.isZero_of_isStrictlyGE a i hi).eq_of_src _ _
      · exact (K.isZero_of_isStrictlyLE b i (by lia)).eq_of_src _ _
    exact P.prop_of_isZero (DerivedCategory.Q.map_isZero hK)
  | succ m ih =>
    have hS := topTerm_shortExact K b
    let K' : CochainComplex 𝒜 ℤ := cokernel (topTerm K b)
    have hS' (i : ℤ) := hS.map_of_exact (HomologicalComplex.eval 𝒜 (ComplexShape.up ℤ) i)
    have hb : IsZero (K'.X b) := by
      have h₁ := isIso_topTerm_f K b
      have h₂ : Epi ((cokernel.π (topTerm K b)).f b) := (hS' b).epi_g
      have h₃ : (topTerm K b).f b ≫ (cokernel.π (topTerm K b)).f b = 0 :=
        (((ShortComplex.mk (topTerm K b) (cokernel.π (topTerm K b))
          (cokernel.condition _)).map (HomologicalComplex.eval 𝒜 (ComplexShape.up ℤ) b))).zero
      have h₄ : (cokernel.π (topTerm K b)).f b = 0 := by
        rw [← cancel_epi ((topTerm K b).f b), h₃, comp_zero]
      rw [IsZero.iff_id_eq_zero]
      change 𝟙 ((cokernel (topTerm K b)).X b) = 0
      rw [← cancel_epi ((cokernel.π (topTerm K b)).f b), h₄, zero_comp, zero_comp]
    have hi (i : ℤ) (hi : i ≠ b) : IsIso ((cokernel.π (topTerm K b)).f i) := by
      have h₂ : Epi ((cokernel.π (topTerm K b)).f i) := (hS' i).epi_g
      have h₄ : Mono ((cokernel.π (topTerm K b)).f i) :=
        (hS' i).exact.mono_g
          ((HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) b (K.X b) i hi).eq_of_src
            _ _)
      exact isIso_of_mono_of_epi _
    have hterm (i : ℤ) : P ((DerivedCategory.singleFunctor 𝒜 0).obj (K'.X i)) := by
      by_cases h' : i = b
      · subst h'
        exact P.prop_of_isZero ((DerivedCategory.singleFunctor 𝒜 0).map_isZero hb)
      · have := hi i h'
        exact P.prop_of_iso ((DerivedCategory.singleFunctor 𝒜 0).mapIso
          (asIso ((cokernel.π (topTerm K b)).f i))) (h i)
    have hzero (i : ℤ) (h' : IsZero (K.X i)) : IsZero (K'.X i) := by
      have h₂ : Epi ((cokernel.π (topTerm K b)).f i) := (hS' i).epi_g
      rw [IsZero.iff_id_eq_zero]
      change 𝟙 ((cokernel (topTerm K b)).X i) = 0
      rw [← cancel_epi ((cokernel.π (topTerm K b)).f i)]
      exact h'.eq_of_src _ _
    have : K'.IsStrictlyGE a := by
      rw [CochainComplex.isStrictlyGE_iff]
      exact fun i h' ↦ hzero i (K.isZero_of_isStrictlyGE a i h')
    have : K'.IsStrictlyLE (b - 1) := by
      rw [CochainComplex.isStrictlyLE_iff]
      intro i h'
      by_cases hib : i = b
      · exact hib ▸ hb
      · exact hzero i (K.isZero_of_isStrictlyLE b i (by lia))
    have h₃ : P (DerivedCategory.Q.obj K') := ih K' (b - 1) hterm (by lia)
    have h₁ : P (DerivedCategory.Q.obj
        ((HomologicalComplex.single 𝒜 (ComplexShape.up ℤ) b).obj (K.X b))) :=
      P.prop_of_iso (((DerivedCategory.singleFunctors 𝒜).shiftIso (-b) b 0 (by lia)).app (K.X b))
        (P.le_shift (-b) _ (h b))
    exact P.ext_of_isTriangulatedClosed₂ _ (DerivedCategory.triangleOfSES_distinguished hS) h₁ h₃

end Bounded

end MathlibExt.CategoryTheory.Triangulated
