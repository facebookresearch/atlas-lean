/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import Mathlib.CategoryTheory.MorphismProperty.Factorization
public import Mathlib.CategoryTheory.RestrictedYoneda
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Yoneda

/-!
# Kan fibrations between simplicial sets of maps out of a cosimplicial object

For a functor `R` from the simplex category to a category `C`, the functor
`SSet.cosimplicialHom R` sends an object `E` to the simplicial set whose `n`-simplices are the
morphisms `R [n] ⟶ E`.

Let `W` and `F` be two classes of morphisms of `C`, the weak equivalences and the fibrations.
Suppose that `W` contains the identities and satisfies two out of three, that `F` is stable under
composition, that every morphism factors as a weak equivalence followed by a fibration, and that
every fibration has a pullback along every morphism which is again a fibration. Suppose also that
`R` sends the maps `[0] ⟶ [n]` to weak equivalences, and that `SSet.cosimplicialHom R` sends the
morphisms which are both fibrations and weak equivalences to maps with the right lifting property
against the boundary inclusions. Then `SSet.cosimplicialHom R` sends every fibration to a Kan
fibration, and every object whose map to a terminal object is a fibration to a Kan complex.

## Main definitions

* `SSet.cosimplicialHom`: the functor `E ↦ ([n] ↦ (R [n] ⟶ E))`.

## Main results

* `SSet.fibration_cosimplicialHom_map`: the images of fibrations are Kan fibrations.
* `SSet.kanComplex_cosimplicialHom_obj`: the images of fibrant objects are Kan complexes.
-/

@[expose] public section

open CategoryTheory Limits Opposite HomotopicalAlgebra
open scoped Simplicial

universe v u

namespace SSet

variable {C : Type u} [Category.{v} C]

/- For a functor `R` from the simplex category to `C`, the functor from `C` to simplicial sets
which sends an object `E` to the simplicial set with `n`-simplices the morphisms `R [n] ⟶ E`, on
which the simplicial operators act by precomposition. This is Mathlib's restricted Yoneda functor
of `R`, with values in `SSet`. -/
abbrev cosimplicialHom (R : SimplexCategory ⥤ C) : C ⥤ SSet.{v} :=
  Presheaf.restrictedYoneda R

variable {R : SimplexCategory ⥤ C}

/- The Yoneda bijection between the maps from the standard simplex on `n` to
`(cosimplicialHom R).obj E` and the morphisms `R n ⟶ E`. -/
def cosimplicialHomEquiv {n : SimplexCategory} {E : C} :
    (stdSimplex.{v}.obj n ⟶ (cosimplicialHom R).obj E) ≃ (R.obj n ⟶ E) :=
  yonedaEquiv

lemma cosimplicialHomEquiv_comp {n : SimplexCategory} {E E' : C}
    (f : stdSimplex.{v}.obj n ⟶ (cosimplicialHom R).obj E) (p : E ⟶ E') :
    cosimplicialHomEquiv (f ≫ (cosimplicialHom R).map p) = cosimplicialHomEquiv f ≫ p :=
  rfl

lemma cosimplicialHomEquiv_naturality {m n : SimplexCategory} {E : C} (a : m ⟶ n)
    (f : stdSimplex.{v}.obj n ⟶ (cosimplicialHom R).obj E) :
    cosimplicialHomEquiv (stdSimplex.map a ≫ f) = R.map a ≫ cosimplicialHomEquiv f :=
  (yonedaEquiv_naturality a f).symm

variable (R) in
instance preservesLimits_cosimplicialHom : PreservesLimitsOfSize.{0, 0} (cosimplicialHom R) :=
  comp_preservesLimits yoneda ((Functor.whiskeringLeft _ _ _).obj R.op)

variable {W F : MorphismProperty C}

variable (R F) in
/- The maps with the left lifting property against the images of all morphisms of `F`. -/
private abbrev Lifts : MorphismProperty SSet.{v} := (F.strictMap (cosimplicialHom R)).llp

private lemma lifts_iff {K L : SSet.{v}} (i : K ⟶ L) :
    Lifts R F i ↔ ∀ {E E' : C} (p : E ⟶ E'), F p → ∀ (g : K ⟶ (cosimplicialHom R).obj E)
      (g' : L ⟶ (cosimplicialHom R).obj E'), g ≫ (cosimplicialHom R).map p = i ≫ g' →
      ∃ l : L ⟶ (cosimplicialHom R).obj E, i ≫ l = g ∧ l ≫ (cosimplicialHom R).map p = g' := by
  refine ⟨fun h E E' p hp g g' w ↦ ?_, fun h ↦ ?_⟩
  · have := h _ (MorphismProperty.map_mem_strictMap F (cosimplicialHom R) p hp)
    have sq : CommSq g i ((cosimplicialHom R).map p) g' := ⟨w⟩
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  · rintro _ _ _ ⟨hp⟩
    refine ⟨fun {g g'} sq ↦ ?_⟩
    obtain ⟨l, hl, hl'⟩ := h _ hp g g' sq.w
    exact ⟨⟨⟨l, hl, hl'⟩⟩⟩

private lemma exists_lift_of_mono
    (hlift : ∀ {E E' : C} (p : E ⟶ E'), F p → W p → ∀ n : ℕ,
      HasLiftingProperty (boundary.{v} n).ι ((cosimplicialHom R).map p))
    {E E' : C} (p : E ⟶ E') (hp : F p) (hp' : W p)
    {K L : SSet.{v}} (i : K ⟶ L) [Mono i] (g : K ⟶ (cosimplicialHom R).obj E)
    (g' : L ⟶ (cosimplicialHom R).obj E') (w : g ≫ (cosimplicialHom R).map p = i ≫ g') :
    ∃ l : L ⟶ (cosimplicialHom R).obj E, i ≫ l = g ∧ l ≫ (cosimplicialHom R).map p = g' := by
  have : (MorphismProperty.monomorphisms SSet.{v}).rlp ((cosimplicialHom R).map p) := by
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact hlift p hp hp' n
  have := this _ (MorphismProperty.monomorphisms.infer_property i)
  have sq : CommSq g i ((cosimplicialHom R).map p) g' := ⟨w⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

section

variable [W.HasTwoOutOfThreeProperty] [F.IsStableUnderComposition] [W.HasFactorization F]
  (hpull : ∀ {E E' B : C} (p : E ⟶ E') (g : B ⟶ E'), F p →
    ∃ (Q : C) (fst : Q ⟶ E) (snd : Q ⟶ B), IsPullback fst snd p g ∧ F snd)
  (hlift : ∀ {E E' : C} (p : E ⟶ E'), F p → W p → ∀ n : ℕ,
    HasLiftingProperty (boundary.{v} n).ι ((cosimplicialHom R).map p))

include hpull hlift in
/- If `i` and `i ≫ j` have the lifting property and `j` is a monomorphism, so has `j`. -/
private lemma lifts_of_comp [W.ContainsIdentities] {K L M : SSet.{v}} (i : K ⟶ L) (j : L ⟶ M)
    [Mono j] (hi : Lifts R F i) (hij : Lifts R F (i ≫ j)) : Lifts R F j := by
  rw [lifts_iff] at hi hij ⊢
  intro E E' p hp g g' w
  obtain ⟨h, hh, hh'⟩ := hij p hp (i ≫ g) g' (by simp [w])
  obtain ⟨Q, fst, snd, hQ, hsnd⟩ := hpull p p hp
  let e := MorphismProperty.factorizationData W F (hQ.lift (𝟙 E) (𝟙 E) rfl)
  have he : e.i ≫ e.p ≫ snd = 𝟙 E := by simp
  have hπ : W (e.p ≫ snd) := W.of_precomp e.i _ e.hi (by rw [he]; exact W.id_mem _)
  have hQ' := hQ.map (cosimplicialHom R)
  obtain ⟨m, hm₁, hm₂⟩ : ∃ m : L ⟶ (cosimplicialHom R).obj Q,
      m ≫ (cosimplicialHom R).map fst = g ∧ m ≫ (cosimplicialHom R).map snd = j ≫ h :=
    ⟨hQ'.lift g (j ≫ h) (by simp [w, hh']), hQ'.lift_fst _ _ _, hQ'.lift_snd _ _ _⟩
  obtain ⟨H, -, hH⟩ := hi e.p e.hp (i ≫ g ≫ (cosimplicialHom R).map e.i) m (by
    apply hQ'.hom_ext
    · simp only [Category.assoc, hm₁, ← Functor.map_comp, e.fac_assoc, hQ.lift_fst,
        CategoryTheory.Functor.map_id, Category.comp_id]
    · simp only [Category.assoc] at hh
      simp only [Category.assoc, hm₂, ← Functor.map_comp, e.fac_assoc, hQ.lift_snd,
        CategoryTheory.Functor.map_id, Category.comp_id, hh])
  obtain ⟨l, hl, hl'⟩ := exists_lift_of_mono hlift (e.p ≫ snd) (F.comp_mem _ _ e.hp hsnd) hπ j
    H h (by rw [Functor.map_comp, reassoc_of% hH, hm₂])
  refine ⟨l ≫ (cosimplicialHom R).map (e.p ≫ fst), ?_, ?_⟩
  · rw [reassoc_of% hl, Functor.map_comp, reassoc_of% hH, hm₁]
  · rw [Category.assoc, ← Functor.map_comp, Category.assoc, hQ.w, ← Category.assoc,
      Functor.map_comp, reassoc_of% hl', hh']

variable (hR : ∀ {n : SimplexCategory} (v : ⦋0⦌ ⟶ n), W (R.map v))

include hpull hlift hR in
/- The vertices of the standard simplices have the lifting property. -/
private lemma lifts_stdSimplex_map {n : SimplexCategory} (v : ⦋0⦌ ⟶ n) :
    Lifts R F (stdSimplex.{v}.map v) := by
  rw [lifts_iff]
  intro E E' p hp e b w
  obtain ⟨e, rfl⟩ := cosimplicialHomEquiv.symm.surjective e
  obtain ⟨b, rfl⟩ := cosimplicialHomEquiv.symm.surjective b
  replace w : e ≫ p = R.map v ≫ b := by
    have := congrArg cosimplicialHomEquiv w
    rwa [cosimplicialHomEquiv_comp, cosimplicialHomEquiv_naturality, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply] at this
  obtain ⟨Q, fst, snd, hQ, hsnd⟩ := hpull p b hp
  let f := MorphismProperty.factorizationData W F (hQ.lift e (R.map v) w)
  have hf : f.i ≫ f.p ≫ snd = R.map v := by simp
  have : Mono (stdSimplex.{v}.map v) := stdSimplex.isTerminalObj₀.mono_from _
  obtain ⟨l, hl, hl'⟩ := exists_lift_of_mono hlift (f.p ≫ snd) (F.comp_mem _ _ f.hp hsnd)
    (W.of_precomp f.i _ f.hi (by rw [hf]; exact hR v)) (stdSimplex.{v}.map v)
    (cosimplicialHomEquiv.symm f.i) (cosimplicialHomEquiv.symm (𝟙 _)) (by
      apply cosimplicialHomEquiv.injective
      rw [cosimplicialHomEquiv_comp, cosimplicialHomEquiv_naturality, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, hf, Category.comp_id])
  refine ⟨l ≫ (cosimplicialHom R).map (f.p ≫ fst), ?_, ?_⟩
  · rw [reassoc_of% hl]
    apply cosimplicialHomEquiv.injective
    rw [cosimplicialHomEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, f.fac_assoc,
      hQ.lift_fst]
  · rw [Category.assoc, ← Functor.map_comp, Category.assoc, hQ.w, ← Category.assoc,
      Functor.map_comp, reassoc_of% hl']
    apply cosimplicialHomEquiv.injective
    rw [cosimplicialHomEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      Category.id_comp]

include hpull hlift hR in
private lemma lifts_homOfLE_face {n : ℕ} {i : Fin (n + 1)} {S : Finset (Fin (n + 1))}
    (h : stdSimplex.face.{v} {i} ≤ stdSimplex.face S) :
    Lifts R F (Subcomplex.homOfLE h) := by
  have hi : i ∈ S := by simpa using (stdSimplex.face_le_face_iff _ _).1 h
  obtain ⟨m, hm⟩ : ∃ m, S.card = m + 1 :=
    Nat.exists_eq_add_one.2 (Finset.card_pos.2 ⟨i, hi⟩)
  let e := stdSimplex.isoOfRepresentableBy.{v}
    (stdSimplex.faceRepresentableBy S m (S.orderIsoOfFin hm))
  have := lifts_stdSimplex_map hpull hlift hR
    (stdSimplex.{v}.preimage ((stdSimplex.faceSingletonIso i).hom ≫ Subcomplex.homOfLE h ≫ e.inv))
  rwa [Functor.map_preimage, (Lifts R F).cancel_left_of_respectsIso,
    (Lifts R F).cancel_right_of_respectsIso] at this

variable [W.ContainsIdentities]

include hpull hlift hR in
/- The inclusion of a vertex in a finite nonempty union of faces that contain it has the lifting
property. -/
private lemma lifts_homOfLE_iSup_face {n : ℕ} {i : Fin (n + 1)} {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) (f : ι → Finset (Fin (n + 1))) (hf : ∀ j ∈ s, i ∈ f j)
    (h : stdSimplex.face.{v} {i} ≤ ⨆ j ∈ s, stdSimplex.face (f j)) :
    Lifts R F (Subcomplex.homOfLE h) := by
  induction hs using Finset.Nonempty.cons_induction generalizing f with
  | singleton a =>
    have ha : stdSimplex.face.{v} {i} ≤ stdSimplex.face (f a) := by simpa using h
    have := lifts_homOfLE_face hpull hlift hR ha
    convert this using 2 <;> simp
  | cons a s has hs ih =>
    have hfa : i ∈ f a := hf a (by simp)
    have hfs : ∀ j ∈ s, i ∈ f j := fun j hj ↦ hf j (by simp [hj])
    have hle (g : ι → Finset (Fin (n + 1))) (hg : ∀ j ∈ s, i ∈ g j) :
        stdSimplex.face.{v} {i} ≤ ⨆ j ∈ s, stdSimplex.face (g j) := by
      obtain ⟨j, hj⟩ := hs
      exact le_trans ((stdSimplex.face_le_face_iff _ _).2 (by simpa using hg j hj))
        (le_iSup₂_of_le j hj le_rfl)
    have sq : Subcomplex.BicartSq (⨆ j ∈ s, stdSimplex.face.{v} (f a ∩ f j))
        (stdSimplex.face (f a)) (⨆ j ∈ s, stdSimplex.face (f j))
        (⨆ j ∈ Finset.cons a s has, stdSimplex.face (f j)) :=
      { sup_eq := by simp [iSup_or, iSup_sup_eq]
        inf_eq := by
          ext
          simp [← stdSimplex.face_inter_face] }
    have h₁ := hle (fun j ↦ f a ∩ f j) (fun j hj ↦ by simp [hfa, hfs j hj])
    have h₂ := hle f hfs
    have hpo := (Lifts R F).of_isPushout sq.isPushout.flip
      (lifts_of_comp hpull hlift (Subcomplex.homOfLE h₁) (Subcomplex.homOfLE sq.le₁₂)
        (ih _ (fun j hj ↦ by simp [hfa, hfs j hj]) h₁)
        (lifts_homOfLE_face hpull hlift hR (h₁.trans sq.le₁₂)))
    exact (Lifts R F).comp_mem _ _ (ih f hfs h₂) hpo

include hpull hlift hR in
private lemma lifts_horn_ι (n : ℕ) (i : Fin (n + 2)) : Lifts R F (horn.{v} (n + 1) i).ι := by
  have hh : horn.{v} (n + 1) i = ⨆ j ∈ Finset.univ.filter (· ≠ i), stdSimplex.face {j}ᶜ := by
    rw [horn_eq_iSup, iSup_subtype]
    simp
  have h : stdSimplex.face.{v} {i} ≤ ⨆ j ∈ Finset.univ.filter (· ≠ i), stdSimplex.face {j}ᶜ := by
    obtain ⟨j, hj⟩ := exists_ne i
    exact ((stdSimplex.face_le_face_iff _ _).2 (by simpa using hj)).trans
      (le_iSup₂_of_le j (by simpa using hj) le_rfl)
  have h₁ : Lifts R F (Subcomplex.homOfLE h) :=
    lifts_homOfLE_iSup_face hpull hlift hR
      (by obtain ⟨j, hj⟩ := exists_ne i; exact ⟨j, by simpa using hj⟩) _ (by simp [eq_comm]) h
  rw [← hh] at h
  refine lifts_of_comp hpull hlift (Subcomplex.homOfLE h) _ (by convert h₁) ?_
  have h₂ : stdSimplex.face.{v} {i} ≤ stdSimplex.face .univ := by simp
  have : IsIso (stdSimplex.face.{v} (Finset.univ : Finset (Fin (n + 2)))).ι := by
    rw [stdSimplex.face_univ]
    infer_instance
  exact (Lifts R F).comp_mem _ (stdSimplex.face.{v} (Finset.univ : Finset (Fin (n + 2)))).ι
    (lifts_homOfLE_face hpull hlift hR h₂) (MorphismProperty.llp_of_isIso _ _)

open modelCategoryQuillen in
include hpull hlift hR in
/- Let `W` and `F` be classes of morphisms of a category such that `W` contains the identities
and has the two-out-of-three property, `F` is stable under composition, every morphism is a
morphism of `W` followed by one of `F`, and every morphism of `F` has along every morphism a
pullback in `F`. Let `R` be a functor from the simplex category which sends every map `[0] ⟶ [n]`
into `W`, and suppose that `cosimplicialHom R` sends every morphism in both `F` and `W` to a map
with the right lifting property against the boundary inclusions `∂Δ[n] ⟶ Δ[n]`. Then
`cosimplicialHom R` sends every morphism of `F` to a Kan fibration. -/
theorem fibration_cosimplicialHom_map {E E' : C} (p : E ⟶ E') (hp : F p) :
    Fibration ((cosimplicialHom R).map p) := by
  rw [fibration_iff]
  intro _ _ _ hf
  simp only [J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  exact lifts_horn_ι hpull hlift hR n i _ (MorphismProperty.map_mem_strictMap _ _ _ hp)

open modelCategoryQuillen in
include hpull hlift hR in
/- Let `W` and `F` be classes of morphisms of a category such that `W` contains the identities
and has the two-out-of-three property, `F` is stable under composition, every morphism is a
morphism of `W` followed by one of `F`, and every morphism of `F` has along every morphism a
pullback in `F`. Let `R` be a functor from the simplex category which sends every map `[0] ⟶ [n]`
into `W`, and suppose that `cosimplicialHom R` sends every morphism in both `F` and `W` to a map
with the right lifting property against the boundary inclusions `∂Δ[n] ⟶ Δ[n]`. If the morphism
from `E` to a terminal object lies in `F`, then the simplicial set `[n] ↦ (R [n] ⟶ E)` is a Kan
complex. -/
theorem kanComplex_cosimplicialHom_obj {E Z : C} (hZ : IsTerminal Z) (p : E ⟶ Z) (hp : F p) :
    KanComplex ((cosimplicialHom R).obj E) :=
  (isFibrant_iff_of_isTerminal ((cosimplicialHom R).map p)
    (hZ.isTerminalObj (cosimplicialHom R) Z)).2
    (fibration_cosimplicialHom_map hpull hlift hR p hp)

end

end SSet
