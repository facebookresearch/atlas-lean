/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits

/-!
# Inner horn attachments in a standard simplex

If the missing faces come in pairs differing by one fixed vertex, and each
straddles that vertex, the pairs can be attached in increasing dimension.
-/

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace SSet.stdSimplex

variable {n : ℕ} {A B : (Δ[n] : SSet.{u}).Subcomplex}

/-- A face of the standard simplex lies in a binary union of subcomplexes
if and only if it lies in one of the two terms. -/
public lemma face_le_sup_iff (S : Finset (Fin (n + 1))) :
    face S ≤ A ⊔ B ↔ face S ≤ A ∨ face S ≤ B := by
  cases hd : S.card with
  | zero => simp [Finset.card_eq_zero.mp hd]
  | succ d =>
    rw [face_eq_ofSimplex S d (S.orderIsoOfFin hd)]
    simp only [Subcomplex.ofSimplex_le_iff]
    rfl

/-- A face of a standard simplex lies in the union of a nonempty family of
subcomplexes if and only if it lies in one of them. -/
public lemma face_le_iSup_iff {ι : Type*} [Nonempty ι]
    (S : Finset (Fin (n + 1))) (F : ι → (Δ[n] : SSet.{u}).Subcomplex) :
    face S ≤ ⨆ i, F i ↔ ∃ i, face S ≤ F i := by
  cases hd : S.card with
  | zero => simp [Finset.card_eq_zero.mp hd]
  | succ d =>
    rw [face_eq_ofSimplex S d (S.orderIsoOfFin hd)]
    simp only [Subcomplex.ofSimplex_le_iff, Subfunctor.iSup_obj, Set.mem_iUnion]

private lemma face_ext_le (h : ∀ S, face S ≤ A → face S ≤ B) : A ≤ B := by
  rw [SSet.N.subcomplex_le_iff]
  intro s
  let x : (Δ[n] : SSet.{u}).nonDegenerate s.dim := ⟨s.simplex, s.nonDegenerate⟩
  have := h (nonDegenerateEquiv' x).val
  rw [face_nonDegenerateEquiv'] at this
  exact this

private lemma image_facet {m : ℕ} (S : Finset (Fin (n + 1))) (e : Fin (m + 2) ≃o S)
    (j : Fin (m + 2)) :
    (face {j}ᶜ).image ((isoOfRepresentableBy (faceRepresentableBy.{u} S _ e)).hom ≫
      (face S).ι) = face (S.erase (e j).val) := by
  rw [face_singleton_compl, Subcomplex.image_ofSimplex]
  let y : Δ[n] _⦋m⦌ := objMk ((OrderHom.Subtype.val _).comp
    (e.toOrderEmbedding.toOrderHom.comp (Fin.succAboveOrderEmb j).toOrderHom))
  have hy : y ∈ (Δ[n] : SSet.{u}).nonDegenerate m := by
    rw [mem_nonDegenerate_iff_strictMono]
    exact (Subtype.strictMono_coe _).comp (e.strictMono.comp (Fin.succAboveOrderEmb j).strictMono)
  change Subcomplex.ofSimplex y = _
  rw [← face_nonDegenerateEquiv' ⟨y, hy⟩]
  congr 1
  ext k
  rw [nonDegenerateEquiv'_iff, Finset.mem_erase]
  change (∃ i, (e (j.succAbove i)).val = k) ↔ _
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨fun h => Fin.succAbove_ne j i (e.injective (Subtype.ext h)), (e _).property⟩
  · rintro ⟨hne, hk⟩
    obtain ⟨l, hl⟩ := e.surjective ⟨k, hk⟩
    have hl' : l ≠ j := by rintro rfl; exact hne (congrArg Subtype.val hl.symm)
    obtain ⟨i, rfl⟩ : l ∈ Set.range j.succAbove := by rw [Fin.range_succAbove]; exact hl'
    exact ⟨i, congrArg Subtype.val hl⟩

private lemma attach_face {m : ℕ} (S : Finset (Fin (n + 1))) (e : Fin (m + 2) ≃o S)
    (i : Fin (m + 2)) (h₀ : 0 < i) (h₁ : i < Fin.last (m + 1))
    (h : ∀ j, face (S.erase (e j).val) ≤ A ↔ j ≠ i) :
    innerAnodyneExtensions (Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ face S)) := by
  let F := face.{u} S
  let f := isoOfRepresentableBy (faceRepresentableBy.{u} S _ e)
  have hp : A.preimage (f.hom ≫ F.ι) = Λ[m + 1, i] := by
    have hj (j : Fin (m + 2)) :
        face {j}ᶜ ≤ A.preimage (f.hom ≫ F.ι) ↔ j ≠ i := by
      rw [← Subcomplex.image_le_iff, image_facet]
      exact h j
    refine le_antisymm ((subcomplex_le_horn_iff _ _).mpr ?_) ?_
    · simp [hj]
    · rw [horn_eq_iSup]
      exact iSup_le fun j => (hj _).mpr j.property
  have sq : Subcomplex.BicartSq (A ⊓ F) A F (A ⊔ F) := ⟨rfl, rfl⟩
  apply MorphismProperty.of_isPushout (Subcomplex.BicartSq.isPushout sq)
  let H := A.preimage (f.hom ≫ F.ι)
  let g : H.toSSet ⟶ (A ⊓ F).toSSet :=
    Subcomplex.lift (H.ι ≫ f.hom ≫ F.ι) (by
      rintro l _ ⟨x, rfl⟩
      exact ⟨x.property, (f.hom.app l x.val).property⟩)
  have : IsIso g := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro l
    rw [isIso_iff_bijective]
    constructor
    · intro x y he
      have hv := congrArg Subtype.val he
      exact Subtype.ext ((injective_of_mono (f.hom.app l)) (Subtype.ext hv))
    · intro x
      obtain ⟨y, hy⟩ := (surjective_of_epi (f.hom.app l)) ⟨x.val, x.property.2⟩
      have hval : y ∈ H.obj l := by
        change (f.hom.app l y).val ∈ A.obj l
        rw [hy]
        exact x.property.1
      have hv := congrArg Subtype.val hy
      exact ⟨⟨y, hval⟩, Subtype.ext hv⟩
  refine (innerAnodyneExtensions.arrow_mk_iso_iff (f := H.ι) (Arrow.isoMk (asIso g) f ?_)).mp ?_
  · rfl
  · change innerAnodyneExtensions (A.preimage (f.hom ≫ F.ι)).ι
    rw [hp]
    exact innerAnodyneExtensions.horn_ι h₀ h₁

private lemma attach_pair (k : Fin (n + 1)) (S : Finset (Fin (n + 1))) (hk : k ∉ S)
    (lo : ∃ j ∈ S, j < k) (hi : ∃ j ∈ S, k < j)
    (hs : ¬ face S ≤ A) (h : ∀ j ∈ S, face ((insert k S).erase j) ≤ A) :
    innerAnodyneExtensions (Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ face (insert k S))) := by
  obtain ⟨l, hl, hlk⟩ := lo
  obtain ⟨r, hr, hkr⟩ := hi
  let T := insert k S
  obtain ⟨m, hm⟩ : ∃ m, T.card = m + 2 := by
    have hd : 0 < S.card := Finset.card_pos.mpr ⟨l, hl⟩
    exact ⟨S.card - 1, by rw [show T = _ from rfl, Finset.card_insert_of_notMem hk]; omega⟩
  let e := T.orderIsoOfFin hm
  let i := e.symm ⟨k, Finset.mem_insert_self _ _⟩
  have he : (e i).val = k := congrArg Subtype.val (e.apply_symm_apply _)
  apply attach_face T e i
  · let j := e.symm ⟨l, Finset.mem_insert_of_mem hl⟩
    have hj : (e j).val = l := congrArg Subtype.val (e.apply_symm_apply _)
    exact lt_of_le_of_lt (Fin.zero_le j) (e.lt_iff_lt.mp (show (e j).val < (e i).val by
      rw [hj, he]; exact hlk))
  · let j := e.symm ⟨r, Finset.mem_insert_of_mem hr⟩
    have hj : (e j).val = r := congrArg Subtype.val (e.apply_symm_apply _)
    exact lt_of_lt_of_le (e.lt_iff_lt.mp (show (e i).val < (e j).val by
      rw [hj, he]; exact hkr)) (Fin.le_last j)
  · intro j
    by_cases hji : j = i
    · subst j
      simp [he, T, hk, hs]
    · refine iff_of_true (h _ ?_) hji
      exact (Finset.mem_insert.mp (e j).property).resolve_left
        (fun heq => hji (e.injective (Subtype.ext (heq.trans he.symm))))

/-- For subcomplexes of a standard simplex of any dimension, suppose every
face in the larger subcomplex outside the smaller one has vertices on both
sides of a fixed vertex. If inserting or removing that vertex keeps the
face in the difference, the inclusion is inner anodyne. -/
public theorem innerAnodyneExtensions_of_face_pairs (h : A ≤ B) (k : Fin (n + 1))
    (pair : ∀ S : Finset (Fin (n + 1)), face S ≤ B → ¬ face S ≤ A →
      (∃ i ∈ S, i < k) ∧ (∃ j ∈ S, k < j) ∧ face (insert k S) ≤ B ∧ ¬ face (S.erase k) ≤ A) :
    innerAnodyneExtensions (Subcomplex.homOfLE h) := by
  classical
  let missing (C : (Δ[n] : SSet.{u}).Subcomplex) :=
    Finset.univ.filter fun S : Finset (Fin (n + 1)) => face S ≤ B ∧ ¬ face S ≤ C
  have mem (C : (Δ[n] : SSet.{u}).Subcomplex) (S : Finset (Fin (n + 1))) :
      S ∈ missing C ↔ face S ≤ B ∧ ¬ face S ≤ C := by simp [missing]
  induction A using WellFounded.induction (measure (fun C => (missing C).card)).wf with
  | h A ih =>
    by_cases hem : (missing A).Nonempty
    · obtain ⟨S, hs, hmin⟩ := Finset.exists_min_image _ Finset.card hem
      obtain ⟨hsB, hsA⟩ := (mem _ _).mp hs
      obtain ⟨lo, hi, hT, herase⟩ := pair S hsB hsA
      have hk : k ∉ S := by
        intro hk
        exact (Finset.card_erase_lt_of_mem hk).not_ge (hmin _ ((mem _ _).mpr
          ⟨((face_le_face_iff _ _).mpr (Finset.erase_subset _ _)).trans hsB, herase⟩))
      let T := insert k S
      have sub (j) (hj : j ∈ S) : face (T.erase j) ≤ A := by
        by_contra hn
        have htB := ((face_le_face_iff _ _).mpr (Finset.erase_subset j T)).trans hT
        have hsmall := (pair _ htB hn).2.2.2
        rw [Finset.erase_right_comm, show T.erase k = S by simp [T, hk]] at hsmall
        exact (Finset.card_erase_lt_of_mem hj).not_ge (hmin _ ((mem _ _).mpr
          ⟨((face_le_face_iff _ _).mpr (Finset.erase_subset _ _)).trans hsB, hsmall⟩))
      have hstep := attach_pair k S hk lo hi hsA sub
      have hrec : (missing (A ⊔ face T)).card < (missing A).card := by
        apply Finset.card_lt_card
        have hsub : missing (A ⊔ face T) ⊆ missing A := by
          simp only [Finset.subset_iff, mem, face_le_sup_iff]
          tauto
        refine (Finset.ssubset_iff_of_subset hsub).mpr ⟨S, hs, ?_⟩
        simp only [mem, face_le_sup_iff, face_le_face_iff]
        exact fun h => h.2 (Or.inr (Finset.subset_insert _ _))
      have step := ih (A ⊔ face T) hrec (sup_le h hT) (by
        intro R hr hnr
        rw [face_le_sup_iff, not_or, face_le_face_iff] at hnr
        obtain ⟨hl, hu, hb, ha⟩ := pair R hr hnr.1
        refine ⟨hl, hu, hb, ?_⟩
        rw [face_le_sup_iff, not_or, face_le_face_iff]
        refine ⟨ha, fun he => hnr.2 ?_⟩
        intro j hj
        by_cases hjk : j = k
        · simp [T, hjk]
        · exact he (Finset.mem_erase.mpr ⟨hjk, hj⟩))
      simpa only [Subcomplex.homOfLE_comp] using
        innerAnodyneExtensions.comp_mem _ _ hstep step
    · have hBA : B ≤ A :=
        face_ext_le fun S hs => by_contra fun hn => hem ⟨S, (mem _ _).mpr ⟨hs, hn⟩⟩
      obtain rfl := le_antisymm h hBA
      rw [Subcomplex.homOfLE_refl]
      exact innerAnodyneExtensions.of_isIso _

end SSet.stdSimplex
