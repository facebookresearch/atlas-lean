/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.RealizationEquiv

/-!
# Realization fibrations

A realization fibration is a map of simplicial sets such that, for every simplex of the base and
every vertex of this simplex, the inclusion of the part over the vertex in the part over the simplex
realizes to a homotopy equivalence.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MorphismProperty Opposite

namespace SSet

open BasePullback

/-- The map `p : X ⟶ Y` of simplicial sets is a realization fibration: for every simplex `σ` of `Y`
and every vertex of `σ`, the inclusion of the part of `X` over the vertex in the part over `σ`
realizes to a homotopy equivalence. -/
def IsRealizationFibration {X Y : SSet.{u}} (p : X ⟶ Y) : Prop :=
  ∀ (n : ℕ) (σ : Δ[n] ⟶ Y) (i : Δ[0] ⟶ Δ[n]), RealizationEquiv (over p i σ)

variable {X Y : SSet.{u}} (p : X ⟶ Y)

/-- The map `over p i b` between pullbacks of `p` and the map `i : A ⟶ B` form a pullback square
with the projections of these pullbacks to `A` and `B`. -/
lemma isPullback_over {A B : SSet.{u}} (i : A ⟶ B) (b : B ⟶ Y) :
    IsPullback (over p i b) (pullback.snd p (i ≫ b)) (pullback.snd p b) i := by
  refine IsPullback.of_right (h₁₂ := pullback.fst p b) (h₂₂ := b) (v₁₃ := p) ?_ (by simp)
    (IsPullback.of_hasPullback p b).flip.flip
  simpa using (IsPullback.of_hasPullback p (i ≫ b))

/-- Let `a`, `b`, `π` and `g` form a pullback square of simplicial sets, with `a ≫ π = b ≫ g`. The
image of `a` is the preimage under `π` of the image of `g`. This is a corollary of
`CategoryTheory.Limits.Types.range_fst_of_isPullback`. -/
lemma range_eq_preimage {A B E U : SSet.{u}} {a : U ⟶ E} {b : U ⟶ A} {π : E ⟶ B} {g : A ⟶ B}
    (h : IsPullback a b π g) :
    Subcomplex.range a = (Subcomplex.range g).preimage π :=
  Subfunctor.ext (funext fun n => Types.range_fst_of_isPullback (h.map ((evaluation _ _).obj n)))

/-- Let `t : U ⟶ W` be a map of simplicial sets and `w : W ⟶ E` a monomorphism such that `t ≫ w` is
a monomorphism. The map `t` realizes to a homotopy equivalence if and only if the inclusion of the
image of `t ≫ w` in the image of `w` does. -/
lemma realizationEquiv_iff_homOfLE {U W E : SSet.{u}} (t : U ⟶ W) (w : W ⟶ E) (u : U ⟶ E)
    [Mono w] [Mono u] (h : t ≫ w = u) {A B : E.Subcomplex} (hA : Subcomplex.range u = A)
    (hB : Subcomplex.range w = B) (hAB : A ≤ B) :
    RealizationEquiv t ↔ RealizationEquiv (Subcomplex.homOfLE hAB) := by
  subst hA hB
  have e : t ≫ Subcomplex.toRange w = Subcomplex.toRange u ≫ Subcomplex.homOfLE hAB := by
    rw [← cancel_mono (Subcomplex.range w).ι]
    simp [h]
  constructor
  · intro ht
    exact (RealizationEquiv.of_isIso (Subcomplex.toRange u)).of_comp_left
      (e ▸ ht.comp (.of_isIso _))
  · intro ht
    exact (RealizationEquiv.of_isIso (Subcomplex.toRange w)).of_comp_right
      (e ▸ (RealizationEquiv.of_isIso _).comp ht)

/-- The composite of an isomorphism to a subcomplex with the inclusion of this subcomplex has this
subcomplex as its image. -/
lemma range_iso_ι {A E : SSet.{u}} {B : E.Subcomplex} (e : A ≅ B) :
    Subcomplex.range (e.hom ≫ B.ι) = B := by
  ext n x
  constructor
  · rintro ⟨y, rfl⟩
    exact (e.hom.app n y).2
  · intro hx
    refine ⟨e.inv.app n ⟨x, hx⟩, ?_⟩
    rw [← NatTrans.comp_app_apply, e.inv_hom_id_assoc]
    rfl

variable {p}

/-- The part over a vertex of a face is equivalent to the part over the face. -/
private lemma IsRealizationFibration.face (hp : IsRealizationFibration p) {N : ℕ} (σ : Δ[N] ⟶ Y)
    (k : Fin (N + 1)) (S : Finset (Fin (N + 1))) (hk : {k} ⊆ S) :
    RealizationEquiv (Subcomplex.homOfLE (Subcomplex.preimage_monotone (pullback.snd p σ)
      ((stdSimplex.face_le_face_iff.{u} _ _).mpr hk))) := by
  obtain ⟨m, hm⟩ : ∃ m, S.card = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero_of_mem (hk (Finset.mem_singleton_self k)))
  let eS := stdSimplex.isoOfRepresentableBy.{u}
    (stdSimplex.faceRepresentableBy S m (S.orderIsoOfFin hm))
  let ek := stdSimplex.isoOfRepresentableBy.{u}
    (stdSimplex.faceRepresentableBy {k} 0 (Finset.orderIsoOfFin {k} (Finset.card_singleton k)))
  have hle := (stdSimplex.face_le_face_iff.{u} _ _).mpr hk
  let gS : Δ[m] ⟶ Δ[N] := eS.hom ≫ (stdSimplex.face S).ι
  let gk : Δ[0] ⟶ Δ[N] := ek.hom ≫ (stdSimplex.face {k}).ι
  let t : Δ[0] ⟶ Δ[m] := ek.hom ≫ Subcomplex.homOfLE hle ≫ eS.inv
  have ht : t ≫ gS = gk := by simp [t, gS, gk]
  have P₁ := isPullback_over p gS σ
  have P₂ := (isPullback_over p t (gS ≫ σ)).paste_horiz P₁
  have : Mono (over p gS σ) :=
    of_isPullback (P := monomorphisms _) P₁.flip (inferInstanceAs (Mono gS))
  have : Mono (over p t (gS ≫ σ) ≫ over p gS σ) := by
    have h : Mono (t ≫ gS) := by rw [ht]; infer_instance
    exact of_isPullback (P := monomorphisms _) P₂.flip h
  refine (realizationEquiv_iff_homOfLE (over p t (gS ≫ σ)) (over p gS σ) _ rfl ?_ ?_ _).mp
    (hp m (gS ≫ σ) t)
  · rw [range_eq_preimage P₂, ht, range_iso_ι]
  · rw [range_eq_preimage P₁, range_iso_ι]

/-- The union of a face of `Δ[N]` and of the faces in a list, every face being given by its set of
vertices. -/
def faces {N : ℕ} (S : Finset (Fin (N + 1))) (l : List (Finset (Fin (N + 1)))) :
    (Δ[N] : SSet.{u}).Subcomplex :=
  l.foldr (fun T A => A ⊔ stdSimplex.face T) (stdSimplex.face S)

/-- Adding a face to the list takes the union with this face. -/
lemma faces_cons {N : ℕ} (S T : Finset (Fin (N + 1))) (l : List (Finset (Fin (N + 1)))) :
    faces.{u} S (T :: l) = faces S l ⊔ stdSimplex.face T := rfl

/-- The intersection of a union of faces with the face `T` is the union of their intersections with
`T`. -/
lemma faces_inf {N : ℕ} (S T : Finset (Fin (N + 1))) (l : List (Finset (Fin (N + 1)))) :
    faces.{u} S l ⊓ stdSimplex.face T = faces (S ∩ T) (l.map (· ∩ T)) := by
  induction l with
  | nil => exact stdSimplex.face_inter_face S T
  | cons U l ih =>
    have h : (faces.{u} S l ⊔ stdSimplex.face U) ⊓ stdSimplex.face T =
        (faces S l ⊓ stdSimplex.face T) ⊔ (stdSimplex.face U ⊓ stdSimplex.face T) := by
      ext m x
      exact or_and_right
    rw [faces_cons, h, ih, stdSimplex.face_inter_face]
    rfl

private lemma le_faces {N : ℕ} (k : Fin (N + 1)) (S : Finset (Fin (N + 1)))
    (l : List (Finset (Fin (N + 1)))) (hS : {k} ⊆ S) :
    stdSimplex.face.{u} {k} ≤ faces S l := by
  induction l with
  | nil => exact (stdSimplex.face_le_face_iff _ _).mpr hS
  | cons T l ih => exact ih.trans le_sup_left

/-- The part over a vertex is equivalent to the part over a union of faces containing it. -/
private lemma IsRealizationFibration.faces (hp : IsRealizationFibration p) {N : ℕ} (σ : Δ[N] ⟶ Y)
    (k : Fin (N + 1)) (n : ℕ) (S : Finset (Fin (N + 1))) (l : List (Finset (Fin (N + 1))))
    (hl : l.length = n) (hS : {k} ⊆ S) (h : ∀ T ∈ l, {k} ⊆ T) :
    RealizationEquiv (Subcomplex.homOfLE (Subcomplex.preimage_monotone (pullback.snd p σ)
      (le_faces.{u} k S l hS))) := by
  induction n generalizing S l with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp hl
    exact hp.face σ k S hS
  | succ n ih =>
    obtain _ | ⟨T, l⟩ := l
    · simp at hl
    have hT : {k} ⊆ T := h T (by simp)
    have h' : ∀ U ∈ l, {k} ⊆ U := fun U hU => h U (by simp [hU])
    have h₁ := ih S l (by simpa using hl) hS h'
    have h₂ := hp.face σ k T hT
    refine Subcomplex.realizationEquiv_sup _ _ h₁ h₂ ?_
    have h₃ := ih (S ∩ T) (l.map (· ∩ T)) (by simpa using hl) (Finset.subset_inter hS hT) (by
      intro U hU
      obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hU
      exact Finset.subset_inter (h' V hV) hT)
    convert h₃ using 3 <;> (rw [← faces_inf]; rfl)

private lemma horn_eq_faces {n : ℕ} (k : Fin (n + 2)) :
    ∃ (S : Finset (Fin (n + 2))) (l : List (Finset (Fin (n + 2)))),
      {k} ⊆ S ∧ (∀ T ∈ l, {k} ⊆ T) ∧ Λ[n + 1, k] = faces.{u} S l := by
  have hmem (S : Finset (Fin (n + 2))) (l : List (Finset (Fin (n + 2)))) (m : SimplexCategoryᵒᵖ)
      (x : (Δ[n + 1] : SSet.{u}).obj m) :
      x ∈ (faces.{u} S l).obj m ↔ ∃ T ∈ S :: l, x ∈ (stdSimplex.face.{u} T).obj m := by
    induction l with
    | nil => simp [faces]
    | cons T l ih =>
      rw [faces_cons]
      change x ∈ (faces S l).obj m ∨ x ∈ (stdSimplex.face.{u} T).obj m ↔ _
      rw [ih]
      simp only [List.mem_cons]
      constructor
      · rintro (⟨U, hU | hU, h⟩ | h)
        exacts [⟨U, .inl hU, h⟩, ⟨U, .inr (.inr hU), h⟩, ⟨T, .inr (.inl rfl), h⟩]
      · rintro ⟨U, hU | hU | hU, h⟩
        exacts [.inl ⟨U, .inl hU, h⟩, .inr (hU ▸ h), .inl ⟨U, .inr hU, h⟩]
  let L := ((Finset.univ.erase k).toList).map (fun j => ({j}ᶜ : Finset (Fin (n + 2))))
  have hL (T) : T ∈ L ↔ ∃ j, j ≠ k ∧ {j}ᶜ = T := by simp [L]
  obtain ⟨S, l, h⟩ : ∃ S l, L = S :: l := by
    apply List.exists_cons_of_ne_nil
    intro h
    obtain ⟨j, hj⟩ := exists_ne k
    have : ({j}ᶜ : Finset (Fin (n + 2))) ∈ L := (hL _).mpr ⟨j, hj, rfl⟩
    simp [h] at this
  have hk (T) (hT : T ∈ L) : {k} ⊆ T := by
    obtain ⟨j, hj, rfl⟩ := (hL T).mp hT
    simpa using hj
  refine ⟨S, l, hk S (by simp [h]), fun T hT => hk T (by simp [h, hT]), ?_⟩
  ext m x
  rw [hmem, ← h, horn_eq_iSup]
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion, hL]
  constructor
  · rintro ⟨⟨j, hj⟩, hx⟩
    exact ⟨_, ⟨j, hj, rfl⟩, hx⟩
  · rintro ⟨_, ⟨j, hj, rfl⟩, hx⟩
    exact ⟨⟨j, hj⟩, hx⟩

/-- **The horn condition.** Over a horn of a simplex of the base, a realization fibration agrees
with its part over the simplex. -/
private theorem IsRealizationFibration.horn (hp : IsRealizationFibration p) {n : ℕ}
    (σ : Δ[n + 1] ⟶ Y)
    (k : Fin (n + 2)) : RealizationEquiv (over p Λ[n + 1, k].ι σ) := by
  obtain ⟨S, l, hS, hl, h⟩ := horn_eq_faces.{u} k
  have h₁ := hp.faces σ k _ S l rfl hS hl
  have h₂ := hp.face σ k Finset.univ (Finset.subset_univ _)
  have hle : stdSimplex.face.{u} {k} ≤ Λ[n + 1, k] := h ▸ le_faces k S l hS
  have P := isPullback_over p Λ[n + 1, k].ι σ
  have : Mono (over p Λ[n + 1, k].ι σ) :=
    of_isPullback (P := monomorphisms _) P.flip (inferInstanceAs (Mono Λ[n + 1, k].ι))
  have hr : Subcomplex.range (over p Λ[n + 1, k].ι σ) =
      Λ[n + 1, k].preimage (pullback.snd p σ) := by
    rw [range_eq_preimage P]; simp
  have htop : stdSimplex.face.{u} (Finset.univ : Finset (Fin (n + 2))) = ⊤ := by
    ext; simp [stdSimplex.face]
  refine (realizationEquiv_iff_homOfLE (over p Λ[n + 1, k].ι σ) (𝟙 _) _ (Category.comp_id _) hr
    (B := (stdSimplex.face.{u} Finset.univ).preimage (pullback.snd p σ)) ?_
    (Subcomplex.preimage_monotone _ (by rw [htop]; exact le_top))).mpr ?_
  · rw [htop]; ext; simp
  · refine RealizationEquiv.of_comp_left
      (f := Subcomplex.homOfLE (Subcomplex.preimage_monotone _ hle)) ?_ h₂
    convert h₁

/-- **Changing the base along an anodyne extension.** Let `p : X ⟶ Y` be a realization fibration,
`i : A ⟶ B` an anodyne extension and `b : B ⟶ Y` a map. The map from the part of `X` over `A` to the
part over `B` has the left lifting property against the singular simplicial map of every Hurewicz
fibration. -/
theorem IsRealizationFibration.of_anodyne (hp : IsRealizationFibration p) {A B : SSet.{u}}
    {i : A ⟶ B} (hi : anodyneExtensions i) (b : B ⟶ Y) : hurewiczSing.llp (over p i b) := by
  refine llp_over_of_anodyneExtensions hi _ fun {n} σ j => ?_
  have : Mono (over p Λ[n + 1, j].ι (σ ≫ b)) :=
    of_isPullback (P := monomorphisms _) (isPullback_over p Λ[n + 1, j].ι (σ ≫ b)).flip
      (inferInstanceAs (Mono Λ[n + 1, j].ι))
  exact (hp.horn (σ ≫ b) j).llp

end SSet
