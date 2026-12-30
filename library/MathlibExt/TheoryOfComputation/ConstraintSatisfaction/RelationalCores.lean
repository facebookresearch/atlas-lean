/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.OfFn
public import MathlibExt.TheoryOfComputation.ConstraintSatisfaction
public import MathlibExt.Combinatorics.SimpleGraph.AlgebraicGraphTheory.Homomorphisms
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Set.Function

/-!
# Cores of finite relational structures

All maps are total on natural-number codes, but injectivity and inverse laws are needed
only on the finite carrier. Induction of a relation restricts the original tuples to the
image carrier before transporting them to a new initial segment of the natural numbers.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.CSP

/-- The distinct images of the elements of a finite structure's domain. -/
def endomorphismImage (A : FinRelStruct) (e : ℕ → ℕ) : Finset ℕ :=
  (Finset.range A.2.1).image e

/-- A finite relational structure is a core when every endomorphism is bijective on its domain. -/
def IsCore (A : FinRelStruct) : Prop :=
  ∀ e : ℕ → ℕ, IsHom A A e →
    Set.BijOn e {x | x < A.2.1} {x | x < A.2.1}

/-- An automorphism is an endomorphism with a homomorphic inverse on the finite domain. -/
def IsAutomorphism (A : FinRelStruct) (e : ℕ → ℕ) : Prop :=
  IsHom A A e ∧ ∃ g : ℕ → ℕ, IsHom A A g ∧
    (∀ x, x < A.2.1 → g (e x) = x) ∧
    (∀ x, x < A.2.1 → e (g x) = x)

/-- An endomorphism has minimum image size among all endomorphisms of the structure. -/
def IsMinimumImageEndomorphism (A : FinRelStruct) (e : ℕ → ℕ) : Prop :=
  IsHom A A e ∧ ∀ f : ℕ → ℕ, IsHom A A f →
    (endomorphismImage A e).card ≤ (endomorphismImage A f).card

/-- `i` identifies `C` with the substructure of `A` induced on `e`'s finite-domain image. -/
def IsInducedImage (A C : FinRelStruct) (e i : ℕ → ℕ) : Prop :=
  StructWellFormed C ∧ C.1 = A.1 ∧
    Set.BijOn i {x | x < C.2.1} (endomorphismImage A e : Set ℕ) ∧
    ∀ s, s < C.1.length → ∀ t : List ℕ,
      t.length = C.1.getD s 0 → (∀ x ∈ t, x < C.2.1) →
      (t ∈ C.2.2.getD s [] ↔ t.map i ∈ A.2.2.getD s [])

/-- A core of `A` is a core induced on the image of a minimum-image endomorphism of `A`. -/
def HasCore (A C : FinRelStruct) : Prop :=
  StructWellFormed A ∧ IsCore C ∧
    ∃ e i : ℕ → ℕ, IsMinimumImageEndomorphism A e ∧ IsInducedImage A C e i

/-- Two finite relational structures are homomorphically equivalent if maps exist both ways. -/
def HomomorphicallyEquivalent (A B : FinRelStruct) : Prop :=
  HomExists A B ∧ HomExists B A


private abbrev dom (A : FinRelStruct) : Set ℕ := {x | x < A.2.1}

private theorem hom_compose {A B C : FinRelStruct} {f g : ℕ → ℕ}
    (hf : IsHom A B f) (hg : IsHom B C g) : IsHom A C (g ∘ f) := by
  refine ⟨fun x hx => hg.1 _ (hf.1 x hx), hf.2.1.trans hg.2.1, ?_⟩
  intro s hs t ht
  simpa only [List.map_map] using hg.2.2 s (hf.2.1 ▸ hs) _ (hf.2.2 s hs t ht)

private theorem inverse_on {S T : Set ℕ} {f : ℕ → ℕ} (h : Set.BijOn f S T) :
    ∃ g : ℕ → ℕ, Set.MapsTo g T S ∧ Set.LeftInvOn g f S ∧ Set.RightInvOn g f T :=
  ⟨Function.invFunOn f S, h.surjOn.mapsTo_invFunOn, h.injOn.leftInvOn_invFunOn,
    h.surjOn.rightInvOn_invFunOn⟩

private theorem cancel_tuple {S : Set ℕ} {f g : ℕ → ℕ} (inv : Set.LeftInvOn g f S)
    (t : List ℕ) (inside : ∀ x ∈ t, x ∈ S) : (t.map f).map g = t := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    simp only [List.map_cons, inv (inside x List.mem_cons_self),
      ih (fun y hy => inside y (List.mem_cons_of_mem _ hy))]

private theorem bij_automorphism {A : FinRelStruct} (wf : StructWellFormed A) {e : ℕ → ℕ}
    (he : IsHom A A e) : Set.BijOn e (dom A) (dom A) ↔ IsAutomorphism A e := by
  constructor
  · intro bij; obtain ⟨g, gm, left, right⟩ := inverse_on bij
    refine ⟨he, g, ⟨gm, rfl, ?_⟩, fun x hx => left hx, fun y hy => right hy⟩
    intro s hs t ht
    let R := (A.2.2.getD s []).toFinset
    have back (u) (hu : u ∈ R) : (u.map e).map g = u :=
      cancel_tuple left u (wf.2.2.2 s hs u (List.mem_toFinset.mp hu)).2
    have all : R.image (List.map e) = R := by
      apply Finset.eq_of_subset_of_card_le
      · intro u hu; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
        exact List.mem_toFinset.mpr (he.2.2 s hs v (List.mem_toFinset.mp hv))
      · apply le_of_eq; symm; apply Finset.card_image_iff.mpr
        intro u hu v hv eq
        exact (back u hu).symm.trans ((congrArg (List.map g) eq).trans (back v hv))
    have mem : t ∈ R.image (List.map e) := by
      rw [all]; exact List.mem_toFinset.mpr ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp mem
    rw [back u hu]; exact List.mem_toFinset.mp hu
  · rintro ⟨_, g, hg, left, right⟩
    exact ⟨he.1, fun x hx y hy eq => (left x hx).symm.trans ((congrArg g eq).trans (left y hy)),
      fun y hy => ⟨g y, hg.1 _ hy, right y hy⟩⟩

private theorem minimum_exists (A : FinRelStruct) : ∃ e, IsMinimumImageEndomorphism A e := by
  classical
  let P (n : ℕ) := ∃ e, IsHom A A e ∧ (endomorphismImage A e).card = n
  have ex : ∃ n, P n := ⟨_, id, ⟨fun _ h => h, rfl, fun _ _ t ht => by simpa using ht⟩, rfl⟩
  obtain ⟨e, he, n⟩ := Nat.find_spec ex
  exact ⟨e, he, fun f hf => n ▸ Nat.find_min' ex (show P _ from ⟨f, hf, rfl⟩)⟩

private theorem image_mem {A : FinRelStruct} {e : ℕ → ℕ} {x : ℕ} (hx : x < A.2.1) :
    e x ∈ endomorphismImage A e := Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr hx, rfl⟩

private theorem image_bound {A : FinRelStruct} {e : ℕ → ℕ} (hom : IsHom A A e)
    {y : ℕ} (hy : y ∈ endomorphismImage A e) : y < A.2.1 := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact hom.1 x (Finset.mem_range.mp hx)

private theorem induced_exists {A : FinRelStruct} (wf : StructWellFormed A) (e : ℕ → ℕ) :
    ∃ C i, IsInducedImage A C e i := by
  classical
  let S := endomorphismImage A e
  let en : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (by simp)).symm
  let i (x : ℕ) := if h : x < S.card then (en ⟨x, h⟩).val else 0
  have bi : Set.BijOn i {x | x < S.card} (↑S : Set ℕ) := by
    refine ⟨fun x hx => ?_, fun x hx y hy eq => ?_, fun y hy => ?_⟩
    · change x < S.card at hx
      change i x ∈ S; simpa only [i, dite_eq_left hx] using (en ⟨x, hx⟩).property
    · change x < S.card at hx; change y < S.card at hy
      have eq' : en ⟨x, hx⟩ = en ⟨y, hy⟩ :=
        Subtype.ext (by simpa only [i, dite_eq_left hx, dite_eq_left hy] using eq)
      exact congrArg Fin.val (en.injective eq')
    · let k := en.symm ⟨y, hy⟩
      exact ⟨k.val, k.isLt, by simp only [i, dite_eq_left k.isLt, k, en.apply_symm_apply]⟩
  obtain ⟨g, gm, left, right⟩ := inverse_on bi
  let restrict (ts : List (List ℕ)) :=
    (ts.filter (fun t => decide (∀ x ∈ t, x ∈ S))).map (List.map g)
  let rows := List.ofFn (fun k : Fin A.1.length => restrict (A.2.2.getD k.val []))
  let C : FinRelStruct := (A.1, S.card, rows)
  have row {s : ℕ} (hs : s < A.1.length) (t : List ℕ) : t ∈ C.2.2.getD s [] ↔
      ∃ u ∈ A.2.2.getD s [], (∀ x ∈ u, x ∈ S) ∧ u.map g = t := by
    change t ∈ rows.getD s [] ↔ _
    have get : rows.getD s [] = restrict (A.2.2.getD s []) := by
      simp [rows, List.getD_eq_getElem?_getD, hs]
    rw [get]; simp [restrict, and_assoc]
  refine ⟨C, i, ⟨wf.1, Finset.card_pos.mpr ⟨e 0, image_mem wf.2.1⟩, by simp [C, rows], ?_⟩,
    rfl, bi, ?_⟩
  · intro s hs t ht; obtain ⟨u, hu, inside, rfl⟩ := (row hs t).mp ht
    refine ⟨by simpa [C] using (wf.2.2.2 s hs u hu).1, ?_⟩
    intro v hv; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact gm (inside x hx)
  · intro s hs t _ inside; constructor
    · intro ht; obtain ⟨u, hu, sub, rfl⟩ := (row hs t).mp ht
      rw [cancel_tuple right u sub]; exact hu
    · intro ht; apply (row hs t).mpr
      refine ⟨t.map i, ht, ?_, cancel_tuple left t inside⟩
      intro x hx; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx; exact bi.1 (inside v hv)

/-- **An endomorphism factors through its encoded induced image.** The indexing map is a
homomorphism from the image structure back to the original. There is a homomorphism in
the other direction whose composite with the indexing map agrees with the endomorphism
on the original domain. Neither the endomorphism nor the indexing is assumed to be the
identity on the image; this statement does not require image minimality.

Source: Zhuk, [§1, Theorem 1.1 and the paragraph after it, p. 2](https://arxiv.org/pdf/1704.01914v11#page=2),
for mapping a finite constraint language to an endomorphism image and the minimum-range
core observation. The factorization into a renumbered induced structure is proved here. -/
public theorem inducedImage_factorization {A C : FinRelStruct} {e i : ℕ → ℕ}
    (wf : StructWellFormed A) (he : IsHom A A e) (h : IsInducedImage A C e i) :
    IsHom C A i ∧ ∃ k, IsHom A C k ∧ ∀ x < A.2.1, i (k x) = e x := by
  obtain ⟨wc, sig, bi, rows⟩ := h
  obtain ⟨g, gm, _, right⟩ := inverse_on bi
  have emb : IsHom C A i := by
    refine ⟨fun x hx => image_bound he (bi.1 hx), sig, fun s hs t ht => ?_⟩
    obtain ⟨ar, inside⟩ := wc.2.2.2 s hs t ht
    exact (rows s hs t ar inside).mp ht
  let k := g ∘ e
  have lands (x : ℕ) (hx : x < A.2.1) : k x < C.2.1 := gm (image_mem hx)
  have cancel (x : ℕ) (hx : x < A.2.1) : i (k x) = e x := right (image_mem hx)
  refine ⟨emb, k, ⟨lands, sig.symm, ?_⟩, cancel⟩
  intro s hs t ht
  obtain ⟨ar, inside⟩ := wf.2.2.2 s hs t ht
  apply (rows s (sig ▸ hs) (t.map k) (by simpa only [List.length_map, sig] using ar) ?_).mpr
  · have eq : (t.map k).map i = t.map e := by
      rw [List.map_map]; exact List.map_congr_left (fun x hx => cancel x (inside x hx))
    rw [eq]; exact he.2.2 s hs t ht
  · intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact lands x (inside x hx)

private theorem minimum_image_core {A C : FinRelStruct} {e i : ℕ → ℕ} (wf : StructWellFormed A)
    (minim : IsMinimumImageEndomorphism A e) (h : IsInducedImage A C e i) : IsCore C := by
  obtain ⟨emb, k, hk, _⟩ := inducedImage_factorization wf minim.1 h
  let R := Finset.range C.2.1
  have eq : R.image i = endomorphismImage A e := by
    ext y; constructor
    · intro hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact h.2.2.1.1 (Finset.mem_range.mp hx)
    · intro hy; obtain ⟨x, hx, rfl⟩ := h.2.2.1.2.2 hy
      exact Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr hx, rfl⟩
  have sz : (endomorphismImage A e).card = R.card := by
    rw [← eq]; apply Finset.card_image_iff.mpr
    exact fun _ hx _ hy => h.2.2.1.2.1 (Finset.mem_range.mp hx) (Finset.mem_range.mp hy)
  intro f hf
  let E := endomorphismImage C f
  have sub : endomorphismImage A (i ∘ f ∘ k) ⊆ E.image i := by
    intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨_, image_mem (hk.1 x (Finset.mem_range.mp hx)), rfl⟩
  have lower := minim.2 _ (hom_compose (hom_compose hk hf) emb)
  have bound : R.card ≤ E.card := by
    rw [← sz]; exact lower.trans ((Finset.card_le_card sub).trans Finset.card_image_le)
  have same : E = R :=
    Finset.eq_of_subset_of_card_le (fun _ hy => Finset.mem_range.mpr (image_bound hf hy)) bound
  have inj : Set.InjOn f (↑R : Set ℕ) := Finset.card_image_iff.mp (congrArg Finset.card same)
  refine ⟨hf.1, fun x hx y hy => inj (Finset.mem_range.mpr hx) (Finset.mem_range.mpr hy), ?_⟩
  intro y hy; have mem : y ∈ E := same ▸ Finset.mem_range.mpr hy
  obtain ⟨x, hx, eq⟩ := Finset.mem_image.mp mem
  exact ⟨x, Finset.mem_range.mp hx, eq⟩

/-- **Existence of cores of a finite relational structure.** For a finite well-formed
structure `A`, a bijective endomorphism is equivalently an automorphism. Minimum-image
endomorphisms exist; each of their images admits an induced structure, and every such
induced structure is a core of `A`.

The existing representation has a finite nonempty domain and a finite signature whose
arities are positive. Bijectivity and inverses concern only that domain. The definition
extends the graph core notion `SimpleGraph.HasCore` to finite relational structures.

Sources: Dmitriy Zhuk, "A Proof of the CSP Dichotomy Conjecture", FOCS (2017), Journal of
the ACM (2020), arXiv:1704.01914; Andrei Bulatov, Peter Jeavons and Andrei Krokhin,
"Classifying the Complexity of Constraints Using Finite Algebras", SIAM Journal on
Computing 34(3) (2005). -/
public theorem cores_of_finite_relational_structures
    (A : FinRelStruct) (hA : StructWellFormed A) :
    (∀ e : ℕ → ℕ, IsHom A A e →
      (Set.BijOn e {x | x < A.2.1} {x | x < A.2.1} ↔ IsAutomorphism A e)) ∧
    (∃ e : ℕ → ℕ, IsMinimumImageEndomorphism A e) ∧
    ∀ e : ℕ → ℕ, IsMinimumImageEndomorphism A e →
      (∃ (C : FinRelStruct) (i : ℕ → ℕ), IsInducedImage A C e i) ∧
      ∀ (C : FinRelStruct) (i : ℕ → ℕ), IsInducedImage A C e i →
        HasCore A C := by
  refine ⟨fun _ he => bij_automorphism hA he, minimum_exists A, fun e he => ?_⟩
  exact ⟨induced_exists hA e, fun C i hi => ⟨hA, minimum_image_core hA he hi, e, i, he, hi⟩⟩

end MetaMathlibExt.Complexity.CSP
