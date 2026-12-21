/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Sperner parity from simplex incidences

The ambient simplex is indexed by a finite set of colors. Subdivision faces are vertex sets in
an abstract simplicial complex. The carrier of a vertex records the ambient face containing
it. Restricting to a smaller ambient face means retaining precisely the faces supported there.

Source: A. R. Karlin and Y. Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
§5.4, Remark 5.4.4, p. 108, describes facet incidence and restriction in a geometric
subdivision. Lemma 5.4.9, p. 112, gives odd parity for its fully labelled simplices. The
finite carrier version under hereditary incidence assumptions, including the empty face, is
proved here without a geometric realization.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SpernerParity

open Finset

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- **Faces of a fixed size in an ambient face.** The layer at $(F,k)$ consists of the $k$-vertex
faces whose vertex carriers all lie in $F$. The empty face is included at size zero.

Source: A. R. Karlin and Y. Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
§5.4, Remark 5.4.4, p. 108, restricts a geometric subdivision to a boundary face. The
size-indexed abstract layer defined by carriers, augmented by the empty face, is defined here. -/
noncomputable def layer (K : AbstractSimplicialComplex V) (c : V → Finset C) (F : Finset C)
    (k : ℕ) : Finset (Finset V) := by
  classical
  exact univ.filter fun t => (t = ∅ ∨ t ∈ K) ∧ t.biUnion c ⊆ F ∧ t.card = k

private theorem mem_layer {K : AbstractSimplicialComplex V} {c : V → Finset C}
    {F : Finset C} {k : ℕ} {t : Finset V} :
    t ∈ layer K c F k ↔ (t = ∅ ∨ t ∈ K) ∧ t.biUnion c ⊆ F ∧ t.card = k := by
  classical
  simp [layer]

/-- **Top cells of a restriction.** These are the inclusion-maximal faces among the vertex sets
whose carriers lie in $F$, using the augmented complex (which includes the empty face).

Source: A. R. Karlin and Y. Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
§5.4, Definition 5.4.3 and Remark 5.4.4, p. 108, describe geometric top-dimensional cells and
induced boundary subdivisions. Selecting inclusion-maximal members of the augmented
carrier-based restriction is the abstract definition used here. -/
noncomputable def topCells (K : AbstractSimplicialComplex V) (c : V → Finset C) (F : Finset C) :
    Finset (Finset V) := by
  classical
  exact univ.filter (Maximal fun t => t ∈ layer K c F t.card)

/-- **Pure restrictions with hereditary cofacet incidence.** In every ambient face $F\subseteq U$,
each restricted face extends to one with $|F|$ vertices. For $F\ne\varnothing$, count the
full-size cells containing a given codimension-one face. That count is two when the union of
its carriers is $F$, and one when the union is proper. At a singleton $F$ the empty face thus
has one cofacet: the corner has exactly one vertex in the restriction.

Source: A. R. Karlin and Y. Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
§5.4, Definition 5.4.3 and Remark 5.4.4, p. 108, concern geometric cells, their shared inner
facets, and boundary restrictions. Purity and cofacet counts for every finite carrier
restriction, including the singleton/empty-face case, are hypotheses introduced here. -/
def HasSimplexIncidence (K : AbstractSimplicialComplex V) (c : V → Finset C) (U : Finset C) :
    Prop := (∀ F ⊆ U, ∀ t : Finset V, t ∈ layer K c F t.card → ∃ u ∈ layer K c F F.card, t ⊆ u) ∧
    ∀ F ⊆ U, F.Nonempty → ∀ b ∈ layer K c F (F.card - 1),
      ((layer K c F F.card).filter (b ⊆ ·)).card = if b.biUnion c = F then 2 else 1

private theorem topCells_eq_layer {K : AbstractSimplicialComplex V} {c : V → Finset C}
    {U F : Finset C} (hinc : HasSimplexIncidence K c U) (hF : F ⊆ U) :
    topCells K c F = layer K c F F.card := by
  classical
  ext t
  simp only [topCells, mem_filter, mem_univ, true_and]
  constructor
  · intro ht
    obtain ⟨u, hu, htu⟩ := hinc.1 F hF t ht.1
    have e := (mem_layer.mp hu).2.2
    exact ht.eq_of_le (e.symm ▸ hu) htu ▸ hu
  · intro ht
    have hsize := (mem_layer.mp ht).2.2
    refine ⟨(show t ∈ layer K c F t.card by rwa [hsize]), ?_⟩
    intro u hu htu
    obtain ⟨v, hv, huv⟩ := hinc.1 F hF u hu
    have e : t = v := eq_of_subset_of_card_le (htu.trans huv)
      ((mem_layer.mp hv).2.2.trans hsize.symm).le
    exact e ▸ huv

private def omissions (ℓ : V → C) (t : Finset V) (s : Finset C) :=
  t.filter fun x => (t.erase x).image ℓ = s

-- If deleting x leaves distinct labels, which other deletions give the same image?
omit [Fintype V] in
private theorem erase_image_eq_iff (ℓ : V → C) {t : Finset V} {x y : V} (hx : x ∈ t) (hy : y ∈ t)
    (hi : Set.InjOn ℓ (t.erase x : Finset V)) :
    (t.erase y).image ℓ = (t.erase x).image ℓ ↔ ℓ y = ℓ x := by
  by_cases he : y = x
  · simp [he]
  constructor
  · intro h
    have hm : ℓ y ∈ (t.erase y).image ℓ := h ▸ mem_image_of_mem ℓ (mem_erase.mpr ⟨he, hy⟩)
    obtain ⟨v, hv, hvy⟩ := mem_image.mp hm
    by_cases e : v = x
    · exact e ▸ hvy.symm
    · exact False.elim ((mem_erase.mp hv).1
        (hi (mem_erase.mpr ⟨e, (mem_erase.mp hv).2⟩) (mem_erase.mpr ⟨he, hy⟩) hvy))
  · intro h
    ext k
    simp only [mem_image, mem_erase]
    grind

omit [Fintype V] in
private theorem local_parity (ℓ : V → C) (t : Finset V) (s : Finset C) {a : C} (ha : a ∉ s)
    (ht : t.card = s.card + 1) (hr : t.image ℓ ⊆ insert a s) :
    ((omissions ℓ t s).card : ZMod 2) = if t.image ℓ = insert a s then 1 else 0 := by
  classical
  by_cases hdoor : (omissions ℓ t s).Nonempty
  · obtain ⟨x, hx⟩ := hdoor
    obtain ⟨hxt, hxs⟩ := mem_filter.mp hx
    have hi : Set.InjOn ℓ ↑(t.erase x) := card_image_iff.mp (by
      rw [hxs, card_erase_of_mem hxt, ht]; omega)
    have hsplit : t.image ℓ = insert (ℓ x) s := by
      rw [← hxs, ← image_insert, insert_erase hxt]
    have hcount : omissions ℓ t s = insert x ((t.erase x).filter fun y => ℓ y = ℓ x) := by
      ext y
      by_cases e : y = x
      · subst y; simp [omissions, hxt, hxs]
      by_cases hy : y ∈ t
      · simp [omissions, hy, e, ← hxs, erase_image_eq_iff ℓ hxt hy hi]
      · simp [omissions, hy, e]
    rw [hcount, card_insert_of_notMem (by simp)]
    by_cases hxa : ℓ x = a
    · have hn : ((t.erase x).filter fun y => ℓ y = ℓ x) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro y hy e
        exact ha (hxa ▸ e ▸ hxs ▸ mem_image_of_mem ℓ hy)
      rw [hn]
      simp [hsplit, hxa]
    · have hxin : ℓ x ∈ s := (mem_insert.mp (hr (mem_image_of_mem ℓ hxt))).resolve_left hxa
      obtain ⟨v, hv, he⟩ := mem_image.mp (hxs ▸ hxin : ℓ x ∈ (t.erase x).image ℓ)
      have hone : ((t.erase x).filter fun y => ℓ y = ℓ x) = {v} := by
        ext y
        simp only [mem_filter, mem_singleton]
        exact ⟨fun h => hi h.1 hv (h.2.trans he.symm), fun e => e ▸ ⟨hv, he⟩⟩
      have hn : t.image ℓ ≠ insert a s := by rw [hsplit, insert_eq_of_mem hxin]; grind
      rw [hone, ite_eq_right hn, card_singleton]
      decide
  · have hn : t.image ℓ ≠ insert a s := by
      intro h
      obtain ⟨x, hx, e⟩ := mem_image.mp (h ▸ mem_insert_self a s : a ∈ t.image ℓ)
      have hi : Set.InjOn ℓ ↑t := card_image_iff.mp (by rw [h, card_insert_of_notMem ha, ht])
      apply hdoor
      refine ⟨x, mem_filter.mpr ⟨hx, ?_⟩⟩
      ext b
      constructor
      · rintro hb
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
        exact (mem_insert.mp (hr (mem_image_of_mem ℓ (mem_erase.mp hy).2))).resolve_left
          fun he => (mem_erase.mp hy).1 (hi (mem_erase.mp hy).2 hx (he.trans e.symm))
      · intro hb
        obtain ⟨y, hy, he⟩ := mem_image.mp (h ▸ mem_insert_of_mem hb : b ∈ t.image ℓ)
        exact mem_image.mpr ⟨y, mem_erase.mpr ⟨fun ey => ha (e ▸ ey ▸ he ▸ hb), hy⟩, he⟩
    simp [not_nonempty_iff_eq_empty.mp hdoor, hn]

omit [Fintype V] [DecidableEq V] in
private theorem labels_subset (ℓ : V → C) (c : V → Finset C) (hc : ∀ v, ℓ v ∈ c v)
    (t : Finset V) : t.image ℓ ⊆ t.biUnion c := by
  intro k hk
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hk
  exact mem_biUnion.mpr ⟨v, hv, hc v⟩

private theorem facet_count (K : AbstractSimplicialComplex V) (c : V → Finset C) (ℓ : V → C)
    {F s : Finset C} {t : Finset V} (ht : t ∈ layer K c F (s.card + 1)) :
    (((layer K c F s.card).filter (fun b => b.image ℓ = s)).filter (· ⊆ t)).card =
      (omissions ℓ t s).card := by
  classical
  obtain ⟨hK, hC, hsize⟩ := mem_layer.mp ht
  have he : (((layer K c F s.card).filter (fun b => b.image ℓ = s)).filter (· ⊆ t)) =
      (omissions ℓ t s).image t.erase := by
    ext b
    simp only [mem_filter, mem_image, mem_layer, omissions]
    constructor
    · rintro ⟨⟨⟨_, _, hb⟩, hℓ⟩, hbt⟩
      obtain ⟨x, hx, ex⟩ := exists_eq_insert_iff.mpr ⟨hbt, by omega⟩
      subst t
      exact ⟨x, ⟨mem_insert_self .., by rwa [erase_insert hx]⟩, erase_insert hx⟩
    · rintro ⟨x, ⟨hx, hℓ⟩, rfl⟩
      refine ⟨⟨⟨?_, ?_, by rw [card_erase_of_mem hx, hsize]; omega⟩, hℓ⟩, erase_subset ..⟩
      · rcases (t.erase x).eq_empty_or_nonempty with he | hne
        · exact Or.inl he
        · exact Or.inr ((K.isRelLowerSet_faces (hK.resolve_left (ne_empty_of_mem hx))).2
            (erase_subset ..) hne)
      · exact biUnion_subset.mpr fun y hy => (biUnion_subset.mp hC) _ (mem_erase.mp hy).2
  rw [he, card_image_of_injOn]
  exact t.erase_injOn.mono (filter_subset ..)

/-- **A Sperner labelling has an odd number of fully labelled top cells.** Take a finite abstract
complex restricted to an ambient color set $U$. Suppose its restrictions to faces are pure,
with the boundary/interior cofacet counts above, and every assigned label belongs to the
vertex's carrier. Among the inclusion-maximal cells on $U$, an odd number use all its colors.

Source: A. R. Karlin and Y. Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
§5.4, Lemma 5.4.9, p. 112, gives odd parity for Sperner-labelled geometric subdivisions of an
$n$-simplex. Here parity is proved for maximal cells of a finite abstract complex under
hereditary cofacet and purity assumptions, also allowing an empty ambient color set. -/
theorem odd_fully_labelled (K : AbstractSimplicialComplex V) (c : V → Finset C) (U : Finset C)
    (hinc : HasSimplexIncidence K c U) (ℓ : V → C) (hc : ∀ v, ℓ v ∈ c v) :
    Odd (((topCells K c U).filter fun t => t.image ℓ = U).card) := by
  classical
  have ht' := topCells_eq_layer hinc (F := U) Subset.rfl
  rw [ht']
  suffices h : ∀ F ⊆ U,
      (((layer K c F F.card).filter fun t => t.image ℓ = F).card : ZMod 2) = 1 by
    exact ZMod.natCast_eq_one_iff_odd.mp (h U Subset.rfl)
  intro F
  induction F using Finset.induction_on with
  | empty =>
    intro _
    have he : layer K c ∅ 0 = {∅} := by
      ext t
      by_cases h : t = ∅ <;> simp [mem_layer, card_eq_zero, h]
    simp only [card_empty, he, filter_singleton, image_empty, ite_true, card_singleton,
      Nat.cast_one]
  | @insert a s ha ih =>
    intro hU
    let F := insert a s
    let A := layer K c F F.card
    let B := (layer K c F s.card).filter fun b => b.image ℓ = s
    have hcard : F.card = s.card + 1 := card_insert_of_notMem ha
    have hs := ih ((subset_insert ..).trans hU)
    have htop (t) (ht : t ∈ A) : (((B.filter (· ⊆ t)).card : ℕ) : ZMod 2) =
        if t.image ℓ = F then 1 else 0 := by
      have ht' : t ∈ layer K c F (s.card + 1) := hcard ▸ ht
      rw [show (B.filter (· ⊆ t)).card = _ from facet_count K c ℓ ht']
      exact local_parity ℓ t s ha (mem_layer.mp ht').2.2
        ((labels_subset ℓ c hc t).trans (mem_layer.mp ht').2.1)
    have hbot (b) (hb : b ∈ B) : (((A.filter (b ⊆ ·)).card : ℕ) : ZMod 2) =
        if b.biUnion c ⊆ s then 1 else 0 := by
      obtain ⟨hbl, hbell⟩ := mem_filter.mp hb
      have hcF := (mem_layer.mp hbl).2.1
      have hsb : s ⊆ b.biUnion c := hbell ▸ labels_subset ℓ c hc b
      have h := hinc.2 F hU (insert_nonempty ..) b (by simpa [hcard] using hbl)
      change (((layer K c F F.card).filter _).card : ZMod 2) = _
      rw [h]
      by_cases hbs : b.biUnion c ⊆ s
      · have hn : b.biUnion c ≠ F := fun e => ha (hbs (e ▸ mem_insert_self a s))
        simp [hn, hbs]
      · have he : b.biUnion c = F := Subset.antisymm hcF (insert_subset (by
          by_contra hn
          apply hbs
          intro k hk
          exact (mem_insert.mp (hcF hk)).resolve_left (fun e => hn (e ▸ hk))) hsb)
        rw [ite_eq_left he, ite_eq_right hbs]
        decide
    have hrestrict : B.filter (fun b => b.biUnion c ⊆ s) =
        (layer K c s s.card).filter (fun b => b.image ℓ = s) := by
      ext b
      simp only [B, mem_filter, mem_layer]
      exact ⟨fun h => ⟨⟨h.1.1.1, h.2, h.1.1.2.2⟩, h.1.2⟩,
        fun h => ⟨⟨⟨h.1.1, h.1.2.1.trans (subset_insert ..), h.1.2.2⟩, h.2⟩, h.1.2.1⟩⟩
    calc
      _ = ∑ t ∈ A, (if t.image ℓ = F then 1 else 0 : ZMod 2) := (sum_boole ..).symm
      _ = ∑ t ∈ A, ∑ b ∈ B, (if b ⊆ t then 1 else 0 : ZMod 2) := by
        apply sum_congr rfl; intro t ht; rw [sum_boole, htop t ht]
      _ = ∑ b ∈ B, ∑ t ∈ A, (if b ⊆ t then 1 else 0 : ZMod 2) := sum_comm
      _ = ∑ b ∈ B, (if b.biUnion c ⊆ s then 1 else 0 : ZMod 2) := by
        apply sum_congr rfl; intro b hb; rw [sum_boole, hbot b hb]
      _ = 1 := by rw [sum_boole, hrestrict, hs]

end MathlibExt.Combinatorics.SpernerParity
