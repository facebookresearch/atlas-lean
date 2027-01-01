/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.GadgetBlocking
public import MathlibExt.Combinatorics.FourFiveColouring.GadgetCodegree
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Support capacity of single-conflict blocker neighbourhoods

An alternating cycle with two old edges requests a coloured graph edge in each of its two
new labels when the other label is fixed. The request cover permits degeneracies and is used
only for upper bounds. A support pin bounds these neighbourhoods even when the second colour
of a candidate remains free.
-/

@[expose] public section

namespace FourFiveColouring

namespace RequestRows

open Finset TriangleIncidence MarkedTriangleIncidence GadgetBlocking AlternatingThreats

/-- **An edge supplied by a triangle label.** The label paints $ab$ with $i$ if $a,b$ are distinct
members of its carrier and it assigns $i$ to that ordered edge.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
def paints {V C : Type*} [DecidableEq V] [DecidableEq C] (e : Label V C) (a b : V) (i : C) : Prop :=
  a ≠ b ∧ a ∈ e.triangle ∧ b ∈ e.triangle ∧ (chart V C).colour e a b = i

/-- **A request from one triangle label to another.** A label $e$ sends a request to $f$ when an
edge painted by $e$ requests an unordered edge and colour painted by $f$, under the given old
assignment.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
def sends {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (F : V → V → Option C) (e f : Label V C) : Prop :=
  ∃ a b u v i j, paints e a b i ∧ paints f u v j ∧ ({u,v},j) ∈ requests F a b i

/-- **Mutual request neighbours.** Take the labels in $H$ which both send a request to and receive
one from the specified root.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
noncomputable def via {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (F : V → V → Option C) (H : Finset (Label V C)) (e : Label V C) : Finset (Label V C) := by
  classical
  exact H.filter fun f => sends F e f ∧ sends F f e

/-- **Symmetry inside a request row.** If $e\in H$ and $f$ belongs to the mutual request
neighbourhood of $e$ in $H$, then $e$ belongs to the corresponding neighbourhood of $f$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem reverse {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (F : V → V → Option C) {H : Finset (Label V C)} {e f : Label V C} (he : e ∈ H)
    (hf : f ∈ via F H e) : e ∈ via F H f := by
  classical
  simp only [via,mem_filter] at hf ⊢
  exact ⟨he,hf.2.2,hf.2.1⟩

/-- **Mutual requests across old connectors.** For a symmetric assignment, suppose $e,f$ paint
$ab,uv$ in the same colour, both $au$ and $bv$ have the same defined old colour, and $f\in H$.
Then $f$ belongs to the mutual request neighbourhood of $e$ in $H$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem opposite_via {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    {F : V → V → Option C} (hs : ∀ x y, F x y = F y x) {H : Finset (Label V C)}
    {e f : Label V C} (hf : f ∈ H) {a b u v : V} {i j : C} (he : paints e a b i)
    (hg : paints f u v i) (h₁ : F a u = some j) (h₂ : F b v = some j) : f ∈ via F H e := by
  classical
  simp only [via,mem_filter]
  exact ⟨hf,⟨a,b,u,v,i,i,he,hg,opposite_mem i h₁ h₂⟩,
    ⟨u,v,a,b,i,i,hg,he,opposite_mem i ((hs u a).trans h₁) ((hs v b).trans h₂)⟩⟩

/-- **Mutual requests along an adjacent pair.** For a symmetric assignment, suppose $e$ paints
$ab$ in colour $i$ and $f\in H$ paints $av$ in colour $j$. If $bz$ has old colour $j$ and $zv$ has
old colour $i$, then $f$ is a mutual request neighbour of $e$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem adjacent_via {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    {F : V → V → Option C} (hs : ∀ x y, F x y = F y x) {H : Finset (Label V C)}
    {e f : Label V C} (hf : f ∈ H) {a b v z : V} {i j : C} (he : paints e a b i)
    (hg : paints f a v j) (h₁ : F b z = some j) (h₂ : F z v = some i) : f ∈ via F H e := by
  classical
  simp only [via,mem_filter]
  exact ⟨hf,⟨a,b,a,v,i,j,he,hg,adjacent_mem a h₁ h₂⟩,
    ⟨a,v,a,b,j,i,hg,he,adjacent_mem a ((hs v z).trans h₂) ((hs z b).trans h₁)⟩⟩

private theorem enc_pin {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (e : Label V C) {A : Finset V} {L : Finset C} (ha : A ⊆ e.triangle)
    (hl : L ⊆ {e.primary,e.secondary}) : encode e ∈ GadgetPins.pinned A L := by
  let cols : Finset C := {e.primary,e.secondary}
  refine mem_biUnion.mpr ⟨(e.triangle,cols),mem_product.mpr ⟨mem_filter.mpr
    ⟨mem_powersetCard.mpr ⟨subset_univ _,e.three⟩,ha⟩,
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,card_pair e.different⟩,hl⟩⟩,?_⟩
  exact mem_image.mpr ⟨(e.mark,e.primary),mem_product.mpr ⟨e.inside,mem_insert_self ..⟩,rfl⟩

private theorem ink_mem {V C : Type*} [DecidableEq V] [DecidableEq C] {e : Label V C}
    {a b : V} {i : C} (h : paints e a b i) : i ∈ ({e.primary,e.secondary} : Finset C) := by
  rw [← h.2.2.2]
  simp only [chart]
  split <;> simp

private theorem copy_pins {V C : Type*} [DecidableEq V] [DecidableEq C] {f : Label V C}
    {y : V} {j : C} (hm : Sum.inr (y, j) ∈ (chart V C).support f) :
    y ∈ f.triangle ∧ j ∈ ({f.primary,f.secondary} : Finset C) := by
  have hh := inr_mem_disjSum.mp hm
  rcases mem_union.mp hh with hl | hr
  · obtain ⟨hv,hc⟩ := mem_product.mp hl
    exact ⟨hv,mem_insert.mpr (Or.inl (mem_singleton.mp hc))⟩
  · obtain ⟨hv,hc⟩ := mem_product.mp hr
    exact ⟨(mem_erase.mp hv).2,mem_insert_of_mem hc⟩

private def choices {V C A : Type*} [DecidableEq A] [DecidableEq V] [DecidableEq C] (e : Label V C)
    (T : V → V → C → Finset A) :=
  e.triangle.biUnion fun a => e.triangle.biUnion fun b => T a b ((chart V C).colour e a b)

private theorem choices_le {V C A : Type*} [DecidableEq A] [DecidableEq V] [DecidableEq C]
    (e : Label V C) (T : V → V → C → Finset A) {m : ℕ} (h : ∀ a b i, (T a b i).card ≤ m) :
    (choices e T).card ≤ 9 * m := by
  exact (card_biUnion_le_card_mul _ _ (3 * m) (fun a _ =>
    (card_biUnion_le_card_mul _ _ m (fun b _ => h a b _)).trans_eq (by rw [e.three]))).trans_eq
      (by rw [e.three]; ring)

private theorem choose_mem {V C A : Type*} [DecidableEq A] [DecidableEq V] [DecidableEq C]
    {e : Label V C} {T : V → V → C → Finset A} {a b : V} {i : C} (h : paints e a b i)
    {v : A} (hv : v ∈ T a b i) : v ∈ choices e T := mem_biUnion.mpr ⟨a,h.2.1,
      mem_biUnion.mpr ⟨b,h.2.2.1,h.2.2.2.symm ▸ hv⟩⟩

private def unrestricted {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (F : V → V → Option C) (a b : V) (i : C) :=
  ((requests F a b i).filter fun p => p.1.card = 2).biUnion fun p => GadgetPins.pinned p.1 {p.2}

/-- **Number of mutual request neighbours.** On $n$ vertices with at most $n$ colours and
monochromatic outgoing degrees at most two, each request neighbourhood contains at most $648n^3$
labels.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem row_size {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    {F : V → V → Option C} (hd : ∀ x j, (nbr F x j).card ≤ 2) (hk : Fintype.card C ≤ Fintype.card V)
    (H : Finset (Label V C)) (e : Label V C) : (via F H e).card ≤ 648 * Fintype.card V ^ 3 := by
  classical
  let n := Fintype.card V
  have hrow (a b : V) (i : C) : (unrestricted F a b i).card ≤ 72 * n ^ 3 := by
    let R := (requests F a b i).filter fun p => p.1.card = 2
    have hR : R.card ≤ 12 * n := (card_filter_le ..).trans
      ((card_requests hd a b i).trans (Nat.mul_le_mul_left 12 hk))
    refine (card_biUnion_le_card_mul R _ (6 * n ^ 2) ?_).trans
      ((Nat.mul_le_mul_right _ hR).trans_eq ?_)
    · intro p hp
      have hc := (mem_filter.mp hp).2
      have h := GadgetPins.card_pinned p.1 {p.2}
      simp only [hc,card_singleton,Nat.reduceSub,pow_one] at h
      exact h.trans ((Nat.mul_le_mul_left _ hk).trans_eq (by dsimp [n]; ring))
    · ring
  refine (card_le_card_of_injOn encode (t := choices e
    (unrestricted F)) ?_ encode_injective.injOn).trans
    ((choices_le e _ hrow).trans_eq (by dsimp [n]; ring))
  intro f hf
  obtain ⟨a,b,u,v,i,j,he,hf',hr⟩ := (mem_filter.mp hf).2.1
  apply choose_mem he
  exact mem_biUnion.mpr ⟨({u,v},j),mem_filter.mpr ⟨hr,card_pair hf'.1⟩,
    enc_pin f (insert_subset hf'.2.1 (singleton_subset_iff.mpr hf'.2.2.1))
      (singleton_subset_iff.mpr (ink_mem hf'))⟩

/-- **Coordinate capacity of a request neighbourhood.** On $n$ vertices with at most $n$ colours,
for symmetric old colours of monochromatic degree at most two, each support coordinate occurs in
at most $1512n^2$ labels of a fixed request neighbourhood.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem row_capacity {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    {F : V → V → Option C} (hd : ∀ x j, (nbr F x j).card ≤ 2) (hs : ∀ x y, F x y = F y x)
    (hk : Fintype.card C ≤ Fintype.card V) (H : Finset (Label V C)) (e : Label V C) :
    (chart V C).Cap (via F H e) (1512 * Fintype.card V ^ 2) := by
  classical
  intro p
  cases p with
  | inl B =>
    by_cases hB : B.card = 2
    · let T := fun a b i => atEdge F a b i B
      refine (card_le_card_of_injOn encode (t := choices e T) ?_ encode_injective.injOn).trans
        ((choices_le e T (fun a b i => card_atEdge hd hs hk a b i B hB)).trans ?_)
      · intro f hf
        obtain ⟨hv,hmem⟩ := mem_filter.mp hf
        have hsub := (mem_powersetCard.mp (inl_mem_disjSum.mp hmem)).1
        obtain ⟨a,b,u,v,i,j,he,hf',hr⟩ := (mem_filter.mp hv).2.1
        apply choose_mem he
        exact mem_biUnion.mpr ⟨({u,v},j),mem_filter.mpr ⟨hr,card_pair hf'.1⟩,enc_pin f
          (union_subset hsub (insert_subset hf'.2.1 (singleton_subset_iff.mpr hf'.2.2.1)))
          (singleton_subset_iff.mpr (ink_mem hf'))⟩
      · omega
    · have no (f : Label V C) : Sum.inl B ∉ (chart V C).support f :=
        fun hin => hB (mem_powersetCard.mp (inl_mem_disjSum.mp hin)).2
      rw [filter_false_of_mem (s := via F H e) (fun f _ => no f),card_empty]
      exact Nat.zero_le _
  | inr p =>
    let T := fun a b i => atCopy F a b i p.1 p.2
    refine (card_le_card_of_injOn encode (t := choices e T) ?_ encode_injective.injOn).trans
      ((choices_le e T (fun a b i => card_atCopy hd hk a b i p.1 p.2)).trans_eq (by ring))
    intro f hf
    obtain ⟨hv,hmem⟩ := mem_filter.mp hf
    obtain ⟨hvert,hcol⟩ := copy_pins hmem
    obtain ⟨a,b,u,v,i,j,he,hf',hr⟩ := (mem_filter.mp hv).2.1
    apply choose_mem he
    exact mem_biUnion.mpr ⟨({u,v},j),mem_filter.mpr ⟨hr,card_pair hf'.1⟩,enc_pin f
      (insert_subset hvert (insert_subset hf'.2.1 (singleton_subset_iff.mpr hf'.2.2.1)))
      (insert_subset hcol (singleton_subset_iff.mpr (ink_mem hf')))⟩

/-- **Coordinate capacity of an arbitrary catalogue.** On $n$ vertices with at most $n$ colours,
every support coordinate has degree at most $6n^3$ in any family of marked triangles.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem full_capacity {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (H : Finset (Label V C)) (hk : Fintype.card C ≤ Fintype.card V) :
    (chart V C).Cap H (6 * Fintype.card V ^ 3) := by
  classical
  intro p
  cases p with
  | inl B =>
    by_cases hB : B.card = 2
    · refine (card_le_card_of_injOn encode (t := GadgetPins.pinned B (∅ : Finset C)) ?_
        encode_injective.injOn).trans ((GadgetPins.card_pinned ..).trans ?_)
      · intro e he
        exact enc_pin e (mem_powersetCard.mp (inl_mem_disjSum.mp (mem_filter.mp he).2)).1
          (empty_subset _)
      · simp only [hB,card_empty,Nat.reduceSub,pow_one]
        exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk _)).trans_eq (by ring)
    · have no (f : Label V C) : Sum.inl B ∉ (chart V C).support f :=
        fun hin => hB (mem_powersetCard.mp (inl_mem_disjSum.mp hin)).2
      rw [filter_false_of_mem (s := H) (fun f _ => no f),card_empty]
      exact Nat.zero_le _
  | inr p =>
    refine (card_le_card_of_injOn encode (t := GadgetPins.pinned {p.1} {p.2}) ?_
      encode_injective.injOn).trans ((GadgetPins.card_pinned ..).trans ?_)
    · intro e he
      obtain ⟨hv,hp⟩ := copy_pins (mem_filter.mp he).2
      exact enc_pin e (singleton_subset_iff.mpr hv) (singleton_subset_iff.mpr hp)
    · simp only [card_singleton,Nat.reduceSub,pow_one]
      exact (Nat.mul_le_mul_left _ hk).trans_eq (by ring)

end RequestRows

attribute [inherit_doc RequestRows.via] RequestRows.via.eq_1

end FourFiveColouring
