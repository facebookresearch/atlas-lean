/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.SquareCodegrees
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Two disjoint roots sharing an entire triple of other square labels. One of those labels
contains an extra vertex of the second root, in addition to a vertex or ink pin from the first. -/

@[expose] public section

namespace FourFiveColouring

namespace TwinSquareLink

open Finset MarkedTriangleIncidence RequestRows AlternatingSquare SquareWitness DuplicateDiagrams

/-- **Labels sharing a vertex or a colour.** Two labels $a,b$ are related if their vertex carriers
intersect or their sets of colours intersect.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
def related {V C : Type*} [DecidableEq C] (a b : Label V C) : Prop :=
  ¬ Disjoint a.triangle b.triangle ∨ ¬ Disjoint (inks a) (inks b)

/-- **Co-occurring square labels are related.** For any two labels $e,f$ belonging to the same
alternating square, their carriers intersect or their colour sets intersect.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem cooccurs {V C : Type*} [DecidableEq V] [DecidableEq C] {S : Finset (Label V C)}
    (hs : IsSquare S) {e f : Label V C} (he : e ∈ S) (hf : f ∈ S) : related e f := by
  obtain ⟨v,g,i,j,_,hS,_,h₀,h₁,h₂,h₃⟩ := hs
  have vrel (p q : Fin 4) (u : V) (h : u ∈ (g p).triangle) (h' : u ∈ (g q).triangle) :
      related (g p) (g q) := Or.inl (not_disjoint_iff.mpr ⟨u,h,h'⟩)
  have ink_mem {a : Label V C} {x y : V} {c : C} (h : paints a x y c) : c ∈ inks a := by
    rw [← h.2.2.2]
    simp only [chart,inks]
    split <;> simp
  have irel (p q : Fin 4) {c : C} (h : c ∈ inks (g p)) (h' : c ∈ inks (g q)) :
      related (g p) (g q) := Or.inr (not_disjoint_iff.mpr ⟨c,h,h'⟩)
  have rev {a b : Label V C} (h : related a b) : related b a := by
    simpa only [related,disjoint_comm] using h
  have diag (k : Fin 4) := vrel k k (g k).mark (g k).inside (g k).inside
  have p01 := vrel 0 1 (v 1) h₀.2.2.1 h₁.2.1
  have p12 := vrel 1 2 (v 2) h₁.2.2.1 h₂.2.1
  have p23 := vrel 2 3 (v 3) h₂.2.2.1 h₃.2.1
  have p30 := vrel 3 0 (v 0) h₃.2.2.1 h₀.2.1
  have p02 := irel 0 2 (ink_mem h₀) (ink_mem h₂)
  have p13 := irel 1 3 (ink_mem h₁) (ink_mem h₃)
  obtain ⟨k,_,rfl⟩ := mem_image.mp (hS ▸ he)
  obtain ⟨l,_,rfl⟩ := mem_image.mp (hS ▸ hf)
  fin_cases k <;> fin_cases l <;> first | exact diag _ | assumption | apply rev; assumption

private theorem edge_coord {V C : Type*} [DecidableEq V] [DecidableEq C] {a : Label V C}
    {x y : V} (hx : x ∈ a.triangle) (hy : y ∈ a.triangle) (hne : x ≠ y) :
    Sum.inl ({x,y} : Finset V) ∈ (chart V C).support a := inl_mem_disjSum.mpr
  (mem_powersetCard.mpr ⟨insert_subset hx (singleton_subset_iff.mpr hy),card_pair hne⟩)

private theorem one_shared_vertex {V C : Type*} [DecidableEq V] [DecidableEq C] {e a : Label V C}
    (hd : Disjoint ((chart V C).support e) ((chart V C).support a)) :
    (a.triangle ∩ e.triangle).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  by_contra hn
  exact disjoint_left.mp hd (edge_coord (mem_inter.mp hx).2 (mem_inter.mp hy).2 hn)
    (edge_coord (mem_inter.mp hx).1 (mem_inter.mp hy).1 hn)

private def codes {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (e a : Label V C) := (a.triangle \ e.triangle).biUnion fun z =>
  (e.triangle.biUnion fun x => GadgetPins.pinned ({z,x} : Finset V) (∅ : Finset C)) ∪
    (inks e).biUnion (fun i => GadgetPins.pinned {z} {i})

private theorem pin {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (f : Label V C) {U : Finset V} {I : Finset C} (hu : U ⊆ f.triangle) (hi : I ⊆ inks f) :
    encode f ∈ GadgetPins.pinned U I := by
  let cols := inks f
  refine mem_biUnion.mpr ⟨(f.triangle,cols),mem_product.mpr ⟨mem_filter.mpr
    ⟨mem_powersetCard.mpr ⟨subset_univ _,f.three⟩,hu⟩,mem_filter.mpr
    ⟨mem_powersetCard.mpr ⟨subset_univ _,card_pair f.different⟩,hi⟩⟩,?_⟩
  exact mem_image.mpr ⟨(f.mark,f.primary),mem_product.mpr ⟨f.inside,mem_insert_self ..⟩,rfl⟩

private theorem codes_card {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (e a : Label V C) (hk : Fintype.card C ≤ Fintype.card V) :
    (codes e a).card ≤ 90 * Fintype.card V ^ 3 := by
  let n := Fintype.card V
  have hA : (a.triangle \ e.triangle).card ≤ 3 := (card_le_card sdiff_subset).trans_eq a.three
  refine (card_biUnion_le_card_mul _ _ (30 * n ^ 3) ?_).trans
    ((Nat.mul_le_mul_right _ hA).trans_eq (by dsimp [n]; ring))
  intro z hz
  have hv (x : V) (hx : x ∈ e.triangle) :
      (GadgetPins.pinned ({z,x} : Finset V) (∅ : Finset C)).card ≤ 6 * n ^ 3 := by
    have hn : z ≠ x := fun h => (mem_sdiff.mp hz).2 (h ▸ hx)
    have h := GadgetPins.card_pinned ({z,x} : Finset V) (∅ : Finset C)
    simp only [card_pair hn,card_empty,Nat.reduceSub,Nat.sub_zero,pow_one] at h
    exact h.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk _)).trans_eq (by dsimp [n]; ring))
  have hc (i : C) : (GadgetPins.pinned ({z} : Finset V) {i}).card ≤ 6 * n ^ 3 := by
    have h := GadgetPins.card_pinned ({z} : Finset V) {i}
    simp only [card_singleton,Nat.reduceSub,pow_one] at h
    exact h.trans ((Nat.mul_le_mul_left _ hk).trans_eq (by dsimp [n]; ring))
  refine (card_union_le ..).trans ((Nat.add_le_add (card_biUnion_le_card_mul _ _ _ hv)
    (card_biUnion_le_card_mul _ _ _ (fun i _ => hc i))).trans ?_)
  have he := e.three
  have hi : (inks e).card = 2 := card_pair e.different
  rw [he,hi]; ring_nf; omega

/-- **Triple-link overlap at disjoint roots.** For $n>0$ vertices and at most $n$ colours, the
rooted triple families of support-disjoint labels have at most $90L_0n^8$ members in common, with
$L_0=16\cdot9^{10}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem common_triples {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (B : Finset (Label V C)) (hk : Fintype.card C ≤ Fintype.card V) (hn : 0 < Fintype.card V)
    {e a : Label V C} (hd : Disjoint ((chart V C).support e) ((chart V C).support a)) :
    (triples (system B) e ∩ triples (system B) a).card ≤
      90 * SquareCodegrees.constant * Fintype.card V ^ 8 := by
  classical
  let F := triples (system B) e
  let G := triples (system B) a
  let P := B.filter (fun f => encode f ∈ codes e a)
  have hP : P.card ≤ 90 * Fintype.card V ^ 3 := (card_le_card_of_injOn encode
    (fun _ h => (mem_filter.mp h).2) encode_injective.injOn).trans (codes_card e a hk)
  have link_cap (f : Label V C) :
      (link F {f}).card ≤ SquareCodegrees.constant * Fintype.card V ^ 5 :=
    (SquareCodegrees.rooted_profile B hk hn e {f}).trans_eq (by simp [SquareCodegrees.linkProfile,
      SquareCodegrees.exponent])
  have sub : F ∩ G ⊆ P.biUnion (fun f => link F {f}) := by
    intro R hR
    obtain ⟨hF,hG⟩ := mem_inter.mp hR
    obtain ⟨Se,hSe,heR⟩ := mem_image.mp hF
    obtain ⟨Sa,hSa,haR⟩ := mem_image.mp hG
    obtain ⟨heS,he⟩ := mem_filter.mp hSe
    obtain ⟨haS,ha⟩ := mem_filter.mp hSa
    have deg := (necessary (mem_filter.mp haS).2 ha).1
    rw [haR] at deg
    have nex : ¬ a.triangle ∩ R.biUnion Label.triangle ⊆ e.triangle := by
      intro h
      have hsub : a.triangle ∩ R.biUnion Label.triangle ⊆ a.triangle ∩ e.triangle :=
        fun _ hz => mem_inter.mpr ⟨(mem_inter.mp hz).1,h hz⟩
      have hh := card_le_card hsub
      have small := one_shared_vertex hd
      omega
    obtain ⟨z,hz,notE⟩ := not_subset.mp nex
    obtain ⟨hza,hunion⟩ := mem_inter.mp hz
    obtain ⟨f,hf,hzf⟩ := mem_biUnion.mp hunion
    have hfSe : f ∈ Se := (mem_erase.mp (heR ▸ hf)).2
    have hfB := (mem_powersetCard.mp (mem_filter.mp heS).1).1 hfSe
    refine mem_biUnion.mpr ⟨f,mem_filter.mpr ⟨hfB,?_⟩,mem_filter.mpr
      ⟨hF,singleton_subset_iff.mpr hf⟩⟩
    apply mem_biUnion.mpr ⟨z,mem_sdiff.mpr ⟨hza,notE⟩,?_⟩
    rcases cooccurs (mem_filter.mp heS).2 he hfSe with hv | hi
    · obtain ⟨x,he',hf'⟩ := not_disjoint_iff.mp hv
      exact mem_union_left _ (mem_biUnion.mpr ⟨x,he',pin f
        (insert_subset hzf (singleton_subset_iff.mpr hf')) (empty_subset _)⟩)
    · obtain ⟨i,he',hf'⟩ := not_disjoint_iff.mp hi
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,he',pin f
        (singleton_subset_iff.mpr hzf) (singleton_subset_iff.mpr hf')⟩)
  exact (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ _ (fun f _ => link_cap f)).trans
    ((Nat.mul_le_mul_right _ hP).trans_eq (by ring)))

end TwinSquareLink

attribute [inherit_doc TwinSquareLink.related] TwinSquareLink.related.eq_1

end FourFiveColouring
