/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.SquareProxy
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Two labels pinned in one alternating square constrain an old third label to one of
at most twenty-one support coordinates. This counts old owners, not general live labels. -/

@[expose] public section

namespace FourFiveColouring

namespace OldSquarePins

open Finset MarkedTriangleIncidence RequestRows AlternatingSquare SquareWitness FiniteNibble

private def ends (t : Fin 4) : Finset (Fin 4) := {t,t+1}
private def tone (t : Fin 4) : Fin 2 := ⟨t.val % 2,Nat.mod_lt _ (by decide)⟩

private theorem geometry : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
    (∃ x ∈ ends i, ∃ y ∈ ends j, x ≠ y ∧ x ∈ ends k ∧ y ∈ ends k) ∨
      (tone k = tone j ∧ ∃ x ∈ ends i, x ∈ ends k) ∨
      (tone k = tone i ∧ ∃ x ∈ ends j, x ∈ ends k) := by decide

/-- **Coordinates connecting two labels.** For labels $e,f$, take the sets $\{u,v\}$ with $u$ in
one carrier and $v$ in the other. In disjoint union add every copy pairing a vertex of either
label with a colour of the other.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
def pins {V C : Type*} [DecidableEq V] [DecidableEq C] (e f : Label V C) :
    Finset (Finset V ⊕ (V × C)) :=
  ((e.triangle ×ˢ f.triangle).image fun p => ({p.1,p.2} : Finset V)).disjSum
    (e.triangle ×ˢ inks f ∪ f.triangle ×ˢ inks e)

private theorem budget {V C : Type*} [DecidableEq V] [DecidableEq C] (e f : Label V C) :
    (pins e f).card ≤ 21 := by
  unfold pins
  rw [card_disjSum]
  refine (Nat.add_le_add card_image_le (card_union_le ..)).trans ?_
  rw [card_product,card_product,card_product,e.three,f.three,
    show (inks e).card = 2 from card_pair e.different,
    show (inks f).card = 2 from card_pair f.different]

private theorem hit {V C : Type*} [DecidableEq V] [DecidableEq C] {S : Finset (Label V C)}
    (hs : IsSquare S) {e f g : Label V C} (he : e ∈ S) (hf : f ∈ S) (hg : g ∈ S)
    (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g) : ∃ p ∈ pins e f, p ∈ (chart V C).support g := by
  obtain ⟨v,l,I,J,_,hS,_,h₀,h₁,h₂,h₃⟩ := hs
  let c : Fin 2 → C := ![I,J]
  have paint (t : Fin 4) : paints (l t) (v t) (v (t + 1)) (c (tone t)) := by
    fin_cases t <;> first | exact h₀ | exact h₁ | exact h₂ | exact h₃
  have vert {t x : Fin 4} (hx : x ∈ ends t) : v x ∈ (l t).triangle := by
    rcases mem_insert.mp hx with rfl | hx
    · exact (paint _).2.1
    · exact mem_singleton.mp hx ▸ (paint t).2.2.1
  have ink (t : Fin 4) : c (tone t) ∈ inks (l t) := by
    rw [← (paint t).2.2.2]
    simp only [inks,chart]
    split <;> simp
  have copy {t x : Fin 4} (hx : x ∈ ends t) :
      Sum.inr (v x,c (tone t)) ∈ (chart V C).support (l t) := by
    have use {u w : V} {a : Label V C} {i : C} (hh : paints a u w i) :
        Sum.inr (u,i) ∈ (chart V C).support a := inr_mem_disjSum.mpr
      (hh.2.2.2 ▸ (chart V C).uses a u hh.2.1 w hh.2.2.1 hh.1)
    rcases mem_insert.mp hx with rfl | hx
    · exact use (paint _)
    · exact mem_singleton.mp hx ▸ use (OldColouring.paints_symm (paint t))
  obtain ⟨i,_,rfl⟩ := mem_image.mp (hS ▸ he)
  obtain ⟨j,_,rfl⟩ := mem_image.mp (hS ▸ hf)
  obtain ⟨k,_,rfl⟩ := mem_image.mp (hS ▸ hg)
  rcases geometry i j k (fun h => hef (congrArg l h)) (fun h => heg (congrArg l h))
    (fun h => hfg (congrArg l h)) with ⟨x,hx,y,hy,hxy,hk,hk'⟩ | ⟨ht,x,hx,hk⟩ | ⟨ht,x,hx,hk⟩
  · refine ⟨.inl {v x,v y},inl_mem_disjSum.mpr (mem_image.mpr
      ⟨(v x,v y),mem_product.mpr ⟨vert hx,vert hy⟩,rfl⟩),?_⟩
    exact inl_mem_disjSum.mpr (mem_powersetCard.mpr
      ⟨insert_subset (vert hk) (singleton_subset_iff.mpr (vert hk')),
        card_pair (v.injective.ne hxy)⟩)
  · exact ⟨_,inr_mem_disjSum.mpr (mem_union_left _ (mem_product.mpr
      ⟨vert hx,ht ▸ ink j⟩)),copy hk⟩
  · exact ⟨_,inr_mem_disjSum.mpr (mem_union_right _ (mem_product.mpr
      ⟨vert hx,ht ▸ ink i⟩)),copy hk⟩

/-- **Old labels meeting a pin.** From $M$ select labels whose support meets at least one
coordinate connecting the two given labels.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
def old {V C : Type*} [DecidableEq V] [DecidableEq C] (M : Finset (Label V C)) (e f : Label V C) :=
  (pins e f).biUnion fun p => M.filter (fun g => p ∈ (chart V C).support g)

/-- **Bound on old labels through connecting pins.** If $M$ is a matching, at most $21$ of its
labels meet the connecting pins of any two given labels.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem card_old {V C : Type*} [DecidableEq V] [DecidableEq C] (M : Finset (Label V C))
    (hm : Matching (chart V C).support M) (e f : Label V C) : (old M e f).card ≤ 21 := by
  exact (card_biUnion_le_card_mul _ _ 1 (fun p _ => (chart V C).cap_matching M hm p)).trans
    (by simpa only [mul_one] using budget e f)

/-- **Third members of a square meet a pin.** For three distinct members $e,f,g$ of an alternating
square with $g\in M$, the support of $g$ meets the connecting pins of $e,f$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem mem_old {V C : Type*} [DecidableEq V] [DecidableEq C] {S M : Finset (Label V C)}
    (hs : IsSquare S) {e f g : Label V C} (he : e ∈ S) (hf : f ∈ S) (hg : g ∈ S)
    (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g) (hm : g ∈ M) : g ∈ old M e f := by
  obtain ⟨p,hp,hu⟩ := hit hs he hf hg hef heg hfg
  exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hm,hu⟩⟩

/-- **Squares extending two labels with an old third member.** From the squares of $B$ containing
$e,f$, take those containing some $g\in M$ distinct from both specified labels.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
noncomputable def mixed {V C : Type*} [DecidableEq V] [DecidableEq C] (B M : Finset (Label V C))
    (e f : Label V C) := (DuplicateDiagrams.link (system B) {e,f}).filter fun S =>
      ∃ g ∈ M, g ∈ S ∧ g ≠ e ∧ g ≠ f

/-- **Bound for squares with a prescribed pair and an old member.** If $M$ is a matching on $n>0$
vertices with at most $n$ colours, distinct $e,f$ extend to at most $21L_0n^2$ such squares, where
$L_0=16\cdot9^{10}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem mixed_cap {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (B M : Finset (Label V C)) (hm : Matching (chart V C).support M)
    (hk : Fintype.card C ≤ Fintype.card V) (hn : 0 < Fintype.card V) (e f : Label V C)
    (hef : e ≠ f) : (mixed B M e f).card ≤ 21 * SquareCodegrees.constant * Fintype.card V ^ 2 := by
  classical
  let G := ((old M e f).erase e).erase f
  have hg : G.card ≤ 21 := (card_le_card (erase_subset ..)).trans
    ((card_le_card (erase_subset ..)).trans (card_old M hm e f))
  let Q (g : Label V C) := DuplicateDiagrams.link (system B) {g,e,f}
  have sub : mixed B M e f ⊆ G.biUnion Q := by
    intro S hs
    obtain ⟨hl,g,hm',hgS,hge,hgf⟩ := mem_filter.mp hs
    obtain ⟨hS,heS⟩ := mem_filter.mp hl
    have oldg := mem_old (mem_filter.mp hS).2 (heS (mem_insert_self ..))
      (heS (mem_insert_of_mem (mem_singleton_self f))) hgS hef hge.symm hgf.symm hm'
    exact mem_biUnion.mpr ⟨g,mem_erase.mpr ⟨hgf,mem_erase.mpr ⟨hge,oldg⟩⟩,
      mem_filter.mpr ⟨hS,insert_subset hgS heS⟩⟩
  have cap (g : Label V C) (h : g ∈ G) :
      (Q g).card ≤ SquareCodegrees.constant * Fintype.card V ^ 2 := by
    have h3 : ({g,e,f} : Finset _).card = 3 := by
      rw [card_insert_of_notMem,card_pair hef]
      simp only [mem_insert,mem_singleton,not_or]
      exact ⟨(mem_erase.mp (mem_erase.mp h).2).1,(mem_erase.mp h).1⟩
    refine (SquareCodegrees.pinned_squares B {g,e,f} hk hn (by omega) (by omega)).trans_eq ?_
    rw [h3]; rfl
  exact (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ _ cap).trans
    ((Nat.mul_le_mul_right _ hg).trans_eq (by ring)))

/-- **Codegree of a residual triple family.** For any old matching, available family and two
prescribed labels on $n>0$ vertices with at most $n$ colours, the prescribed pair belongs to at
most $21L_0n^2$ distinct residual conflicts of size three, where $L_0=16\cdot9^{10}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem residual_pair_cap {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (B M H : Finset (Label V C)) (hm : Matching (chart V C).support M)
    (hk : Fintype.card C ≤ Fintype.card V) (hn : 0 < Fintype.card V) (P : Finset (Label V C))
    (hp : P.card = 2) : (DuplicateDiagrams.link (FiniteNibble.residual (system B) M H 3) P).card ≤
      21 * SquareCodegrees.constant * Fintype.card V ^ 2 := by
  classical
  obtain ⟨e,f,hef,rfl⟩ := card_eq_two.mp hp
  refine (card_le_card (t := (mixed B M e f).image (· \ M)) ?_).trans
    (card_image_le.trans (mixed_cap B M hm hk hn e f hef))
  intro S hs
  obtain ⟨hr,he⟩ := mem_filter.mp hs
  obtain ⟨hI,_,hcard⟩ := mem_filter.mp hr
  obtain ⟨U,hU,rfl⟩ := mem_image.mp hI
  have h₄ := uniform B hU
  have hsum := card_sdiff_add_card_inter U M
  obtain ⟨g,hg⟩ := card_pos.mp (show 0 < (U ∩ M).card by omega)
  obtain ⟨hgU,hgM⟩ := mem_inter.mp hg
  have ne (x : Label V C) (hx : x ∈ ({e,f} : Finset _)) : g ≠ x := fun h =>
    (mem_sdiff.mp (he hx)).2 (h ▸ hgM)
  exact mem_image.mpr ⟨U,mem_filter.mpr ⟨mem_filter.mpr ⟨hU,he.trans sdiff_subset⟩,
    g,hgM,hgU,ne _ (mem_insert_self ..),ne _ (mem_insert_of_mem (mem_singleton_self f))⟩,rfl⟩

end OldSquarePins

end FourFiveColouring
