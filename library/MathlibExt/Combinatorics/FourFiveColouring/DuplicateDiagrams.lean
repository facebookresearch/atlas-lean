/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.WeightedHypergraphMoment
public import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Ring

/-! Static pin counts for two distinct triples with a common live partner. The other
three or four labels must all have appeared in the cumulative activation sample. -/

@[expose] public section

namespace FourFiveColouring

namespace DuplicateDiagrams

open Finset

/-- **Data for an ordered collision diagram.** A diagram is a distinguished label $b$ and an
ordered pair of finite label sets $(P,Q)$. Membership in a particular diagram family imposes the
incidence and size conditions.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
abbrev Row (E : Type*) := E × Finset E × Finset E

/-- **Labels required by a collision diagram.** For the row $(b,P,Q)$ the required set is $(P\cup
Q)\setminus\{b\}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
def need {E : Type*} [DecidableEq E] (u : Row E) := (u.2.1 ∪ u.2.2).erase u.1

/-- **Sets extending a prescribed pin.** For a family $F$ of finite sets, the link at $A$ consists
of all $P\in F$ with $A\subseteq P$; the pin is not removed from those sets.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
def link {E : Type*} [DecidableEq E] (F : Finset (Finset E)) (A : Finset E) :=
  F.filter (A ⊆ ·)

/-- **Ordered collision diagrams of a given size.** Take the rows $(b,P,Q)$ with $P,Q\in F$, $b\in
P\cap Q$ and $|(P\cup Q)\setminus\{b\}|=k$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
def rows {E : Type*} [DecidableEq E] (F : Finset (Finset E)) (k : ℕ) : Finset (Row E) :=
  (F ×ˢ F).biUnion fun p => ((p.1 ∩ p.2).image fun b => (b,p)).filter (fun u => (need u).card = k)

/-- **Membership in the collision-diagram family.** A row $(b,P,Q)$ is in the size-$k$ family
exactly when $P,Q\in F$, both contain $b$ and its required set has size $k$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem mem_rows {E : Type*} [DecidableEq E] {F : Finset (Finset E)} {k : ℕ}
    {u : Row E} : u ∈ rows F k ↔ u.2.1 ∈ F ∧ u.2.2 ∈ F ∧ u.1 ∈ u.2.1 ∧ u.1 ∈ u.2.2 ∧
      (need u).card = k := by
  rcases u with ⟨b,R,S⟩
  simp [rows, and_assoc, and_left_comm, and_comm]

-- Enumerate one orientation. `A` are the pins in the first triple, `P` the intersection
-- of both triples. The partner is one element of `P`; the second triple contains P ∪ (T \\ A).
private def cover {E : Type*} [DecidableEq E] (F : Finset (Finset E)) (T A : Finset E)
    (l : ℕ) : Finset (Row E) := (link F A).biUnion fun R =>
  ((R.powersetCard l).filter (Disjoint (T \ A))).biUnion fun P =>
    (P ×ˢ link F (P ∪ (T \ A))).image fun z => (z.1,R,z.2)

private theorem card_cover {E : Type*} [DecidableEq E] (F : Finset (Finset E))
    (hF : ∀ R ∈ F, R.card = 3) (c : ℕ → ℕ) (hc : ∀ Q, (link F Q).card ≤ c Q.card)
    (T A : Finset E) (hA : A ⊆ T) (l : ℕ) (hl : l ≤ 2) :
    (cover F T A l).card ≤ c A.card * (8 * (2 * c (l + (T.card - A.card)))) := by
  apply (card_biUnion_le_card_mul _ _ (8 * (2 * c (l + (T.card - A.card)))) ?_).trans
    (Nat.mul_le_mul_right _ (hc A))
  intro R hR
  have hr := hF R (mem_filter.mp hR).1
  have hpow : ((R.powersetCard l).filter (Disjoint (T \ A))).card ≤ 8 := by
    have hsub : R.powersetCard l ⊆ R.powerset := fun _ h =>
      mem_powerset.mpr (mem_powersetCard.mp h).1
    refine (card_filter_le ..).trans ((card_le_card hsub).trans ?_)
    rw [card_powerset,hr]
    decide
  apply (card_biUnion_le_card_mul _ _ (2 * c (l + (T.card - A.card))) ?_).trans
    (Nat.mul_le_mul_right _ hpow)
  intro P hP
  obtain ⟨hm,hd⟩ := mem_filter.mp hP
  have hp := (mem_powersetCard.mp hm).2
  have hq : (P ∪ (T \ A)).card = l + (T.card - A.card) := by
    rw [card_union_of_disjoint hd.symm, hp, card_sdiff_of_subset hA]
  refine card_image_le.trans ?_
  rw [card_product,hp]
  exact Nat.mul_le_mul hl ((hc _).trans_eq (congrArg c hq))

private def masks {E : Type*} [DecidableEq E] (T : Finset E) (l : ℕ) :=
  T.powerset.filter fun A => A.card ≤ 2 ∧ (T = ∅ ∨ A.Nonempty) ∧ l + (T.card - A.card) ≤ 3

private def oriented {E : Type*} [DecidableEq E] (F : Finset (Finset E)) (T : Finset E)
    (l : ℕ) := (masks T l).biUnion fun A => cover F T A l

private theorem mem_oriented {E : Type*} [DecidableEq E] {F : Finset (Finset E)}
    (hF : ∀ R ∈ F, R.card = 3) {b : E} {R S T : Finset E} {k : ℕ} (hR : R ∈ F) (hS : S ∈ F)
    (hbR : b ∈ R) (hbS : b ∈ S) (hn : (need (b, R, S)).card = k) (hT : T ⊆ need (b, R, S))
    (ha : T = ∅ ∨ (T ∩ R).Nonempty) : (b, R, S) ∈ oriented F T (5 - k) := by
  let A := T ∩ R
  let P := R ∩ S
  have hAT : A ⊆ T := inter_subset_left
  have h₁ := hF R hR
  have h₂ := hF S hS
  have small : A ⊆ R.erase b := fun x hx =>
    mem_erase.mpr ⟨(mem_erase.mp (hT (mem_inter.mp hx).1)).1,(mem_inter.mp hx).2⟩
  have hA := (card_le_card small).trans_eq (card_erase_of_mem hbR)
  have hP : P.card = 5 - k := by
    have hh := card_union_add_card_inter R S
    have hh' := card_erase_of_mem (mem_union_left S hbR)
    change ((R ∪ S).erase b).card = k at hn
    have hpos : R.card ≤ (R ∪ S).card := card_le_card subset_union_left
    change (R ∩ S).card = 5 - k
    omega
  have notR {x : E} (hx : x ∈ T \ A) : x ∉ R := fun hr =>
    (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨(mem_sdiff.mp hx).1,hr⟩)
  have hd : Disjoint (T \ A) P := disjoint_left.mpr fun _ hx hp => notR hx (mem_inter.mp hp).1
  have sub : P ∪ (T \ A) ⊆ S := union_subset inter_subset_right fun x hx =>
    (mem_union.mp (mem_erase.mp (hT (mem_sdiff.mp hx).1)).2).resolve_left (notR hx)
  have hs := card_le_card sub
  rw [card_union_of_disjoint hd.symm, hP, card_sdiff_of_subset hAT,h₂] at hs
  refine mem_biUnion.mpr ⟨A,mem_filter.mpr ⟨mem_powerset.mpr hAT,by omega,ha,hs⟩,?_⟩
  refine mem_biUnion.mpr ⟨R,mem_filter.mpr ⟨hR,inter_subset_right⟩,?_⟩
  refine mem_biUnion.mpr ⟨P,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_left,hP⟩,hd⟩,?_⟩
  exact mem_image.mpr ⟨(b,S),mem_product.mpr ⟨mem_inter.mpr ⟨hbR,hbS⟩,mem_filter.mpr ⟨hS,sub⟩⟩,rfl⟩

private def flip {E : Type*} (u : Row E) : Row E := (u.1,u.2.2,u.2.1)

private theorem both_orders {E : Type*} [DecidableEq E] (F : Finset (Finset E))
    (hF : ∀ R ∈ F, R.card = 3) (T : Finset E) (k : ℕ) :
    ((rows F k).filter fun u => T ⊆ need u) ⊆
      oriented F T (5 - k) ∪ (oriented F T (5 - k)).image flip := by
  rintro ⟨b,R,S⟩ hu
  obtain ⟨hm,ht⟩ := mem_filter.mp hu
  obtain ⟨hR,hS,hr,hs,hn⟩ := mem_rows.mp hm
  by_cases ha : T = ∅ ∨ (T ∩ R).Nonempty
  · exact mem_union_left _ (mem_oriented hF hR hS hr hs hn ht ha)
  · have hx := nonempty_iff_ne_empty.mpr (fun hh => ha (Or.inl hh))
    obtain ⟨x,hx⟩ := hx
    have hxS : x ∈ S := (mem_union.mp (mem_erase.mp (ht hx)).2).resolve_left
      (fun h => ha (Or.inr ⟨x,mem_inter.mpr ⟨hx,h⟩⟩))
    have eq : need (b,S,R) = need (b, R, S) := by simp [need,union_comm]
    exact mem_union_right _ (mem_image.mpr ⟨(b,S,R),mem_oriented hF hS hR hs hr (eq ▸ hn)
      (eq ▸ ht) (Or.inr ⟨x, mem_inter.mpr ⟨hx,hxS⟩⟩),rfl⟩)

/-- **Bound for pinned triple-collision diagrams.** Let $F$ consist of triples, and bound every
$j$-pin link by $c_j\leq Ld^{3-j}$ for $0\leq j\leq3$, with $nc_j\leq Ld^{3-j}$ for $j=1,2$ and
$n>0$. For $k=3,4$ and $|T|\leq k$, the number of size-$k$ diagrams requiring every label of $T$,
multiplied by $n$, is at most $512L^2d^{k+1-|T|}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem pinned_rows {E : Type*} [DecidableEq E] (F : Finset (Finset E))
    (hF : ∀ R ∈ F, R.card = 3) (c : ℕ → ℕ) (hc : ∀ Q, (link F Q).card ≤ c Q.card)
    {L d n k : ℕ} (hn : 0 < n) (hk : k = 3 ∨ k = 4)
    (hcap : ∀ j ≤ 3, c j ≤ L * d ^ (3 - j))
    (hsave : ∀ j, 1 ≤ j → j ≤ 2 → c j * n ≤ L * d ^ (3 - j))
    (T : Finset E) (ht : T.card ≤ k) :
    ((rows F k).filter fun u => T ⊆ need u).card * n ≤ 512 * L ^ 2 * d ^ (k + 1 - T.card) := by
  let l := 5 - k
  let Z := L ^ 2 * d ^ (k + 1 - T.card)
  have hl : 1 ≤ l ∧ l ≤ 2 := by dsimp [l]; omega
  have maskBound (A : Finset E) (ha : A ∈ masks T l) : (cover F T A l).card ≤ 16 * (Z / n) := by
    obtain ⟨haT,ha₂,ho,h₂⟩ := mem_filter.mp ha
    have hsub := mem_powerset.mp haT
    let j := l + (T.card - A.card)
    have hj : j ≤ 3 := h₂
    have ha₁ := card_le_card hsub
    have hdeg : 3 - A.card + (3 - j) = k + 1 - T.card := by dsimp [j,l] at *; omega
    have sides : 1 ≤ A.card ∨ j ≤ 2 := by
      rcases ho with h | h
      · right
        simpa [j, h] using hl.2
      · exact Or.inl (card_pos.mpr h)
    have prodBound : c A.card * c j * n ≤ (L * d ^ (3 - A.card)) * (L * d ^ (3 - j)) := by
      rcases sides with h | h
      · rw [Nat.mul_right_comm]
        exact Nat.mul_le_mul (hsave _ h ha₂) (hcap _ hj)
      · rw [Nat.mul_assoc]
        exact Nat.mul_le_mul (hcap _ (by omega)) (hsave _ (by dsimp [j]; omega) h)
    have hp : c A.card * c j ≤ Z / n := by
      apply (Nat.le_div_iff_mul_le hn).mpr
      calc
        _ ≤ _ := prodBound
        _ = L ^ 2 * d ^ (3 - A.card + (3 - j)) := by rw [pow_add]; ring
        _ = Z := by rw [hdeg]
    calc
      _ ≤ _ := card_cover F hF c hc T A hsub l hl.2
      _ = 16 * (c A.card * c j) := by dsimp [j]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hp
  have hnum : (masks T l).card ≤ 16 := by
    refine (card_filter_le ..).trans ?_
    rw [card_powerset]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (show T.card ≤ 4 by omega))
  have hO : (oriented F T l).card ≤ 16 * (16 * (Z / n)) :=
    (card_biUnion_le_card_mul _ _ _ maskBound).trans (Nat.mul_le_mul_right _ hnum)
  have hh := (card_le_card (both_orders F hF T k)).trans ((card_union_le ..).trans
    (Nat.add_le_add hO (card_image_le.trans hO)))
  calc
    _ ≤ (16 * (16 * (Z / n)) + 16 * (16 * (Z / n))) * n := Nat.mul_le_mul_right _ hh
    _ = 512 * (Z / n * n) := by ring
    _ ≤ 512 * Z := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
    _ = _ := by dsimp [Z]; ring

end DuplicateDiagrams

attribute [inherit_doc DuplicateDiagrams.rows] DuplicateDiagrams.rows.eq_1
attribute [inherit_doc DuplicateDiagrams.need] DuplicateDiagrams.need.eq_1
attribute [inherit_doc DuplicateDiagrams.link] DuplicateDiagrams.link.eq_1

end FourFiveColouring
