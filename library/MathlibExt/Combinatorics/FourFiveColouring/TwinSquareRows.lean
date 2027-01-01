/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.TwinSquareLink
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! Pin bounds for two-root diagrams of all three grades, including equal triples. -/

@[expose] public section

namespace FourFiveColouring

namespace TwinSquareRows

open Finset DuplicateDiagrams MarkedTriangleIncidence AlternatingSquare

/-- **Diagrams with two prescribed root families.** For families $F,G$, take ordered diagrams
$(b,P,Q)$ with $P\in F$, $Q\in G$, $b\in P\cap Q$ and $|(P\cup Q)\setminus\{b\}|=k$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
def diagrams {E : Type*} [DecidableEq E] (F G : Finset (Finset E)) (k : ℕ) : Finset (Row E) :=
  (rows (F ∪ G) k).filter fun u => u.2.1 ∈ F ∧ u.2.2 ∈ G

/-- **Membership conditions for twin diagrams.** Membership requires and is implied by the
specified first and second sets belonging to $F$ and $G$ respectively, both containing the
distinguished label, and their required set having size $k$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem mem_diagrams {E : Type*} [DecidableEq E] {F G : Finset (Finset E)} {k : ℕ} {u : Row E} :
    u ∈ diagrams F G k ↔ u.2.1 ∈ F ∧ u.2.2 ∈ G ∧ u.1 ∈ u.2.1 ∧ u.1 ∈ u.2.2 ∧ (need u).card = k := by
  simp only [diagrams,mem_filter,mem_rows,mem_union]
  tauto

private theorem two_le {E : Type*} [DecidableEq E] (F G : Finset (Finset E))
    (hu : ∀ S ∈ F ∪ G, S.card = 3) (T : Finset E) :
    ((diagrams F G 2).filter fun u => T ⊆ need u).card ≤ (link (F ∩ G) T).card * 3 := by
  let pool := (link (F ∩ G) T).biUnion fun R => R.image fun b => (b,R,R)
  have sub : (diagrams F G 2).filter (fun u => T ⊆ need u) ⊆ pool := by
    rintro ⟨b,R,S⟩ h
    obtain ⟨hm,ht⟩ := mem_filter.mp h
    obtain ⟨hr,hs,hb,hb',hc⟩ := mem_diagrams.mp hm
    change ((R ∪ S).erase b).card = 2 at hc
    have hR : R.card = 3 := hu R (mem_union_left G hr)
    have hS : S.card = 3 := hu S (mem_union_right F hs)
    have hcard : (R ∪ S).card - 1 = 2 := (card_erase_of_mem (mem_union_left S hb)).symm.trans hc
    have eqR : R = R ∪ S := eq_of_subset_of_card_le subset_union_left (by omega)
    have eqS : S = R ∪ S := eq_of_subset_of_card_le subset_union_right (by omega)
    have hSR := eqS.trans eqR.symm
    clear eqR eqS
    subst S
    have hsub : T ⊆ R := fun x hx => (mem_union.mp (mem_erase.mp (ht hx)).2).elim id id
    exact mem_biUnion.mpr ⟨R,mem_filter.mpr ⟨mem_inter.mpr ⟨hr,hs⟩,hsub⟩,
      mem_image.mpr ⟨b,hb,rfl⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ fun R h => card_image_le.trans_eq
    (hu R (mem_union_left _ (mem_inter.mp (mem_filter.mp h).1).1)))

/-- **Uniform twin-diagram coefficient.** Set $C_*=512(2L_0)^2+270L_0$ with $L_0=16\cdot9^{10}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
def coeff := 512 * (2 * SquareCodegrees.constant) ^ 2 + 270 * SquareCodegrees.constant

/-- **Counting twin diagrams containing a pin set.** For support-disjoint roots on $n>0$ vertices
with at most $n$ colours and $2\leq k\leq4$, let $|T|\leq k$. The number of size-$k$ twin diagrams
requiring all of $T$, multiplied by $n$, is at most $C_*(n^3)^{k+1-|T|}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem pinned {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (B : Finset (Label V C)) (hk : Fintype.card C ≤ Fintype.card V) (hn : 0 < Fintype.card V)
    {e a : Label V C} (hd : Disjoint ((chart V C).support e) ((chart V C).support a))
    (k : ℕ) (h₂ : 2 ≤ k) (h₄ : k ≤ 4) (T : Finset (Label V C)) (ht : T.card ≤ k) :
    let n := Fintype.card V
    let F := triples (system B) e
    let G := triples (system B) a
    ((diagrams F G k).filter fun u => T ⊆ need u).card * n ≤
      coeff * (n ^ 3) ^ (k + 1 - T.card) := by
  classical
  let F := triples (system B) e
  let G := triples (system B) a
  let n := Fintype.card V
  let L := SquareCodegrees.constant
  let c := SquareCodegrees.linkProfile n
  have hF := SquareCodegrees.rooted_profile B hk hn e
  have hG := SquareCodegrees.rooted_profile B hk hn a
  have hC : ∀ S ∈ system B, S.card = 4 := fun _ h => uniform B h
  have hu : ∀ S ∈ F ∪ G, S.card = 3 := fun S h => (mem_union.mp h).elim
    (triples_uniform _ hC e S) (triples_uniform _ hC a S)
  by_cases htwo : k = 2
  · subst k
    have hh := Nat.mul_le_mul_right n (two_le F G hu T)
    by_cases hz : T = ∅
    · subst T
      have he : link (F ∩ G) ∅ = F ∩ G := by simp [link]
      rw [he] at hh
      have base := TwinSquareLink.common_triples B hk hn hd
      calc
        _ ≤ _ := hh
        _ ≤ (90 * L * n ^ 8 * 3) * n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ base)
        _ = (270 * L) * (n ^ 3) ^ (2 + 1 - (∅ : Finset (Label V C)).card) := by simp; ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left ..)
    · have hs : link (F ∩ G) T ⊆ link F T := fun _ h => mem_filter.mpr
        ⟨(mem_inter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
      have hval := (card_le_card hs).trans (hF T)
      have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr hz)
      have gain := SquareCodegrees.profile_saving n T.card hpos ht
      calc
        _ ≤ _ := hh
        _ ≤ (c T.card * 3) * n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hval)
        _ = 3 * (c T.card * n) := by ring
        _ ≤ 3 * (L * (n ^ 3) ^ (3 - T.card)) := Nat.mul_le_mul_left _ gain
        _ = (3 * L) * (n ^ 3) ^ (3 - T.card) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by decide : 3 * SquareCodegrees.constant ≤ coeff)
  · have hU (Q : Finset (Label V C)) : (link (F ∪ G) Q).card ≤ 2 * c Q.card := by
      rw [link,filter_union]
      exact (card_union_le ..).trans ((Nat.add_le_add (hF Q) (hG Q)).trans_eq (by ring))
    have h := pinned_rows (F ∪ G) hu (fun j => 2 * c j) hU (L := 2 * L) hn
      (show k = 3 ∨ k = 4 by omega)
      (fun j hj => (Nat.mul_le_mul_left 2 (SquareCodegrees.profile_bound hn j hj)).trans_eq
        (Nat.mul_assoc ..).symm)
      (fun j h1 h2 => (Nat.mul_assoc ..).le.trans ((Nat.mul_le_mul_left 2
        (SquareCodegrees.profile_saving n j h1 h2)).trans_eq (Nat.mul_assoc ..).symm)) T ht
    have sub := filter_subset_filter (fun u : Row (Label V C) => T ⊆ need u)
      (filter_subset (fun u : Row (Label V C) => u.2.1 ∈ F ∧ u.2.2 ∈ G) (rows (F ∪ G) k))
    exact (Nat.mul_le_mul_right n (card_le_card sub)).trans (h.trans
      (Nat.mul_le_mul_right _ (Nat.le_add_right ..)))

end TwinSquareRows

attribute [inherit_doc TwinSquareRows.diagrams] TwinSquareRows.diagrams.eq_1

end FourFiveColouring
