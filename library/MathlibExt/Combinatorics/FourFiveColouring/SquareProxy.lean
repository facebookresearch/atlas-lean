/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.SurvivalProxy
public import MathlibExt.Combinatorics.FourFiveColouring.TwinSquareLink
import MathlibExt.Combinatorics.FourFiveColouring.JointHazard
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! Residual degrees of sizes two, three and four for actual marked-square histories. -/

@[expose] public section

namespace FourFiveColouring

namespace SquareProxy

open Finset FiniteNibble MarkedTriangleIncidence AlternatingSquare RequestRows OldColouring
open SurvivalProxy SquareWitness DuplicateDiagrams

private def oldV {V C : Type*} [DecidableEq V] (M : Finset (Label V C)) (x : V) :=
  M.filter fun f => x ∈ f.triangle

private def oldI {V C : Type*} [DecidableEq C] (M : Finset (Label V C)) (i : C) :=
  M.filter fun f => i ∈ inks f

private def near {V C : Type*} [DecidableEq V] [DecidableEq C] (M : Finset (Label V C))
    (b : Label V C) := b.triangle.biUnion (oldV M) ∪ (inks b).biUnion (oldI M)

private theorem near_card {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    (M : Finset (Label V C)) (hm : Matching (chart V C).support M) (b : Label V C) :
    (near M b).card ≤ 5 * Fintype.card V := by
  classical
  let G := chart V C
  have cap : G.Cap M 1 := G.cap_matching M hm
  have anchor (x : V) : (oldV M x).card ≤ Fintype.card V := by
    refine (card_le_card (t := JointHazard.atAnchor G M x) ?_).trans ?_
    · intro f hf
      obtain ⟨hM,hx⟩ := mem_filter.mp hf
      have hc : (f.triangle.erase x).card = 2 := by rw [card_erase_of_mem hx,f.three]
      obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (f.triangle.erase x).card by omega)
      exact mem_biUnion.mpr ⟨y,mem_univ _,mem_filter.mpr
        ⟨hM,(mem_erase.mp hy).1.symm,hx,(mem_erase.mp hy).2⟩⟩
    · simpa only [mul_one] using JointHazard.card_atAnchor G M x cap
  have color (i : C) : (oldI M i).card ≤ Fintype.card V := by
    let P (x : V) := M.filter fun f => Sum.inr (x,i) ∈ G.support f
    have sub : oldI M i ⊆ univ.biUnion P := by
      intro f hf
      obtain ⟨hM,hi⟩ := mem_filter.mp hf
      rcases mem_insert.mp hi with eq | eq
      · exact mem_biUnion.mpr ⟨f.mark,mem_univ _,mem_filter.mpr ⟨hM,inr_mem_disjSum.mpr
          (mem_union_left _ (mem_product.mpr ⟨f.inside,mem_singleton.mpr eq⟩))⟩⟩
      · have hc : (f.triangle.erase f.mark).card = 2 := by rw [card_erase_of_mem f.inside,f.three]
        obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (f.triangle.erase f.mark).card by omega)
        exact mem_biUnion.mpr ⟨x,mem_univ _,mem_filter.mpr ⟨hM,inr_mem_disjSum.mpr
          (mem_union_right _ (mem_product.mpr ⟨hx,eq⟩))⟩⟩
    exact (card_le_card sub).trans ((card_biUnion_le_card_mul univ P 1
      (fun x _ => cap (.inr (x,i)))).trans_eq (by simp))
  refine (card_union_le ..).trans ((Nat.add_le_add
    (card_biUnion_le_card_mul _ _ _ (fun x _ => anchor x))
    (card_biUnion_le_card_mul _ _ _ (fun i _ => color i))).trans_eq ?_)
  rw [b.three, show (inks b).card = 2 from card_pair b.different]; ring

private theorem three {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (B M H : Finset (Label V C)) (b : Label V C) (hm : Matching (chart V C).support M)
    (hk : Fintype.card C ≤ Fintype.card V) (hn : 0 < Fintype.card V) :
    (wit (chart V C).support (system B) M H b 3).card ≤
      5 * SquareCodegrees.constant * Fintype.card V ^ 6 := by
  classical
  let I := (near M b).erase b
  let row (g : Label V C) := (link (system B) {b,g}).image (· \ M)
  have sub : wit (chart V C).support (system B) M H b 3 ⊆ I.biUnion row := by
    intro S hs
    simp only [wit,ite_eq_right (by decide : (3 : ℕ) ≠ 2),mem_filter] at hs
    obtain ⟨hr,hbS⟩ := hs
    obtain ⟨hIm,_,hc⟩ := mem_filter.mp hr
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hIm
    obtain ⟨hbU,hbm⟩ := mem_sdiff.mp hbS
    have h₄ := uniform B hU
    have hi := card_sdiff_add_card_inter U M
    obtain ⟨g,hg⟩ := card_pos.mp (show 0 < (U ∩ M).card by omega)
    obtain ⟨hgU,hgM⟩ := mem_inter.mp hg
    have rel := TwinSquareLink.cooccurs (mem_filter.mp hU).2 hbU hgU
    have hgI : g ∈ I := by
      have hne : g ≠ b := fun h => hbm (h ▸ hgM)
      apply mem_erase.mpr ⟨hne,?_⟩
      rcases rel with hv | hcol
      · obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hv
        exact mem_union_left _ (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hgM,hx'⟩⟩)
      · obtain ⟨i,hi,hi'⟩ := not_disjoint_iff.mp hcol
        exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hgM,hi'⟩⟩)
    exact mem_biUnion.mpr ⟨g,hgI,mem_image.mpr ⟨U,mem_filter.mpr
      ⟨hU,insert_subset hbU (singleton_subset_iff.mpr hgU)⟩,rfl⟩⟩
  have hi : I.card ≤ 5 * Fintype.card V := (card_le_card (erase_subset ..)).trans (near_card M hm b)
  have cap (g : Label V C) (hg : g ∈ I) :
      (row g).card ≤ SquareCodegrees.constant * Fintype.card V ^ 5 := by
    have hp := card_pair (mem_erase.mp hg).1.symm
    refine card_image_le.trans ((SquareCodegrees.pinned_squares B {b,g} hk hn
      (by omega) (by omega)).trans_eq ?_)
    rw [hp]; rfl
  exact (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ _ cap).trans
    ((Nat.mul_le_mul_right _ hi).trans_eq (by ring)))

private theorem four {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (B M H : Finset (Label V C)) (b : Label V C) (hk : Fintype.card C ≤ Fintype.card V)
    (hn : 0 < Fintype.card V) : (wit (chart V C).support (system B) M H b 4).card ≤
      SquareCodegrees.constant * Fintype.card V ^ 9 := by
  classical
  have sub : wit (chart V C).support (system B) M H b 4 ⊆ link (system B) {b} := by
    intro S hs
    simp only [wit,ite_eq_right (by decide : (4 : ℕ) ≠ 2),mem_filter] at hs
    obtain ⟨hr,hb⟩ := hs
    obtain ⟨hI,_,hc⟩ := mem_filter.mp hr
    obtain ⟨T,hT,eq⟩ := mem_image.mp hI
    have hsub : S ⊆ T := eq ▸ sdiff_subset
    have hT' := uniform B hT
    obtain rfl := eq_of_subset_of_card_le hsub (by omega)
    exact mem_filter.mpr ⟨hT,singleton_subset_iff.mpr hb⟩
  exact (card_le_card sub).trans ((SquareCodegrees.pinned_squares B {b} hk hn
    (by simp) (by simp)).trans_eq (by simp [SquareCodegrees.exponent,SquareCodegrees.constant]))

/-- **Degree scale for square rejection witnesses.** For $n$ vertices take $D=(696+5L_0)n^3$ where
$L_0=16\cdot9^{10}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
def D (n : ℕ) := (696 + 5 * SquareCodegrees.constant) * n ^ 3

private theorem killer_cap {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (B M H : Finset (Label V C)) (hm : Matching (chart V C).support M)
    (hk : Fintype.card C ≤ Fintype.card V) (b : Label V C) :
    (killers (chart V C).support (system B) M H b).card ≤ D (Fintype.card V) :=
  (card_le_card (killers_subset B H M hm b)).trans ((JointOverlap.blockers_size (degree_le_two hm)
    hk H b).trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..)))

/-- **Bounding witnesses at a fixed root.** Given an old matching on $n>0$ vertices with at most
$n$ colours, the number of size-$k$ rejection witnesses at a label is at most $D^{k-1}$ for
$k=2,3,4$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem witness_cap {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (B M H : Finset (Label V C)) (hm : Matching (chart V C).support M)
    (hk : Fintype.card C ≤ Fintype.card V) (hn : 0 < Fintype.card V) (b : Label V C)
    (k : ℕ) (h : k ∈ ({2,3,4} : Finset ℕ)) : (wit (chart V C).support (system B) M H b k).card ≤
      D (Fintype.card V) ^ (k - 1) := by
  classical
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl | rfl | rfl
  · simp only [wit, ite_true, Nat.reduceSub, pow_one]
    exact card_image_le.trans ((card_le_card (erase_subset ..)).trans (killer_cap B M H hm hk b))
  · refine (three B M H b hm hk hn).trans ?_
    have h : 5 * SquareCodegrees.constant ≤ (696 + 5 * SquareCodegrees.constant) ^ 2 := by decide
    simpa only [D,Nat.reduceSub,mul_pow,← pow_mul,Nat.reduceMul] using
      Nat.mul_le_mul_right (Fintype.card V ^ 6) h
  · refine (four B M H b hk hn).trans ?_
    have h : SquareCodegrees.constant ≤ (696 + 5 * SquareCodegrees.constant) ^ 3 := by decide
    simpa only [D,Nat.reduceSub,mul_pow,← pow_mul,Nat.reduceMul] using
      Nat.mul_le_mul_right (Fintype.card V ^ 9) h

/-- **Error of predicting survival by raw single hits.** At an eligible history with an old
matching, $n>0$ and at most $n$ colours, let the activation be available and contained in $X$.
Assume nonnegative sample weights, inclusion mass $q^{|P|}$ for every $P\subseteq X$ interpreted
as an event, $q\geq0$ and $qD\leq1$. For any available root, disagreement between actual survival
and absence of an activated single blocker has mass at most its dummy-deletion mass plus
$5(qD)^2$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem mismatch_at_history {V C Ω : Type*} [Fintype V] [Fintype C] [Fintype Ω] [DecidableEq V]
    [DecidableEq C] (B M H : Finset (Label V C)) (hm : Matching (chart V C).support M)
    (hel : Eligible (chart V C).support (system B) M H) (hk : Fintype.card C ≤ Fintype.card V)
    (hn : 0 < Fintype.card V) (e : Label V C) (he : e ∈ H) (A Z X : Ω → Finset (Label V C))
    (hAH : ∀ ω, A ω ⊆ H) (hAX : ∀ ω, A ω ⊆ X ω) (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    {q : ℝ} (hq : 0 ≤ q) (hsmall : q * D (Fintype.card V) ≤ 1)
    (hlaw : ∀ U : Finset (Label V C), (∑ ω, if U ⊆ X ω then w ω else 0) = q ^ U.card) :
    let s := (chart V C).support
    let C' := system B
    HistoryUnion.mass w (fun ω => ¬ ((e ∈ live s C' M H (accepted s C' M (A ω)) (Z ω)) ↔
        Disjoint (killers s C' M H e) (A ω))) ≤ HistoryUnion.mass w (fun ω => e ∈ Z ω) +
          5 * (q * D (Fintype.card V)) ^ 2 :=
  mismatch_mass _ _ (fun _ h => uniform B h) M H hel e he A Z X hAH hAX w hw hq hlaw
    (killer_cap B M H hm hk e) hsmall (fun b _ k h => witness_cap B M H hm hk hn b k h)

end SquareProxy

attribute [inherit_doc SquareProxy.D] SquareProxy.D.eq_1

end FourFiveColouring
