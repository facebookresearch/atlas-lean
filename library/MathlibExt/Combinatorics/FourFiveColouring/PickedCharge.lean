/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.HistoricalEnvelope

public import MathlibExt.Combinatorics.FourFiveColouring.RawPromotion

public import MathlibExt.Combinatorics.FourFiveColouring.PickedSiblingTail
import MathlibExt.Combinatorics.FourFiveColouring.DisjointPairEnvelope
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A promoted label which is itself among the selected companions of its lost sibling is
counted as one distinct label, even for a higher residual threat. -/

@[expose] public section

namespace FourFiveColouring

namespace PickedCharge

open Finset FiniteNibble MarkedTriangleIncidence AlternatingSquare TrackedRows SiblingHistory
open HistoricalEnvelope HistoryUnion

/-- **Accepted marks sharing a sibling's conflict.** Count pairs $(U,g)$ with $U$ a grade-$j$ row
and $g$ one of its newly selected slots. Require another slot $b$ and an original square $S$
containing $b,g$ for which $S\setminus\{b\}\subseteq M\cup N$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
noncomputable def shared {V C : Type*} [DecidableEq V] [DecidableEq C]
    (B M H N : Finset (Label V C)) (e : Label V C) (j : ℕ) :
    Finset (Finset (Label V C) × Label V C) := by
  classical
  exact (stratum B M H e j).biUnion fun R => ((slots e M R ∩ N).filter fun g =>
    ∃ b ∈ (slots e M R).erase g, ∃ S ∈ system B, b ∈ S ∧ g ∈ S ∧ S.erase b ⊆ M ∪ N).image (R,·)

/-- **Witnessing a shared-mark loss.** The pair $(U,g)$ is counted exactly when $U$ is in the root
stratum, $g$ is a newly selected slot of $U$, and there exists a different sibling $b$ in the row
and a square containing $g,b$ whose other labels apart from $b$ lie in the old or new selection.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem mem_shared {V C : Type*} [DecidableEq V] [DecidableEq C] {B M H N : Finset (Label V C)}
    {e g : Label V C} {j : ℕ} {U : Finset (Label V C)} : (U, g) ∈ shared B M H N e j ↔
    U ∈ stratum B M H e j ∧ g ∈ slots e M U ∧ g ∈ N ∧ ∃ b ∈ (slots e M U).erase g,
      ∃ S ∈ system B, b ∈ S ∧ g ∈ S ∧ S.erase b ⊆ M ∪ N := by
  classical
  simp [shared,and_assoc]

private theorem encode {V C : Type*} [DecidableEq V] [DecidableEq C]
  (B M H N X : Finset (Label V C))
    (e : Label V C) (j : ℕ) (hj : j ≤ 1) (hX : M ∪ N ⊆ X)
    (dis : ∀ h ∈ M ∪ N, Disjoint ((chart V C).support e) ((chart V C).support h))
    {U : Finset (Label V C)} {g : Label V C} (h : (U, g) ∈ shared B M H N e j) :
    ∃ k ∈ ({2,3} : Finset ℕ), ∃ z ∈ marked B e k, required j z ⊆ X ∧
      (U, g) = (insert e z.2.2.1, z.1) := by
  obtain ⟨hr,hg,hN,b,hb,S,hS,hbS,hgS,howner⟩ := mem_shared.mp h
  obtain ⟨hu,he,hjM,_⟩ := mem_filter.mp hr
  let R := U.erase e
  have gg : g ∈ R := (mem_sdiff.mp hg).1
  have gb := (mem_erase.mp hb).1.symm
  have bb : b ∈ R := (mem_sdiff.mp (mem_erase.mp hb).2).1
  have hc : R.card = 3 := (card_erase_of_mem he).trans (by rw [AlternatingSquare.uniform B hu])
  have hpair : ({g,b} : Finset _) ⊆ R := insert_subset gg (singleton_subset_iff.mpr bb)
  obtain ⟨u,eq⟩ := card_eq_one.mp (show (R \ {g,b}).card = 1 by
    rw [card_sdiff_of_subset hpair,hc,card_pair gb])
  have memu : u ∈ R \ {g,b} := eq ▸ mem_singleton_self _
  have ur := (mem_sdiff.mp memu).1
  have gu : g ≠ u := fun h => (mem_sdiff.mp memu).2 (h ▸ mem_insert_self ..)
  have bu : b ≠ u := fun h => (mem_sdiff.mp memu).2 (h ▸ mem_insert_of_mem (mem_singleton_self _))
  have erased : R.erase u = {g,b} := (eq_of_subset_of_card_le (insert_subset (mem_erase.mpr ⟨gu,gg⟩)
    (singleton_subset_iff.mpr (mem_erase.mpr ⟨bu,bb⟩)))
      (by rw [card_erase_of_mem ur,hc,card_pair gb])).symm
  let z : SiblingHistory.Row (Label V C) := (u,R,S)
  have os : S \ R ⊆ M ∪ N := by
    intro x hx
    apply howner (mem_erase.mpr ⟨?_,(mem_sdiff.mp hx).1⟩)
    rintro rfl; exact (mem_sdiff.mp hx).2 bb
  have ss : R.erase u ⊆ S := erased ▸ insert_subset hgS (singleton_subset_iff.mpr hbS)
  have hi : (R.erase u).card ≤ (S ∩ R).card := card_le_card (subset_inter ss (erase_subset ..))
  have hmax : (S ∩ R).card ≤ R.card := card_le_card inter_subset_right
  rw [erased,card_pair gb] at hi
  have sz := card_sdiff_add_card_inter S R
  have four := AlternatingSquare.uniform B hS
  have hsize : (oldSet z).card = (S \ R).card + 1 := card_insert_of_notMem
    (fun h => (mem_sdiff.mp h).2 ur)
  have hz : z ∈ SiblingHistory.rows B e (oldSet z).card := SiblingHistory.mem_rows.mpr
    ⟨mem_image.mpr ⟨U,mem_filter.mpr ⟨hu,he⟩,rfl⟩,hS,ur,ss,rfl,fun h hh => dis _ (os hh)⟩
  refine ⟨(oldSet z).card,by simp only [mem_insert,mem_singleton]; omega,(g,z),
    mem_marked.mpr ⟨hz,mem_erase.mpr ⟨gu,gg⟩⟩,?_,Prod.ext (insert_erase he).symm rfl⟩
  apply insert_subset (hX (mem_union_right _ hN))
  split
  · exact os.trans hX
  · rename_i hn
    have hold : (R ∩ M).Nonempty  := card_pos.mp (show 0 < (R ∩ M).card by
      change (R ∩ M).card = j at hjM; omega)
    obtain ⟨v,hv⟩ := hold
    obtain ⟨vr,vm⟩ := mem_inter.mp hv
    have out : v ∉ ({g,b} : Finset _) := by
      rintro hh
      rcases mem_insert.mp hh with rfl | hh
      · exact (mem_sdiff.mp hg).2 vm
      · exact (mem_sdiff.mp (mem_erase.mp hb).2).2 (mem_singleton.mp hh ▸ vm)
    have vu := mem_singleton.mp (eq ▸ mem_sdiff.mpr ⟨vr,out⟩)
    have um : u ∈ M := vu ▸ vm
    exact insert_subset (hX (mem_union_left _ um)) (os.trans hX)

/- Deterministic projection from shared-mark losses to realized marked historical diagrams.
There is no multiplicity cost: the original square and attempted mark are functions of a diagram. -/
private theorem bound {V C : Type*} [DecidableEq V] [DecidableEq C] (B M H N X : Finset (Label V C))
    (e : Label V C) (j : ℕ) (hj : j ≤ 1) (hX : M ∪ N ⊆ X)
    (dis : ∀ h ∈ M ∪ N, Disjoint ((chart V C).support e) ((chart V C).support h)) :
    (shared B M H N e j).card ≤ pickedCount B X e 2 j + pickedCount B X e 3 j := by
  classical
  let pool (k : ℕ) := (marked B e k).filter (fun z => required j z ⊆ X)
  let f (z : Picked (Label V C)) := (insert e z.2.2.1, z.1)
  have sub : shared B M H N e j ⊆ ((pool 2).image f) ∪ ((pool 3).image f) := by
    rintro ⟨U,g⟩ h
    obtain ⟨k,hk,z,hz,hx,eq⟩ := encode B M H N X e j hj hX dis h
    have image : (U, g) ∈ (pool k).image f := mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,hx⟩,eq.symm⟩
    rcases mem_insert.mp hk with rfl | hh
    · exact mem_union_left _ image
    · exact mem_union_right _ (mem_singleton.mp hh ▸ image)
  exact (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add card_image_le card_image_le))

/-- **Uniform bound on shared-mark losses over histories.** For $n>0$, at most $n$ colours, grade
$j=0,1$, deterministic rates in $[0,1]$ and $n^3\sum_tq_t\leq Q$ with $Q\geq1$, consider histories
with old and new labels in the full activation envelope and their supports disjoint from the
root's. The probability that any catalogue root in such a history has more than twice its
marked-history cutoff in shared-mark losses is at most $2n^{-5}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem history {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    [Fintype (Label V C)] (B : Finset (Label V C)) (hk : Fintype.card C ≤ Fintype.card V)
    (hn : 0 < Fintype.card V) {T : ℕ} (q : Fin T → ℝ) (h₀ : ∀ t, 0 ≤ q t) (h₁ : ∀ t, q t ≤ 1)
    {Q : ℝ} (hQ : 1 ≤ Q) (hs : (∑ t, q t) * (Fintype.card V : ℝ) ^ 3 ≤ Q) (j : ℕ) (hj : j ≤ 1) :
    let n := Fintype.card V
    mass (weight q) (fun ω => ∃ e ∈ B, ∃ M H N, M ∪ N ⊆ envelope ω ∧
      (∀ h ∈ M ∪ N, Disjoint ((chart V C).support e) ((chart V C).support h)) ∧
      2 * pickedCut n j Q < ((shared B M H N e j).card : ℝ)) ≤ 2 / (n : ℝ) ^ 5 := by
  classical
  intro n
  let p := rate q
  have hp := (mul_le_mul_of_nonneg_right (rate_le_sum q h₀ h₁)
    (by positivity : 0 ≤ (Fintype.card V : ℝ)^3)).trans hs
  apply DuplicateDiagrams.union_roots B _ (weight q) (weight_nonneg q h₀ h₁) hn
    (NibbleSquareEnvelope.catalogue_bound B hk)
  intro e _
  let d (k : ℕ) (ω : Label V C → Fin T → Bool) := (pickedCount B (envelope ω) e k j : ℝ)
  have pr (k : ℕ) (hkg : k ∈ ({2,3} : Finset ℕ)) :
    mass (weight q) (fun ω => pickedCut n j Q ≤ d k ω) ≤ 1 / (n : ℝ)^10 := by
    simp only [mem_insert,mem_singleton] at hkg
    exact marked_tail B e hk hn k j (by omega) (by omega) hj envelope (weight q)
      (weight_nonneg q h₀ h₁)
      (rate_nonneg q h₀ h₁) hQ hp (joint q)
  apply le_trans (DisjointPairEnvelope.union_mass ({2,3} : Finset ℕ) _ _ (weight q)
    (weight_nonneg q h₀ h₁) (1/(n:ℝ)^10) ?_ pr)
  · rw [show ({2,3} : Finset ℕ).card = 2 by decide]; push_cast;
    exact (by ring : (2:ℝ)*(1/n^10)=2/n^10).le
  · rintro ω ⟨M,H,N,dom,hd,lo⟩
    have ch : ((shared B M H N e j).card : ℝ) ≤ d 2 ω + d 3 ω := by
      dsimp only [d]
      exact_mod_cast bound B M H N (envelope ω) e j hj dom hd
    by_contra! hh
    have a := hh 2 (by decide); have b := hh 3 (by decide)
    linarith only [a,b,lo,ch]

end PickedCharge

attribute [inherit_doc PickedCharge.shared] PickedCharge.shared.eq_1

end FourFiveColouring
