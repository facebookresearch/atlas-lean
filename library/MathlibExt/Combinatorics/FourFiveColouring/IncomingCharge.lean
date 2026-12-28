/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.PickedCharge
public import MathlibExt.Combinatorics.FourFiveColouring.MarkedHigher
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Count failed marked promotions by actual outcomes, rather than assuming the attempted
mark is independent of the survival of the other slots. -/

@[expose] public section

namespace FourFiveColouring

namespace IncomingCharge

open Finset FiniteNibble MarkedTriangleIncidence AlternatingSquare OutsideSandwich TrackedRows
open StratumTransfer OneRoundMarginal GroupedMoment

/- Distinguish row identifiers to retain original-witness multiplicities. -/
private def copies {E : Type*} [DecidableEq E] (J : Finset (Finset E)) (F : Finset E → Finset E) :=
  J.biUnion fun U => (F U).image fun g => (U,g)

private theorem mem_copies {E : Type*} [DecidableEq E] {J : Finset (Finset E)}
    {F : Finset E → Finset E}
    {U : Finset E} {g : E} : (U, g) ∈ copies J F ↔ U ∈ J ∧ g ∈ F U := by simp [copies]

private theorem copies_card {E : Type*} [DecidableEq E] (J : Finset (Finset E))
    (F : Finset E → Finset E) :
    (copies J F).card = ∑ U ∈ J, (F U).card := by
  rw [copies,card_biUnion]
  · exact sum_congr rfl fun U _ => card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
  · intro U _ S _ ne
    apply disjoint_left.mpr
    intro t h h'
    obtain ⟨g,_,rfl⟩ := mem_image.mp h
    obtain ⟨_,_,eq⟩ := mem_image.mp h'
    exact ne (congrArg Prod.fst eq).symm

/-- **Marked higher-conflict completions.** For a tag consisting of a row, a mark and its sibling,
remove the sibling from the size-$k$ residual-profile sets that contain it. To each resulting set
not already containing the mark, adjoin the mark.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
noncomputable def high {V C : Type*} [DecidableEq V] [DecidableEq C] (B M H : Finset (Label V C))
    (k : ℕ) (z : MarkedHigher.Tag (Label V C)) := ExtraSlot.attach z.2.1
  (HigherCharge.others (ResidualProfile.family (chart V C).support (system B) M H k) z.2.2)

/-- **Dummy losses with an activated mark.** In the root's grade-$j$ rows, count ordered pairs of
distinct slots whose first label is activated and whose second label is a dummy deletion.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
noncomputable def dummy {V C : Type*} [DecidableEq V] [DecidableEq C]
    (B M H A Z : Finset (Label V C))
    (e : Label V C) (j : ℕ) := ((MarkedHigher.tags (stratum B M H e j) (slots e M)).filter
      (fun z => z.2.1 ∈ A ∧ z.2.2 ∈ Z)).card

/-- **Accounting for the difference between raw and accepted marks.** Suppose the available
catalogue is eligible, $A\subseteq H\cap X$, and the root survives. The number of promoted marks
is at most the raw slot hits. Their difference is bounded by the sum of rejected marks, hits with
a distinct outside blocker, dummy-sibling losses, shared-mark witnesses and marked higher-conflict
counts of sizes three and four completed in $X$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem bound {V C : Type*} [DecidableEq V] [DecidableEq C] (B M H A Z X : Finset (Label V C))
    (hel : Eligible (chart V C).support (system B) M H) (hA : A ⊆ H) (hX : A ⊆ X)
    (e : Label V C) (j : ℕ) :
    let J := stratum B M H e j
    let T := slots e M
    let s := (chart V C).support
    let F := system B
    let K := killers s F M H
    let O := fun U => outside K e (T U)
    let N := accepted s F M A
    let L := live s F M H N Z
    let I₀ := MarkedHigher.tags J T
    let raw := ∑ U ∈ J, ((T U ∩ A).card : ℝ)
    let prom := ∑ U ∈ J, ((promoted (T U) N L).card : ℝ)
    let rej := ∑ U ∈ J, ((T U ∩ (A \ N)).card : ℝ)
    let sing := ∑ U ∈ J, ((IncomingPair.failed (T U) (O U) A).card : ℝ)
    let sh := ((PickedCharge.shared B M H N e j).card : ℝ)
    let rest := ∑ k ∈ ({3,4} : Finset ℕ), count I₀ (high B M H k) (fun _ => 1) X
    e ∈ L → prom ≤ raw ∧ raw ≤ prom + rej + sing + dummy B M H A Z e j + sh + rest := by
  classical
  intro J T s F K O N L I₀ raw prom rej sing sh rest he
  have hN : N ⊆ A := accepted_subset ..
  have eroot := live_no_hit s F M H N Z he
  let PA := copies J (fun U => T U ∩ A)
  let PS := copies J (fun U => promoted (T U) N L)
  let R := copies J (fun U => T U ∩ (A \ N))
  let D := copies J (fun U => IncomingPair.failed (T U) (O U) A)
  let dums := I₀.filter fun z => z.2.1 ∈ A ∧ z.2.2 ∈ Z
  let pr (z : MarkedHigher.Tag (Label V C)) := (z.1,z.2.1)
  let Y (k : ℕ) := I₀.filter fun z => ∃ Q ∈ high B M H k z, Q ⊆ X
  let shared := PickedCharge.shared B M H N e j
  have ycap (k : ℕ) : ((Y k).card : ℝ) ≤ count I₀ (high B M H k) (fun _ => 1) X := by
    unfold count
    simp only [one_mul]
    rw [show (Y k).card = ∑ z ∈ I₀, (if ∃ Q ∈ high B M H k z, Q ⊆ X then 1 else 0) from
      (sum_boole ..).symm]
    push_cast
    apply sum_le_sum
    intro z _
    split
    · rename_i h; obtain ⟨Q,hQ,hx⟩ := h
      exact_mod_cast card_pos.mpr (show ((high B M H k z).filter (· ⊆ X)).Nonempty from
        ⟨Q,mem_filter.mpr ⟨hQ,hx⟩⟩)
    · exact Nat.cast_nonneg _
  let lost := (PS ∪ R) ∪ D ∪ dums.image pr ∪ shared ∪ (Y 3).image pr ∪ (Y 4).image pr
  have sub : PA ⊆ lost := by
    rintro ⟨U,g⟩ hp
    obtain ⟨hJ,ht⟩ := mem_copies.mp hp
    obtain ⟨hg,ha⟩ := mem_inter.mp ht
    have hTU : T U ⊆ H := (mem_filter.mp hJ).2.2.2
    simp only [lost,mem_union]
    by_cases hn : g ∈ N
    case neg =>
      have hh : (U,g) ∈ R := mem_copies.mpr ⟨hJ,mem_inter.mpr ⟨hg,mem_sdiff.mpr ⟨ha,hn⟩⟩⟩
      exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hh))))))
    by_cases keep : (T U).erase g ⊆ L
    case pos =>
      have hh : (U,g) ∈ PS := mem_copies.mpr ⟨hJ,mem_filter.mpr ⟨mem_inter.mpr ⟨hg,hn⟩,keep⟩⟩
      exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hh))))))
    obtain ⟨b,hb,notLive⟩ := not_subset.mp keep
    have bs := (mem_erase.mp hb).2
    have bg := (mem_erase.mp hb).1
    have zI : (U,g,b) ∈ I₀ := MarkedHigher.mem_tags.mpr ⟨hJ,hg,bs,bg.symm⟩
    have shrd (S : Finset (Label V C)) (hs : S ∈ F) (hbS : b ∈ S) (hgS : g ∈ S)
        (ss : S.erase b ⊆ M ∪ N) :
        (U,g) ∈ shared := PickedCharge.mem_shared.mpr ⟨hJ,hg,hn,b,hb,S,hs,hbS,hgS,ss⟩
    have higher (k : ℕ) (h3 : 3 ≤ k) {Q : Finset (Label V C)}
        (hQ : Q ∈ FiniteNibble.residual F M H k)
        (hbQ : b ∈ Q) (ss : Q.erase b ⊆ N) : (U,g) ∈ shared ∨ (U,g) ∈ (Y k).image pr := by
      by_cases inside : g ∈ Q
      · obtain ⟨S,hS,eq⟩ := mem_image.mp (mem_filter.mp hQ).1
        have inc : Q ⊆ S := eq ▸ sdiff_subset
        refine Or.inl (shrd S hS (inc hbQ) (inc inside) ?_)
        intro f hf
        by_cases old : f ∈ M
        · exact mem_union_left _ old
        · exact mem_union_right _ (ss (mem_erase.mpr ⟨(mem_erase.mp hf).1,
            eq ▸ mem_sdiff.mpr ⟨(mem_erase.mp hf).2,old⟩⟩))
      · apply Or.inr (mem_image.mpr ⟨(U,g,b),mem_filter.mpr ⟨zI,?_⟩,rfl⟩)
        refine ⟨insert g (Q.erase b),?_,insert_subset (hX ha) (ss.trans (hN.trans hX))⟩
        have hf : Q ∈ ResidualProfile.family s F M H k := mem_biUnion.mpr ⟨b,hTU bs,by
          simp only [SurvivalProxy.wit,ite_eq_right (show k ≠ 2 by omega),mem_filter];
          exact ⟨hQ,hbQ⟩⟩
        exact mem_image.mpr ⟨Q.erase b,mem_filter.mpr
            ⟨mem_image.mpr ⟨Q,mem_filter.mpr ⟨hf,hbQ⟩,rfl⟩,
          fun h => inside (mem_erase.mp h).2⟩,rfl⟩
    rcases classify_loss s (fun _ h => uniform B h) hel (hN.trans hA) (hTU bs) notLive with
      hz | ⟨f,hK,hf⟩ | x2 | x3
    · have hh : (U,g) ∈ dums.image pr := mem_image.mpr ⟨(U,g,b),mem_filter.mpr ⟨zI,ha,hz⟩,rfl⟩
      exact (Or.inl (Or.inl (Or.inl (Or.inr hh))))
    · by_cases eq : f = g
      · subst f
        have mat : Matching s U := by
          have sq : IsSquare U := (mem_filter.mp (mem_filter.mp hJ).1).2
          obtain ⟨_,_,_,_,_,_,h,_⟩ := sq; exact h
        have dis := mat b (mem_erase.mp (mem_sdiff.mp bs).1).2
            g (mem_erase.mp (mem_sdiff.mp hg).1).2 bg
        simp only [killers,mem_filter] at hK
        have hp := (hK.2.resolve_left bg.symm).resolve_left (not_not_intro dis)
        obtain ⟨S,hS,eq⟩ := mem_image.mp (mem_filter.mp hp).1
        have inc : ({b,g} : Finset _) ⊆ S := eq ▸ sdiff_subset
        have sharedHit := shrd S hS (inc (mem_insert_self ..))
            (inc (mem_insert_of_mem (mem_singleton_self _)))
          (fun x hx => by
            by_cases hm : x ∈ M
            · exact mem_union_left _ hm
            · have hg' := ((mem_insert.mp
                (eq ▸ mem_sdiff.mpr ⟨(mem_erase.mp hx).2,hm⟩)).resolve_left
                (mem_erase.mp hx).1)
              exact mem_union_right _ (mem_singleton.mp hg' ▸ hn))
        exact (Or.inl (Or.inl (Or.inr sharedHit)))
      · have ho : f ∈ O U := mem_sdiff.mpr
          ⟨mem_biUnion.mpr ⟨b,bs,hK⟩,fun h => disjoint_left.mp eroot h hf⟩
        have hh : (U,g) ∈ D := mem_copies.mpr ⟨hJ,mem_filter.mpr ⟨ht,f,mem_inter.mpr ⟨ho,hN hf⟩,eq⟩⟩
        exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hh)))))
    · simp only [FiniteNibble.extra,mem_filter] at x2
      obtain ⟨_,Q,hQ,mQ,sQ⟩ := x2
      exact (higher 3 (by decide) hQ mQ sQ).elim (fun hh => (Or.inl (Or.inl (Or.inr hh))))
        (fun hh => (Or.inl (Or.inr hh)))
    · simp only [FiniteNibble.extra,mem_filter] at x3
      obtain ⟨_,Q,hQ,mQ,sQ⟩ := x3
      exact (higher 4 (by decide) hQ mQ sQ).elim (fun hh => (Or.inl (Or.inl (Or.inr hh))))
        (fun hh => (Or.inr hh))
  have hbound : lost.card ≤ PS.card + R.card + D.card + dums.card + shared.card
      + (Y 3).card + (Y 4).card := by
    have step {X Y : Finset (Finset (Label V C) × Label V C)} {x y : ℕ}
        (hx : X.card ≤ x) (hy : Y.card ≤ y) : (X ∪ Y).card ≤ x+y :=
      (card_union_le ..).trans (Nat.add_le_add hx hy)
    exact step (step (step (step (step (step le_rfl le_rfl) le_rfl) card_image_le) le_rfl)
      card_image_le) card_image_le
  have total := (card_le_card sub).trans hbound
  have hs : PA.card ≤ PS.card + R.card + D.card + (dummy B M H A Z e j)
      + shared.card + (Y 3).card + (Y 4).card := total
  constructor
  · apply sum_le_sum
    intro U h; exact_mod_cast promotions_le (T U) A N L hN
  · have hreal : (PA.card : ℝ) ≤ PS.card + R.card + D.card + (dummy B M H A Z e j)
      + shared.card + (Y 3).card + (Y 4).card := by exact_mod_cast hs
    simp only [PA,PS,R,D,copies_card,Nat.cast_sum] at hreal
    have eq : rest = count I₀ (high B M H 3) (fun _ => 1) X
        + count I₀ (high B M H 4) (fun _ => 1) X := by
      dsimp [rest]; norm_num [sum_insert]
    rw [eq]
    linarith only [hreal,ycap 3,ycap 4]

end IncomingCharge

attribute [inherit_doc IncomingCharge.dummy] IncomingCharge.dummy.eq_1

end FourFiveColouring
