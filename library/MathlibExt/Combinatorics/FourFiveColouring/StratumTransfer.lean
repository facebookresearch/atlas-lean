/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith

/-!
# One-round bounds for a stratum of partially selected tuples

A tuple in a fixed stratum has a set of still available coordinates. A promotion by one means
one coordinate was accepted and all its other available coordinates survived. The upper and
lower bounds separate rejected activations, blockers internal to the tuple, distinct activation
pairs and extra deletion causes. No independence or asymptotic estimates are assumed here.
-/

@[expose] public section

namespace FourFiveColouring

namespace StratumTransfer

open Finset

/-- **Promoted slots with surviving siblings.** Within a slot set $S$, keep each accepted $g\in S$
for which $S\setminus\{g\}$ lies wholly in the live set.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
def promoted {E : Type*} [DecidableEq E] (S accepted live : Finset E) : Finset E :=
  (S ∩ accepted).filter fun g => S.erase g ⊆ live

/- An internal blocker is an activated coordinate of the tuple that can kill a different
coordinate by itself. This counts ordered witness incidences, allowing overcounting. -/
private def internalHits {E : Type*} [DecidableEq E] (S A : Finset E) (K : E → Finset E) : ℕ :=
  ∑ g ∈ S ∩ A, ∑ h ∈ S.erase g, if g ∈ K h then 1 else 0

/- The part of the promotion loss charged to another, distinct activation. -/
private def distinctHits {E : Type*} [DecidableEq E] (S A : Finset E) (K : E → Finset E) : ℕ :=
  ∑ g ∈ S ∩ A, ∑ h ∈ S.erase g, ((K h).erase g ∩ A).card

/- Charges to other deletion causes, such as dummy thinning or the completion of a conflict
requiring at least two new activations. -/
private def extraHits {E : Type*} [DecidableEq E] (S A X : Finset E) : ℕ :=
  ∑ g ∈ S ∩ A, ∑ h ∈ S.erase g, if h ∈ X then 1 else 0

/-- **Promotions cannot outnumber raw hits.** If every accepted label belongs to the activation
set $A$, then the number of promoted slots in $S$ is at most $|S\cap A|$, for any live family.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem promotions_le {E : Type*} [DecidableEq E] (S A M live : Finset E) (hM : M ⊆ A) :
    (promoted S M live).card ≤ (S ∩ A).card := card_le_card fun _ h =>
  mem_inter.mpr ⟨(mem_inter.mp (mem_filter.mp h).1).1, hM (mem_inter.mp (mem_filter.mp h).1).2⟩

private theorem witness_charge {E : Type*} [DecidableEq E] (S A M live X : Finset E)
    (K : E → Finset E) (hloss : ∀ h ∈ S, h ∉ live → h ∈ X ∨ ∃ f ∈ K h, f ∈ A)
    (g : E) (hg : g ∈ S ∩ A) :
    1 ≤ (if g ∈ promoted S M live then 1 else 0) + (if g ∈ A \ M then 1 else 0) +
      ∑ h ∈ S.erase g, ((if g ∈ K h then 1 else 0) + ((K h).erase g ∩ A).card +
        (if h ∈ X then 1 else 0)) := by
  by_cases hM : g ∈ M
  · by_cases hkeep : S.erase g ⊆ live
    · have hp : g ∈ promoted S M live := mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp hg).1,hM⟩,
        hkeep⟩
      rw [ite_eq_left hp]
      omega
    · obtain ⟨h,hh,hn⟩ := not_subset.mp hkeep
      have low : 1 ≤ ((if g ∈ K h then 1 else 0) + ((K h).erase g ∩ A).card +
          (if h ∈ X then 1 else 0)) := by
        rcases hloss h (mem_erase.mp hh).2 hn with hx | ⟨f,hf,hA⟩
        · simp [hx]
        · by_cases hfg : f = g
          · subst f; rw [ite_eq_left hf]; omega
          · have hc := card_pos.mpr (show ((K h).erase g ∩ A).Nonempty from
              ⟨f,mem_inter.mpr ⟨mem_erase.mpr ⟨hfg,hf⟩,hA⟩⟩)
            omega
      have hsum := low.trans (single_le_sum (f := fun h => ((if g ∈ K h then 1 else 0) +
        ((K h).erase g ∩ A).card + (if h ∈ X then 1 else 0))) (fun _ _ => Nat.zero_le _) hh)
      omega
  · have hrej : g ∈ A \ M := mem_sdiff.mpr ⟨(mem_inter.mp hg).2,hM⟩
    rw [ite_eq_left hrej]
    omega

/- If `M ⊆ A` and every lost tuple member is either in `X` or has an activated blocker in
`K h`, the linear activation count exceeds the exact one-coordinate promotion count by at
most the sum of rejected, internal, distinct-hit and extra-cause charges. -/
private theorem promotion_lower {E : Type*} [DecidableEq E] (S A M live X : Finset E)
    (K : E → Finset E)
    (hM : M ⊆ A) (hloss : ∀ h ∈ S, h ∉ live → h ∈ X ∨ ∃ f ∈ K h, f ∈ A) :
    (S ∩ A).card ≤ (promoted S M live).card + ((S ∩ A) \ M).card + internalHits S A K +
      distinctHits S A K + extraHits S A X := by
  classical
  have h := sum_le_sum (s := S ∩ A) (fun g hg => witness_charge S A M live X K hloss g hg)
  have hp : (S ∩ A).filter (· ∈ promoted S M live) = promoted S M live := by
    ext g
    simp only [mem_filter]
    exact ⟨And.right, fun hh => ⟨mem_inter.mpr ⟨(mem_inter.mp (mem_filter.mp hh).1).1,
      hM (mem_inter.mp (mem_filter.mp hh).1).2⟩,hh⟩⟩
  have hr : (S ∩ A).filter (· ∈ A \ M) = (S ∩ A) \ M := by ext; simp; tauto
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, sum_add_distrib, sum_boole, hp, hr] at h
  unfold internalHits distinctHits extraHits
  simp only [sum_boole, Nat.cast_id]
  omega

/- A lower survival bound: absence of survival is witnessed by an extra cause or a single
activated blocker somewhere in the tuple. -/
private theorem survival_lower {E : Type*} [DecidableEq E] (S A live X : Finset E)
    (K : E → Finset E)
    (hloss : ∀ h ∈ S, h ∉ live → h ∈ X ∨ ∃ f ∈ K h, f ∈ A) :
    1 ≤ (if S ⊆ live then 1 else 0) + (S ∩ X).card + (S.biUnion K ∩ A).card := by
  by_cases h : S ⊆ live
  · rw [ite_eq_left h]; omega
  · obtain ⟨u,hu,hn⟩ := not_subset.mp h
    rcases hloss u hu hn with hx | ⟨f,hf,ha⟩
    · have pos := card_pos.mpr (show (S ∩ X).Nonempty from ⟨u,mem_inter.mpr ⟨hu,hx⟩⟩)
      omega
    · have pos := card_pos.mpr (show (S.biUnion K ∩ A).Nonempty from
        ⟨f,mem_inter.mpr ⟨mem_biUnion.mpr ⟨u,hu,hf⟩,ha⟩⟩)
      omega

/- A Bonferroni upper bound for full tuple survival using the union of blocker rows.
Rejected activations are charged separately; they need not remove their neighbours. -/
private theorem survival_upper {E : Type*} [DecidableEq E] (S A M live : Finset E)
    (K : E → Finset E)
    (hkill : ∀ h ∈ S, h ∈ live → Disjoint (K h) M) :
    (if S ⊆ live then 1 else 0) + (S.biUnion K ∩ A).card ≤ 1 +
      (S.biUnion K ∩ A).card.choose 2 + ((S.biUnion K ∩ A) \ M).card := by
  let U := S.biUnion K ∩ A
  by_cases hg : S ⊆ live
  · have hd : Disjoint U M := by
      rw [disjoint_left]
      intro f hf
      obtain ⟨h,hh,hf⟩ := mem_biUnion.mp (mem_inter.mp hf).1
      exact disjoint_left.mp (hkill h hh (hg hh)) hf
    change (if S ⊆ live then 1 else 0) + U.card ≤ 1 + U.card.choose 2 + (U \ M).card
    rw [ite_eq_left hg, sdiff_eq_self_of_disjoint hd]
    omega
  · rw [ite_eq_right hg, zero_add]
    have bound (m : ℕ) : m ≤ 1 + m.choose 2 := by
      cases m with
      | zero => omega
      | succ k => rw [Nat.choose_succ_succ, Nat.choose_one_right]; omega
    exact (bound _).trans (Nat.le_add_right ..)

/- If a tuple sends `k` coordinates to the matching, the selected subset is among the
`k`-subsets of activated tuple coordinates, regardless of how the other coordinates survived. -/
private theorem multi_upper {E : Type*} [DecidableEq E] (S A M live : Finset E)
    (hM : M ⊆ A) (k : ℕ) :
    (((S ∩ M).powersetCard k).filter (fun T => S \ T ⊆ live)).card ≤ (S ∩ A).card.choose k := by
  refine (card_filter_le ..).trans ?_
  rw [card_powersetCard]
  exact Nat.choose_le_choose _ (card_le_card (inter_subset_inter_left hM))

/- Sum the one-promotion sandwich with arbitrary nonnegative tuple weights. Each `S i` is
the currently available portion of tuple `i`; no assumptions on its size are needed. -/
private theorem weighted_promotion_sandwich {E I : Type*} [DecidableEq E] (J : Finset I)
    (S : I → Finset E)
    (w : I → ℝ) (hw : ∀ i ∈ J, 0 ≤ w i) (A M live X : Finset E) (K : E → Finset E)
    (hM : M ⊆ A) (hloss : ∀ i ∈ J, ∀ h ∈ S i, h ∉ live → h ∈ X ∨ ∃ f ∈ K h, f ∈ A) :
    0 ≤ (∑ i ∈ J, w i * ((S i ∩ A).card : ℝ)) -
      (∑ i ∈ J, w i * ((promoted (S i) M live).card : ℝ)) ∧
    (∑ i ∈ J, w i * ((S i ∩ A).card : ℝ)) - (∑ i ∈ J, w i * ((promoted (S i) M live).card : ℝ)) ≤
      ∑ i ∈ J, w i * ((((S i ∩ A) \ M).card + internalHits (S i) A K +
        distinctHits (S i) A K + extraHits (S i) A X : ℕ) : ℝ) := by
  constructor
  · apply sub_nonneg.mpr
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (by
      exact_mod_cast promotions_le (S i) A M live hM) (hw i hi)
  · rw [← sum_sub_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (hw i hi)
    apply sub_le_iff_le_add.mpr
    exact_mod_cast (show (S i ∩ A).card ≤ (((S i ∩ A) \ M).card + internalHits (S i) A K +
      distinctHits (S i) A K + extraHits (S i) A X) + (promoted (S i) M live).card by
      have h := promotion_lower (S i) A M live X K hM (hloss i hi); omega)

end StratumTransfer

end FourFiveColouring
