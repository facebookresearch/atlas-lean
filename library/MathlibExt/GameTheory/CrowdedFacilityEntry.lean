/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-! # Counting pure entry equilibria in an optional facility -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CrowdedFacilityEntry

open Finset

/-- **Stable facility participation.** Each person either stays out for payoff zero or
enters a shared facility. With $k$ entrants, entrant $i$ obtains $v_i-c(k)$, where $v_i$
is its fixed individual benefit. A nonentrant who joins would face $c(k+1)$. A set is
stable if no participant or nonparticipant strictly improves by switching its own decision.
Indifference allows either decision.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.4.1, pp. 85–86, describes congestion costs
from shared usage. This single optional facility is defined here. -/
def Stable {I : Type*} (v : I → ℝ) (c : ℕ → ℝ) (S : Finset I) :=
  (∀ i ∈ S, c S.card ≤ v i) ∧ ∀ i ∉ S, v i ≤ c (S.card + 1)

/-- **Number of equilibrium entrant sets at a given load.** Fix a target occupancy $k$
and nondecreasing facility cost. People with $v_i>c(k+1)$ are mandatory; those with
$v_i≥c(k)$ are eligible. The former set $H$ is contained in the latter set $A$. Exactly
the $k$-element subsets between $H$ and $A$ are equilibria. If $|H|>k$ there are none;
otherwise their number is $\binom{|A\setminus H|}{k-|H|}$, interpreted as zero if too
few optional entrants are available. The count includes exact ties at either boundary.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.4.1, pp. 85–86, illustrates congestion
costs. The fixed-load equilibrium classification and binomial count are proved here. -/
theorem count {I : Type*} [Fintype I] [DecidableEq I] (v : I → ℝ) (c : ℕ → ℝ)
    (mono : Monotone c) (k : ℕ) : let H := univ.filter fun i => c (k + 1)<v i
    let A := univ.filter fun i => c k ≤ v i
    let E := (univ.powersetCard k).filter (fun S => decide (∀ i ∈ S, c k ≤ v i) ∧
      decide (∀ i ∈ univ\S, v i ≤ c (k + 1)))
    H ⊆ A ∧ (∀ S, S ∈ E ↔ S.card=k ∧ Stable v c S) ∧
      E.card=(if H.card ≤ k then (A\H).card.choose (k - H.card) else 0) := by
  classical
  intro H A E
  have ha : H ⊆ A := fun i h => mem_filter.mpr ⟨mem_univ _,
    (mono (Nat.le_succ k)).trans (mem_filter.mp h).2.le⟩
  have between (S : Finset I) : S ∈ E ↔ S.card=k ∧ H ⊆ S ∧ S ⊆ A := by
    dsimp [E]; simp only [mem_filter, mem_powersetCard, subset_univ, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨size, low, up⟩; refine ⟨size, ?_, fun i h => mem_filter.mpr ⟨mem_univ _, low i h⟩⟩
      intro i h; by_contra out; exact (not_lt.mpr (up i (by simp [out]))) (mem_filter.mp h).2
    · rintro ⟨size, inH, inA⟩; refine ⟨size, fun i h => (mem_filter.mp (inA h)).2, ?_⟩
      intro i h; apply le_of_not_gt; intro g
      exact (mem_sdiff.mp h).2 (inH (mem_filter.mpr ⟨mem_univ _, g⟩))
  refine ⟨ha, ?_, ?_⟩
  · intro S; rw [between]; constructor
    · rintro ⟨size, inH, inA⟩; refine ⟨size, ?_, ?_⟩
      · intro i h; rw [size]; exact (mem_filter.mp (inA h)).2
      · intro i h; rw [size]
        exact le_of_not_gt fun bad => h (inH (mem_filter.mpr ⟨mem_univ _, bad⟩))
    · rintro ⟨size, low, up⟩; rw [size] at low up
      exact ⟨size, fun i h => by by_contra no; exact (not_lt.mpr (up i no)) (mem_filter.mp h).2,
        fun i h => mem_filter.mpr ⟨mem_univ _, low i h⟩⟩
  · split_ifs with fit
    · let F := (A\H).powersetCard (k - H.card)
      have bij : E.card=F.card := by
        apply card_bij' (fun S _ => S\H) (fun T _ => T ∪ H)
        · intro S hs; obtain ⟨size, inH, inA⟩ := (between S).1 hs
          apply mem_powersetCard.mpr; refine ⟨?_, ?_⟩
          · intro i hi; have v := mem_sdiff.mp hi; exact mem_sdiff.mpr ⟨inA v.1, v.2⟩
          · rw [card_sdiff_of_subset inH, size]
        · intro T ht; obtain ⟨sub, size⟩ := mem_powersetCard.mp ht
          have dis : Disjoint T H := disjoint_left.mpr fun i it ih => (mem_sdiff.mp (sub it)).2 ih
          apply (between _).2; rw [card_union_of_disjoint dis, size]
          exact ⟨by omega, subset_union_right, union_subset (sub.trans sdiff_subset) ha⟩
        · intro S hs; exact sdiff_union_of_subset ((between S).1 hs).2.1
        · intro T ht; have sub := (mem_powersetCard.mp ht).1
          ext i; simp only [mem_sdiff, mem_union]; by_cases hi : i ∈ H
          · have out : i ∉ T := fun e => (mem_sdiff.mp (sub e)).2 hi; simp [hi, out]
          · simp [hi]
      rw [bij]; exact card_powersetCard ..
    · apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr
      intro S hs; obtain ⟨size, inH, _⟩ := (between S).1 hs; exact fit (size ▸ card_le_card inH)

/-- **With strictly increasing cost, equilibrium occupancies differ by at most one.** If facility
cost increases strictly with the number of participants, any two pure equilibrium entrant sets
have counts at most one apart. If a second equilibrium has exactly one more entrant than a first
one, every newcomer between those equilibria has benefit exactly equal to the larger occupancy
cost. In particular, different equilibrium loads require a boundary indifference.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.4.1, pp. 85–86, gives a congestion model.
The load-gap and indifference conclusions for optional entry are proved here. -/
theorem adjacent {I : Type*} (v : I → ℝ) (c : ℕ → ℝ) (strict : StrictMono c)
    (S T : Finset I) (hs : Stable v c S) (ht : Stable v c T) :
    T.card ≤ S.card + 1 ∧ (T.card=S.card + 1 → ∀ i ∈ T, i ∉ S → v i=c T.card) := by
  constructor
  · by_contra! gap
    obtain ⟨i, it, is'⟩ := exists_mem_notMem_of_card_lt_card (by omega : S.card<T.card)
    linarith [strict gap, hs.2 i is', ht.1 i it]
  · intro eq i it is'; exact le_antisymm (eq ▸ hs.2 i is') (ht.1 i it)

end MathlibExt.GameTheory.CrowdedFacilityEntry
