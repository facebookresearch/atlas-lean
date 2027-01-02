/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Medians for symmetric-difference distance

Each coordinate of a finite-set profile votes independently. A strict majority forces a
coordinate into every median, a strict minority excludes it, and a tie leaves it free.
-/

@[expose] public section

namespace Finset

open scoped symmDiff

variable {ι α : Type*} [Fintype ι] [DecidableEq α]

/-- For a finite indexed family of finite sets, the total distance to `S` is the sum of the
cardinalities of the symmetric differences with `S`, counting repeated observations separately.
Sources: Dong, Fernández-Baca and McMorris, *Constructing majority-rule supertrees* (2010),
Preliminaries, equation (1) and the definition of distance to a profile. -/
def symmDiffScore (P : ι → Finset α) (S : Finset α) : ℕ := ∑ i, (S ∆ P i).card

/-- For finite voters and a finite ground type, the strict majority contains precisely the
coordinates occurring in more than half the indexed finite sets; ties are excluded.
Sources: Dong, Fernández-Baca and McMorris, *Constructing majority-rule supertrees* (2010),
Preliminaries (majority splits), generalized here to finite sets. -/
def strictMajority [Fintype α] (P : ι → Finset α) : Finset α :=
  univ.filter fun x => Fintype.card ι < 2 * (univ.filter fun i => x ∈ P i).card

private def voteCost (P : ι → Finset α) (S : Finset α) (x : α) : ℕ :=
  if x ∈ S then (univ.filter fun i => x ∉ P i).card else (univ.filter fun i => x ∈ P i).card

private theorem score_eq [Fintype α] (P : ι → Finset α) (S : Finset α) :
    symmDiffScore P S = ∑ x, voteCost P S x := by
  simp only [symmDiffScore, card_eq_sum_ite (subset_univ _)]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_boole]
  by_cases hx : x ∈ S <;> simp [voteCost, mem_symmDiff, hx]

/-- For finite voters and coordinates, the total symmetric-difference distance to `S` is the
sum of the coordinate costs: one pays for the absences of each included coordinate and the
presences of each omitted one.
Sources: Dong, Fernández-Baca and McMorris, *Constructing majority-rule supertrees* (2010),
equation (1); the coordinate decomposition is derived here. -/
theorem symmDiffScore_eq_sum [Fintype α] (P : ι → Finset α) (S : Finset α) :
    symmDiffScore P S = ∑ x, if x ∈ S then (univ.filter fun i => x ∉ P i).card
      else (univ.filter fun i => x ∈ P i).card := score_eq P S

private theorem vote_min [Fintype α] (P : ι → Finset α) (S : Finset α) (x : α) :
    voteCost P (strictMajority P) x ≤ voteCost P S x := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun i => x ∈ P i)
  simp only [card_univ] at h
  simp only [voteCost, strictMajority, mem_filter, mem_univ, true_and]
  split_ifs <;> omega

/-- For finite voters and coordinates, the strict majority minimizes total symmetric-difference
cardinality among all finite sets, including when there are ties.
Sources: Dong, Fernández-Baca and McMorris, *Constructing majority-rule supertrees* (2010),
Preliminaries (median characterization), in the coordinate form proved here. -/
theorem strictMajority_minimizes [Fintype α] (P : ι → Finset α) (S : Finset α) :
    symmDiffScore P (strictMajority P) ≤ symmDiffScore P S := by
  simpa only [score_eq] using (sum_le_sum (s := univ) fun x _ => vote_min P S x)

/-- For finite voters and coordinates, a candidate minimizes total symmetric-difference
cardinality iff it includes every strict majority and includes no strict minority. Tied
coordinates are unconstrained.
Sources: Dong, Fernández-Baca and McMorris, *Constructing majority-rule supertrees* (2010),
Preliminaries (median trees); the description of all tied coordinates is derived here. -/
theorem symmDiffScore_minimal_iff [Fintype α] (P : ι → Finset α) (S : Finset α) :
    (∀ T, symmDiffScore P S ≤ symmDiffScore P T) ↔
      strictMajority P ⊆ S ∧ ∀ x ∈ S, Fintype.card ι ≤ 2 * (univ.filter fun i => x ∈ P i).card := by
  have eqv : (∀ T, symmDiffScore P S ≤ symmDiffScore P T) ↔
      ∀ x, voteCost P (strictMajority P) x = voteCost P S x := by
    constructor
    · intro h
      have he := le_antisymm (strictMajority_minimizes P S) (h _)
      simp only [score_eq] at he
      exact fun x => (sum_eq_sum_iff_of_le (fun y _ => vote_min P S y)).mp he x (mem_univ x)
    · intro h T
      have he : symmDiffScore P (strictMajority P) = symmDiffScore P S := by
        simp only [score_eq]; exact sum_congr rfl fun x _ => h x
      exact he ▸ strictMajority_minimizes P T
  rw [eqv, subset_iff, ← forall_and]
  refine forall_congr' fun x => ?_
  have counts := card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun i => x ∈ P i)
  rw [card_univ] at counts
  by_cases hx : x ∈ S <;> simp [voteCost, strictMajority, hx] <;> omega

end Finset
