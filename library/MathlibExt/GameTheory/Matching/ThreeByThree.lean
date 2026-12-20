/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import MathlibExt.GameTheory.Matching.ProposerOptimal
import Mathlib.Tactic

/-!
# A three-by-three market solved from both proposing sides

**Different proposal histories give the same unique stable matching.**
Each side has three participants, indexed from zero. All six lists are complete and strict;
the reports are the same preferences used to test stability. Deferred acceptance from A or
from B yields the pairs $(0,1),(1,2),(2,0)$ in A–B order. Even allowing singles, no other
stable assignment exists for these lists.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.1, pp. 188–189, supplies the six lists and
asks for both outputs. The anonymized calculations and uniqueness proof are given here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.ThreeByThree

open MathlibExt.Order MathlibExt.GameTheory.Matching.RuralHospitals Finset

/-- **Ranks in the two reported preference tables.**
The Boolean selects side A (`true`) or B (`false`); $i,j\in\{0,1,2\}$ index a participant
on that side and a candidate across the market. Rank zero means favorite and rank two last.
Rows and columns use the order in which the respective participants are listed in the
exercise. All candidates are acceptable, and no report differs from true preferences.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.1, pp. 188–189, for the six strict lists;
the side labels and zero-based ranks are the encoding used here. -/
def rank (aSide : Bool) : Fin 3 → Fin 3 → ℕ :=
  if aSide then ![![0, 1, 2], ![1, 0, 2], ![1, 0, 2]]
  else ![![2, 1, 0], ![0, 1, 2], ![1, 2, 0]]

private theorem injective_rank (s : Bool) (i : Fin 3) : Function.Injective (rank s i) := by
  intro x y; revert s i x y; decide

/-- **Strict orders with being single last.**
For each participant $i$ on side A or B, every listed partner on the other side is preferred
to remaining single. Between two partners the smaller numerical rank is preferred. These
are the reported and true orders throughout this fixed three-by-three instance.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, §10.1, p. 180, gives the acceptability convention, and
Exercise 10.1, pp. 188–189, gives the lists. Their strict-order encoding is defined here. -/
def prefs (aSide : Bool) (i : Fin 3) : StrictTotalOrder (Option (Fin 3)) :=
  withSingleLast {
    lt := fun x y => rank aSide i x < rank aSide i y
    irrefl := fun _ => Nat.lt_irrefl _
    trans := Nat.lt_trans
    total := by
      intro x y h; exact lt_or_gt_of_ne (fun e => h (injective_rank aSide i e)) }

private abbrev Offers := Finset (Fin 3 × Fin 3)

private abbrev displaced (s : Bool) (P : Offers) (i j : Fin 3) :=
  ∃ t : Fin 3, (t, j) ∈ P ∧ rank (!s) j t < rank (!s) j i

/-- **Cumulative proposals after simultaneous deferred-acceptance rounds.**
For the reported three-by-three market, start with no offers. Each additional round retains
earlier proposals and adds a pair when every more preferred candidate has already received
and rejected that proposer's offer. A candidate rejects an offer when a strictly preferred
one is available. In an ordered pair the first coordinate is always the proposer, which is
from A for `true` and from B for `false`. The round index is any natural number.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, §10.2, p. 181, describes deferred acceptance.
Exercise 10.1, pp. 188–189, supplies the profile. The cumulative trace is defined here. -/
def offersAfter (s : Bool) : ℕ → Finset (Fin 3 × Fin 3)
  | 0 => ∅
  | n + 1 =>
    let P := offersAfter s n
    P ∪ univ.filter fun z => ∀ j, rank s z.1 j < rank s z.1 z.2 →
      (z.1, j) ∈ P ∧ ∃ t : Fin 3, (t, j) ∈ P ∧ rank (!s) j t < rank (!s) j z.1

private theorem reject_bridge (s : Bool) (P : Offers) (i j : Fin 3) :
    rejects (prefs (!s)) (↑P) i j ↔ displaced s P i j := by
  simp [rejects, prefs, withSingleLast, displaced]

private theorem step_rule (s : Bool) (P : Offers) (i j : Fin 3) :
    (i, j) ∈ proposalStep (prefs s) (prefs (!s)) ↑P ↔
      ∀ v, rank s i v < rank s i j → displaced s P i v := by
  change True ∧ (∀ v, rank s i v < rank s i j → rejects (prefs (!s)) ↑P i v) ↔ _
  simp only [true_and, reject_bridge]

private theorem reached (s : Bool) (n : ℕ) :
    (↑(offersAfter s n) : Set (Fin 3 × Fin 3)) ⊆ proposals (prefs s) (prefs (!s)) := by
  induction n with
  | zero => simp [offersAfter]
  | succ n ih =>
    rintro ⟨i, j⟩ h
    rcases mem_union.mp h with old | fresh
    · exact ih old
    · change (i, j) ∈ (proposalStep (prefs s) (prefs (!s))).lfp
      rw [← (proposalStep (prefs s) (prefs (!s))).map_lfp]
      apply (proposalStep (prefs s) (prefs (!s))).monotone ih
      exact (step_rule s _ i j).mpr fun v hv => ((mem_filter.mp fresh).2 v hv).2

private def lastOffers (aSide : Bool) : Offers :=
  if aSide then {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1)}
  else {(0, 2), (1, 0), (2, 0), (2, 1), (2, 2)}

private def steps (aSide : Bool) : ℕ := if aSide then 5 else 3

private theorem ends (s : Bool) : offersAfter s (steps s) = lastOffers s := by cases s <;> decide

private theorem fixed (s : Bool) : proposalStep (prefs s) (prefs (!s)) ↑(lastOffers s) =
    (↑(lastOffers s) : Set (Fin 3 × Fin 3)) := by
  ext ⟨i, j⟩; rw [step_rule]; change _ ↔ (i, j) ∈ lastOffers s
  revert s i j; decide

private theorem final_set (s : Bool) :
    proposals (prefs s) (prefs (!s)) = (↑(lastOffers s) : Set (Fin 3 × Fin 3)) := by
  apply Set.Subset.antisymm ((proposalStep _ _).lfp_le_fixed (fixed s))
  rw [← ends]; exact reached s _

/-- **Partners in the proposed assignment.**
The bijection sends the three A indices $0,1,2$ to the B indices $1,2,0$ in order; its
inverse sends B indices $0,1,2$ to A indices $2,0,1$. This specifies an actual matching,
not just two independent lists of preferred partners.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.1, pp. 188–189, asks for the assignments;
this candidate and its inverse are calculated here. -/
def assignment : Fin 3 ≃ Fin 3 where
  toFun := ![1, 2, 0]
  invFun := ![2, 0, 1]
  left_inv := by decide
  right_inv := by decide

private theorem computed (s : Bool) : proposalMatching (prefs s) (prefs (!s)) =
    (if s then assignment else assignment.symm).toPEquiv := by
  apply PEquiv.ext; intro i
  rw [Equiv.toPEquiv_apply, proposalMatching_eq_some_iff, final_set, reject_bridge]
  change (i, _) ∈ lastOffers s ∧ _
  revert s i; decide

/-- **Both proposer-optimal outputs for the three-by-three profile.**
With the fixed complete lists and being single last, A-proposing deferred acceptance assigns
B partners $1,2,0$ to A participants $0,1,2$, respectively. Reversing the proposing side
gives the inverse assignment, hence the same pairs. These are outputs of the proposal
fixed-point matching operator for the given reports, not conjectures from the rank table.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.1, pp. 188–189, asks for the outputs with
either side proposing. The two computations and their fixed-point certificates are proved here. -/
theorem both_outputs : proposalMatching (prefs true) (prefs false) = assignment.toPEquiv ∧
    proposalMatching (prefs false) (prefs true) = assignment.symm.toPEquiv :=
  ⟨computed true, computed false⟩

/-- **How the submitted offers differ between the two runs.**
For the fixed complete lists on three participants per side, A-proposing has cumulative
offer counts $3,4,5,6,7$ after the first five rounds. B-proposing has counts $3,4,5$ after
three rounds. In each case one more round adds no pair. Counts refer to distinct offers
ever made, not just the currently held offers.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.1, pp. 188–189, asks for the two outputs.
The intermediate round counts and the stopping checks are computed here. -/
theorem round_counts : [1, 2, 3, 4, 5].map (fun k => (offersAfter true k).card) = [3, 4, 5, 6, 7] ∧
    [1, 2, 3].map (fun k => (offersAfter false k).card) = [3, 4, 5] ∧
    offersAfter true 6 = offersAfter true 5 ∧ offersAfter false 4 = offersAfter false 3 := by decide

/-- **Pair-by-pair blocking check for the assignment.**
With the six fixed lists serving as true preferences, the A participants prefer a change
in the pairs $(0,0),(1,0),(1,1),(2,1)$, written in A–B order. The B participants prefer
a change in $(0,2),(2,2)$. These lists exhaust all pairs satisfying the respective strict
comparisons and are disjoint. Every participant prefers its assigned partner to remaining
single, so the assignment is stable also in the model admitting unmatched participants.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, §10.1, p. 180, for blocking, and Exercise 10.1,
pp. 188–189, for the lists. Both complete sets of strict improvements are computed here. -/
theorem blocking_check :
    ((univ : Finset (Fin 3 × Fin 3)).filter fun z =>
      rank true z.1 z.2 < rank true z.1 (assignment z.1)) =
      {(0, 0), (1, 0), (1, 1), (2, 1)} ∧
    ((univ : Finset (Fin 3 × Fin 3)).filter fun z =>
      rank false z.2 z.1 < rank false z.2 (assignment.symm z.2)) =
      {(0, 2), (2, 2)} ∧ IsStableSingle (prefs true) (prefs false) assignment.toPEquiv := by
  refine ⟨by decide, by decide, fun _ => id, fun _ => id, ?_⟩
  change ∀ i j, ¬ (rank true i j < rank true i (assignment i) ∧
    rank false j i < rank false j (assignment.symm j))
  decide

/-- **The two-sided assignment is the only stable one for these lists.**
For the stated three-by-three profile, let $\nu$ be any partial one-to-one assignment from A
to B, allowing singles. It is stable for the true strict preferences, including individual
rationality, exactly when it is the full bijection $0\mapsto1,1\mapsto2,2\mapsto0$. This
is a statement about one profile, not about all three-by-three markets or changed reports.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.1, pp. 188–189, asks for the two proposing
directions. Uniqueness among partial stable matchings is deduced here from their agreement
and the proposer-optimal and receiver-pessimal properties of deferred acceptance. -/
theorem unique_stable (ν : Fin 3 ≃. Fin 3) :
    IsStableSingle (prefs true) (prefs false) ν ↔ ν = assignment.toPEquiv := by
  refine ⟨fun h => ?_, fun eq => eq ▸ blocking_check.2.2⟩
  have eq : ν.symm = assignment.toPEquiv.symm := by
    apply PEquiv.ext; intro j
    have low := proposalMatching_receiver_pessimal h j
    have high := proposalMatching_swap_woman_optimal h j
    rw [both_outputs.1] at low
    rw [both_outputs.2, Equiv.toPEquiv_symm] at high
    exact Classical.byContradiction fun neq => ((prefs false j).total neq).elim high low
  exact congrArg PEquiv.symm eq

end MathlibExt.GameTheory.Matching.ThreeByThree
