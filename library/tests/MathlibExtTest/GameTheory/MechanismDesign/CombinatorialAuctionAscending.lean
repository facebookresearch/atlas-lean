/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionAscending
import Mathlib.Tactic.NormNum

namespace MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction

open AscendingAuction Finset

private theorem unitBundles (T : Finset Unit) : T = ∅ ∨ T = {()} := by
  revert T
  decide

/-- A bidder who values the single item at `a`. -/
private noncomputable def single (a : ℝ) (S : Finset Unit) : ℝ := if () ∈ S then a else 0

private theorem single_eq_sum (a : ℝ) : single a = fun S => ∑ _j ∈ S, a := by
  funext S
  rcases unitBundles S with rfl | rfl <;> simp [single]

private theorem single_isGrossSubstitutes (a : ℝ) : IsGrossSubstitutes (single a) := by
  rw [single_eq_sum]
  exact isGrossSubstitutes_sum fun _ => a

private theorem single_monotone {a : ℝ} (ha : 0 ≤ a) : Monotone (single a) := by
  intro S T hST
  rcases unitBundles S with rfl | rfl <;> rcases unitBundles T with rfl | rfl <;>
    simp_all [single]

/-- Bidder `true` values the item at `1`, bidder `false` at `6 / 5`. -/
private noncomputable def bids (i : Bool) : Finset Unit → ℝ := single (if i then 1 else 6 / 5)

private theorem bids_isGrossSubstitutes (i : Bool) : IsGrossSubstitutes (bids i) :=
  single_isGrossSubstitutes _

private theorem bids_monotone (i : Bool) : Monotone (bids i) :=
  single_monotone (by cases i <;> norm_num)

private theorem bids_empty (i : Bool) : bids i ∅ = 0 := by simp [bids, single]

/-- The state after bidder `true` takes the item at `ε = 1`. -/
private def afterTrue : State Bool Unit := bid initial true {()}

private theorem afterTrue_held_true : afterTrue.held true = {()} := by simp [afterTrue, bid]

private theorem afterTrue_held_false : afterTrue.held false = ∅ := by
  simp [afterTrue, bid, initial]

private theorem afterTrue_ticks (j : Unit) : afterTrue.ticks j = 1 := by
  cases j
  simp [afterTrue, bid, initial]

-- At `ε = 1` the ask price `1` makes bidder `true` indifferent; taking the item is a legal bid.
example : Step bids 1 initial afterTrue := by
  refine ⟨true, {()}, fun T => ?_, empty_subset _, by simp [initial], rfl⟩
  rcases unitBundles T with rfl | rfl <;> norm_num [bids, single, askPrice, price, initial]

-- The other tie choice is legal too: bidder `false` may move first.
example : Step bids 1 initial (bid initial false {()}) := by
  refine ⟨false, {()}, fun T => ?_, empty_subset _, by simp [initial], rfl⟩
  rcases unitBundles T with rfl | rfl <;> norm_num [bids, single, askPrice, price, initial]

-- Bidding for nothing new is not a step, so the empty bundle cannot cycle.
example : ¬Step bids 1 initial initial := by
  rintro ⟨i, D, -, -, hne, h⟩
  have := congrArg (fun s => s.held i) h
  simp only [bid, initial, ite_true] at this
  exact hne (by simpa [initial] using this.symm)

-- After the first bid the auction stops: bidder `false` would pay `2 > 6 / 5`.
example : IsTerminal bids 1 afterTrue := by
  intro i T
  cases i <;> rcases unitBundles T with rfl | rfl <;>
    norm_num [bids, single, askPrice, price, afterTrue_held_true, afterTrue_held_false,
      afterTrue_ticks]

-- The invariant holds along this run.
example : Valid bids 1 afterTrue := by
  refine valid_of_step (by norm_num) bids_isGrossSubstitutes (valid_initial bids 1)
    ⟨true, {()}, fun T => ?_, empty_subset _, by simp [initial], rfl⟩
  rcases unitBundles T with rfl | rfl <;> norm_num [bids, single, askPrice, price, initial]

-- The terminal allocation is only an approximate equilibrium: at the public price `1`,
-- bidder `false` strictly prefers the item.
example : ¬IsWalrasian bids afterTrue.held (price 1 afterTrue) := by
  intro h
  have := h.demand false {()}
  norm_num [bids, single, price, afterTrue_held_false, afterTrue_ticks] at this

-- Its welfare loss `1 / 5` is positive and below the bound `ε * card M = 1`.
example : ∑ i, bids i (afterTrue.held i) + 1 / 5 =
    ∑ i, bids i ((fun i : Bool => if i then (∅ : Finset Unit) else {()}) i) := by
  norm_num [bids, single, afterTrue_held_true, afterTrue_held_false]

-- The general bound applies to the same run.
example (T : Bool → Finset Unit) (hT : Set.univ.PairwiseDisjoint T) :
    ∑ i, bids i (T i) ≤ ∑ i, bids i (afterTrue.held i) + 1 * Fintype.card Unit := by
  have hv : Valid bids 1 afterTrue := by
    refine valid_of_step (by norm_num) bids_isGrossSubstitutes (valid_initial bids 1)
      ⟨true, {()}, fun T => ?_, empty_subset _, by simp [initial], rfl⟩
    rcases unitBundles T with rfl | rfl <;> norm_num [bids, single, askPrice, price, initial]
  have ht : IsTerminal bids 1 afterTrue := by
    intro i T
    cases i <;> rcases unitBundles T with rfl | rfl <;>
      norm_num [bids, single, askPrice, price, afterTrue_held_true, afterTrue_held_false,
        afterTrue_ticks]
  exact sum_le_sum_held_add (by norm_num) hv ht T hT

-- Every price in a valid state is at most `∑ i, v i univ = 11 / 5`.
example : price 1 afterTrue () ≤ 11 / 5 := by
  have hv : Valid bids 1 afterTrue := by
    refine valid_of_step (by norm_num) bids_isGrossSubstitutes (valid_initial bids 1)
      ⟨true, {()}, fun T => ?_, empty_subset _, by simp [initial], rfl⟩
    rcases unitBundles T with rfl | rfl <;> norm_num [bids, single, askPrice, price, initial]
  have := price_le bids_empty bids_monotone hv ()
  have hsum : ∑ i, bids i univ = 11 / 5 := by norm_num [bids, single]
  exact hsum ▸ this

-- A finer increment also terminates, from the initial state, whatever the tie choices.
example : ∃ t, Relation.ReflTransGen (Step bids (1 / 10)) initial t ∧
    Valid bids (1 / 10) t ∧ IsTerminal bids (1 / 10) t :=
  exists_reachable_terminal (by norm_num) bids_empty bids_monotone bids_isGrossSubstitutes
    (valid_initial bids _)

example : WellFounded (fun t s : {s : State Bool Unit // Valid bids (1 / 10) s} =>
    Step bids (1 / 10) s.1 t.1) :=
  wellFounded_step (by norm_num) bids_empty bids_monotone

-- With no bidders the initial state is already terminal.
example (v : Empty → Finset Unit → ℝ) (ε : ℝ) : IsTerminal v ε (initial : State Empty Unit) :=
  fun i => i.elim

-- With no goods every valid state is terminal: the only bundle is empty.
example (v : Bool → Finset Empty → ℝ) (ε : ℝ) (s : State Bool Empty) : IsTerminal v ε s := by
  intro i T
  rw [Subsingleton.elim T (s.held i)]

/-! ### Two goods: an outbid bidder keeps a different item at an unchanged price -/

/-- Additive weights: bidder `false` values each good at `3`; bidder `true` values good `true`
at `5` and good `false` at `0`. -/
private noncomputable def twoW (i j : Bool) : ℝ := if i then (if j then 5 else 0) else 3

private noncomputable def twoV (i : Bool) (S : Finset Bool) : ℝ := ∑ j ∈ S, twoW i j

private theorem twoV_gs (i : Bool) : IsGrossSubstitutes (twoV i) := isGrossSubstitutes_sum (twoW i)

/-- Bidder `false` takes both goods at ask prices `(1, 1)`. -/
private def twoS1 : State Bool Bool := bid initial false univ

/-- Bidder `true` then takes good `true` from bidder `false` at ask price `2`. -/
private def twoS2 : State Bool Bool := bid twoS1 true {true}

private theorem twoStep1 : Step twoV 1 initial twoS1 := by
  refine ⟨false, univ, (mem_demand_sum_iff _ _ _).2 ⟨?_, ?_⟩, by simp [initial],
    by simp [initial], rfl⟩
  · intro j _
    cases j <;> norm_num [askPrice, price, initial, twoW]
  · intro j hj
    simp at hj

private theorem twoStep2 : Step twoV 1 twoS1 twoS2 := by
  refine ⟨true, {true}, (mem_demand_sum_iff _ _ _).2 ⟨?_, ?_⟩, by simp [twoS1, bid, initial],
    by simp [twoS1, bid, initial], rfl⟩
  · intro j hj
    simp at hj
    subst hj
    norm_num [askPrice, price, twoS1, bid, initial, twoW]
  · intro j hj
    simp at hj
    subst hj
    norm_num [askPrice, price, twoS1, bid, initial, twoW]

-- The invariant survives a bid that takes an item from another bidder.
private theorem twoValid : Valid twoV 1 twoS2 :=
  valid_of_step (by norm_num) twoV_gs
    (valid_of_step (by norm_num) twoV_gs (valid_initial twoV 1) twoStep1) twoStep2

-- The outbid bidder keeps exactly its other good; the contested good has two ticks.
example : twoS2.held false = {false} ∧ twoS2.held true = {true} ∧ twoS2.ticks true = 2 ∧
    twoS2.ticks false = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

-- The kept good still has ask price `1` for the outbid bidder.
example : askPrice 1 twoS2 false false = askPrice 1 twoS1 false false := by
  norm_num [askPrice, price, twoS2, twoS1, bid, initial]

private theorem twoTerminal : IsTerminal twoV 1 twoS2 := by
  intro i
  cases i
  · refine (mem_demand_sum_iff _ _ _).2 ⟨fun j hj => ?_, fun j hj => ?_⟩ <;>
      cases j <;> simp_all [askPrice, price, twoS2, twoS1, bid, initial, twoW]
    norm_num
  · refine (mem_demand_sum_iff _ _ _).2 ⟨fun j hj => ?_, fun j hj => ?_⟩ <;>
      cases j <;> simp_all [askPrice, price, twoS2, twoS1, bid, initial, twoW]
    norm_num

example (T : Bool → Finset Bool) (hT : Set.univ.PairwiseDisjoint T) :
    ∑ i, twoV i (T i) ≤ ∑ i, twoV i (twoS2.held i) + 1 * Fintype.card Bool :=
  sum_le_sum_held_add (by norm_num) twoValid twoTerminal T hT

/-! ### The error counts goods, not bidders -/

/-- One bidder values each of three goods at one, additively. -/
private noncomputable def lowBids (_ : Unit) (S : Finset (Fin 3)) : ℝ := ∑ _j ∈ S, (1 : ℝ)

private theorem lowBids_gs (i : Unit) : IsGrossSubstitutes (lowBids i) :=
  isGrossSubstitutes_sum fun _ => (1 : ℝ)

/-- At tick size two all initial asks exceed the item values, so there are no bids. Giving the
bidder all three goods is feasible and beats this terminal outcome by more than `ε · #bidders`. -/
example : IsTerminal lowBids 2 initial ∧
    Set.univ.PairwiseDisjoint (fun _ : Unit => (univ : Finset (Fin 3))) ∧
    (∑ i, lowBids i ((initial : State Unit (Fin 3)).held i)) + 2 * Fintype.card Unit <
      ∑ i, lowBids i univ := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    apply (mem_demand_sum_iff _ _ _).2
    constructor
    · intro j hj
      simp [initial] at hj
    · intro j _
      norm_num [askPrice, price, initial]
  · intro i _ j _ hij
    exact (hij (Subsingleton.elim i j)).elim
  · norm_num [lowBids, initial]

-- Only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.
#print axioms valid_of_step
#print axioms wellFounded_step
#print axioms sum_le_sum_held_add
#print axioms exists_approxEquilibrium_of_isGrossSubstitutes

end MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction
