/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Logic.Equiv.Prod
import MathlibExt.GameTheory.MixedNashSupport
import MathlibExt.GameTheory.MixedPayoffComputations
import MathlibExt.GameTheory.TotallyMixedNash

/-! One-player games exercise the Nash and strict-positivity conditions independently. In
matching pennies, the equal-cost criterion finds the totally mixed equilibrium `(1/2, 1/2)` and
rejects a profile at which one player's pure actions have different costs. -/

open Convexity MathlibExt.GameTheory.MixedNashExistence MvPolynomial

private noncomputable def biased : Unit → StdSimplex ℝ Bool := fun _ =>
  StdSimplex.duple (s := 1 / 4) (t := 3 / 4) false true (by norm_num) (by norm_num) (by norm_num)

private noncomputable def boundary : Unit → StdSimplex ℝ Bool := fun _ => StdSimplex.single false

private def flatCost (_ : Unit) (_ : Unit → Bool) : ℝ := 3

private def unequalCost (_ : Unit) (s : Unit → Bool) : ℝ := if s () then 5 else 1

private theorem expectedCost_onePlayer (c : Unit → (Unit → Bool) → ℝ)
    (σ : Unit → StdSimplex ℝ Bool) :
    expectedPayoff c σ () = ∑ a, (σ ()).weights a * c () (fun _ => a) := by
  have h := expectedPayoff_update_eq_sum_update_single c σ () () (σ ())
  rw [Function.update_eq_self] at h
  have update (a : Bool) : Function.update σ () (StdSimplex.single a) =
      (fun _ => StdSimplex.single a) := by
    funext i
    cases i
    simp
  simpa only [update, expectedPayoff_single] using h

private theorem biased_false : (biased ()).weights false = 1 / 4 := by
  norm_num [biased, StdSimplex.weights_duple, Finsupp.single_apply]

private theorem biased_true : (biased ()).weights true = 3 / 4 := by
  norm_num [biased, StdSimplex.weights_duple, Finsupp.single_apply]

private theorem biased_pos (i : Unit) (a : Bool) : 0 < (biased i).weights a := by
  cases i
  cases a
  · rw [biased_false]
    norm_num
  · rw [biased_true]
    norm_num

private theorem flat_cost (σ : Unit → StdSimplex ℝ Bool) : expectedPayoff flatCost σ () = 3 := by
  rw [expectedCost_onePlayer]
  simp only [flatCost, ← Finset.sum_mul, StdSimplex.total_of_fintype, one_mul]

private theorem boundary_zero : (boundary ()).weights true = 0 := by
  simp [boundary, StdSimplex.weights_single]

-- Both the current cost and every deviation cost are 3. The weights are positive and unequal.
example : IsTotallyMixedNash flatCost biased := by
  refine (isTotallyMixedNash_iff_forall_cost_le_and_weights_pos flatCost biased).mpr
    ⟨?_, biased_pos⟩
  intro i τ
  cases i
  rw [flat_cost, flat_cost]

-- The boundary profile is still Nash: both pure deviations earn the same payoff, -3.
example : IsMixedNash (fun i s => -flatCost i s) boundary := by
  rw [isMixedNash_iff_forall_pureExpectedPayoff_le]
  intro i a
  cases i
  have h := expectedPayoff_update_eq_sum flatCost boundary () (StdSimplex.single a)
  rw [flat_cost] at h
  have hpure : pureExpectedPayoff flatCost boundary () a = 3 := by
    cases a <;>
      simpa [Fintype.univ_bool, StdSimplex.weights_single, Finsupp.single_apply] using h.symm
  rw [pureExpectedPayoff_neg, expectedPayoff_neg, hpure, flat_cost]

-- Nash alone does not suffice: the point mass gives action true zero weight.
example : ¬ IsTotallyMixedNash flatCost boundary := by
  intro h
  have hpos :=
    (isTotallyMixedNash_iff_forall_cost_le_and_weights_pos flatCost boundary).mp h |>.2 () true
  simp only [boundary_zero, lt_irrefl] at hpos

private theorem unequal_biased_cost : expectedPayoff unequalCost biased () = 4 := by
  rw [expectedCost_onePlayer, Fintype.univ_bool,
    Finset.sum_insert (by decide : true ∉ ({false} : Finset Bool)), Finset.sum_singleton]
  norm_num [unequalCost, biased_false, biased_true]

private theorem unequal_deviation_cost :
    expectedPayoff unequalCost (Function.update biased () (StdSimplex.single false)) () = 1 := by
  have update : Function.update biased () (StdSimplex.single false) = boundary := by
    funext i
    cases i
    simp [boundary]
  rw [update]
  exact expectedPayoff_single unequalCost (fun _ => false) ()

-- Both weights are positive, but switching to false lowers cost from 4 to 1.
example : ¬ IsTotallyMixedNash unequalCost biased := by
  intro h
  have hle := (isTotallyMixedNash_iff_forall_cost_le_and_weights_pos unequalCost biased).mp h |>.1
    () (StdSimplex.single false)
  rw [unequal_biased_cost, unequal_deviation_cost] at hle
  norm_num at hle

-- With one available action per player, weight 1 is allowed and no deviation changes the cost.
example (c : Unit → (Unit → Unit) → ℝ) :
    IsTotallyMixedNash c (fun _ => StdSimplex.single ()) := by
  apply (isTotallyMixedNash_iff_forall_cost_le_and_weights_pos c _).mpr
  constructor
  · intro i τ
    cases i
    rw [Subsingleton.elim τ (StdSimplex.single ()), Function.update_eq_self]
  · intro i a
    cases a
    simp [StdSimplex.weights_single]

/-! ### Matching pennies -/

-- Player `false` pays `1` unless the two actions match; player `true` pays `1` when they match.
private def pennies (i : Bool) (s : Bool → Bool) : ℝ :=
  if i then (if s false = s true then 1 else 0) else (if s false = s true then 0 else 1)

-- The pure profile in which player `false` plays `a` and player `true` plays `b`.
private def actions (a b j : Bool) : Bool := if j then b else a

private theorem sum_bool_profiles (f : (Bool → Bool) → ℝ) :
    ∑ s, f s = (f (actions true true) + f (actions true false)) +
      (f (actions false true) + f (actions false false)) := by
  rw [← (Equiv.boolArrowEquivProd Bool).symm.sum_comp f, Fintype.sum_prod_type]
  simp only [Fintype.univ_bool, Finset.sum_insert (by decide : true ∉ ({false} : Finset Bool)),
    Finset.sum_singleton]
  rfl

-- The cost of each pure action of player `false` is the other player's weight on a mismatch,
-- and that of player `true` is player `false`'s weight on a match.
private theorem pennies_cost (x : ∀ _ : Bool, Bool → ℝ) (i a : Bool) :
    eval (fun v => x v.1 v.2) (costPolynomial pennies i (some a)) =
      if i then x false a else x true (!a) := by
  classical
  rw [eval_costPolynomial_some_eq_sum pennies x, Finset.sum_filter, sum_bool_profiles]
  cases i
  · rw [show (Finset.univ : Finset Bool).erase false = {true} by decide]
    cases a <;> simp [pennies, actions]
  · rw [show (Finset.univ : Finset Bool).erase true = {false} by decide]
    cases a <;> simp [pennies, actions]

private noncomputable def half (_ _ : Bool) : ℝ := 1 / 2

-- Both players mixing `(1/2, 1/2)` is a totally mixed equilibrium: every pure action costs `1/2`.
example : ∃ σ : Bool → StdSimplex ℝ Bool,
    (∀ i a, (σ i).weights a = half i a) ∧ IsTotallyMixedNash pennies σ := by
  refine (exists_isTotallyMixedNash_iff_costPolynomial_eq pennies half).2
    ⟨fun _ _ => by norm_num [half], fun _ => ?_, fun i a b => ?_⟩
  · rw [Fintype.sum_bool]
    norm_num [half]
  · rw [pennies_cost, pennies_cost]
    cases i <;> rfl

private noncomputable def tilted (i a : Bool) : ℝ :=
  if i then (if a then 3 / 4 else 1 / 4) else 1 / 2

-- If player `true` plays `true` with weight `3/4`, player `false`'s two actions cost `1/4` and
-- `3/4`, so these weights are not those of any totally mixed equilibrium.
example : ¬ ∃ σ : Bool → StdSimplex ℝ Bool,
    (∀ i a, (σ i).weights a = tilted i a) ∧ IsTotallyMixedNash pennies σ := by
  intro h
  have heq := ((exists_isTotallyMixedNash_iff_costPolynomial_eq pennies tilted).1 h).2.2 false
    true false
  rw [pennies_cost, pennies_cost] at heq
  norm_num [tilted] at heq
