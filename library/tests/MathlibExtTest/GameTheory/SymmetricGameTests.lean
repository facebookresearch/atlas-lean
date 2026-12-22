/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SymmetricGame
import Mathlib.Tactic.NormNum

open Convexity MathlibExt.GameTheory MathlibExt.GameTheory.StrategicGame
open MathlibExt.GameTheory.LemkeHowsonWanted MathlibExt.GameTheory.MixedNashExistence
open scoped BigOperators

private theorem expectedPayoff_single {ι X : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype X] [DecidableEq X] (u : ι → (ι → X) → ℝ) (a : ι → X) (i : ι) :
    expectedPayoff u (fun j ↦ StdSimplex.single (a j)) i = u i a := by
  classical
  unfold expectedPayoff
  rw [Finset.sum_eq_single a]
  · simp [StdSimplex.single]
  · intro b _ hn
    have ⟨j, hj⟩ : ∃ j, b j ≠ a j := by
      by_contra! h
      exact hn (funext h)
    have hz : (StdSimplex.single (a j) : StdSimplex ℝ X).weights (b j) = 0 := by
      simp [StdSimplex.single, Ne.symm hj]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hz, zero_mul]
  · simp

private def ownChoice : StrategicGame (Fin 3) (fun _ ↦ Bool) where
  payoff i s := if s i then 1 else 0
  strategy_nonempty _ := ⟨false⟩

private theorem ownChoice_symmetric : ownChoice.IsPlayerSymmetric := fun _ _ _ ↦ rfl

private def indexBonus : StrategicGame Bool (fun _ ↦ Bool) where
  payoff i _ := if i then 1 else 0
  strategy_nonempty _ := ⟨false⟩

example : ¬ indexBonus.IsPlayerSymmetric := by
  intro h
  have hh := h (Equiv.swap false true) (fun _ ↦ false) false
  norm_num [indexBonus] at hh

private def cycle : Equiv.Perm (Fin 3) := (Equiv.swap 0 1).trans (Equiv.swap 1 2)

private def atTwo (j : Fin 3) : Bool := decide (j = 2)

-- The non-involutive permutation distinguishes `π` from `π⁻¹` at a nonconstant profile.
example :
    expectedPayoff ownChoice.payoff ((fun j ↦ StdSimplex.single (atTwo j)) ∘ cycle) 0 = 1 := by
  rw [ownChoice_symmetric.expectedPayoff_comp_perm, expectedPayoff_single]
  have hc : cycle 0 = 2 := by decide
  rw [hc]
  norm_num [ownChoice, atTwo]

example : ¬ IsSymmetricMixedProfile (fun j ↦ StdSimplex.single (atTwo j) :
    Fin 3 → StdSimplex ℝ Bool) := by
  intro h
  have he := congrArg (fun x : StdSimplex ℝ Bool ↦ x.weights true) (h 0 2)
  norm_num [atTwo, StdSimplex.single, Finsupp.single_apply] at he

-- A constant profile need not be a Nash equilibrium: any player can change false to true.
example : ¬ ownChoice.IsSymmetricMixedNash (fun _ ↦ StdSimplex.single false) := by
  intro h
  have h' := (ownChoice_symmetric.isSymmetricMixedNash_const_iff 1 (StdSimplex.single false)).mp h
    (StdSimplex.single true)
  have he : Function.update (fun _ : Fin 3 ↦ (StdSimplex.single false : StdSimplex ℝ Bool))
      1 (StdSimplex.single true) =
      fun i ↦ StdSimplex.single (Function.update (fun _ : Fin 3 ↦ false) 1 true i) := by
    funext i
    by_cases h : i = 1
    · subst i
      simp
    · simp [Function.update_of_ne h]
  rw [he, expectedPayoff_single, expectedPayoff_single] at h'
  norm_num [ownChoice] at h'

private def zeroGame : StrategicGame Bool (fun _ ↦ Bool) where
  payoff _ _ := 0
  strategy_nonempty _ := ⟨false⟩

example (x : StdSimplex ℝ Bool) : zeroGame.IsSymmetricMixedNash (fun _ ↦ x) := by
  have hg : zeroGame.IsPlayerSymmetric := fun _ _ _ ↦ rfl
  apply (hg.isSymmetricMixedNash_const_iff true x).mpr
  intro y
  simp [zeroGame, expectedPayoff]

-- Although every profile is Nash in the zero-payoff game, different point masses are not
-- a symmetric Nash profile.
example : ¬ zeroGame.IsSymmetricMixedNash (fun i ↦ StdSimplex.single i) := by
  intro h
  have he := congrArg (fun x : StdSimplex ℝ Bool ↦ x.weights true) (h.1 false true)
  norm_num [StdSimplex.single, Finsupp.single_apply] at he

private def matrix : Bool → Bool → ℝ
  | false, false => 0
  | false, true => -2
  | true, false => 3
  | true, true => 1

example : IsSymmetricBimatrixGame matrix (fun i j ↦ matrix j i) := rfl

example : ¬ IsSymmetricBimatrixGame matrix matrix := by
  intro h
  have h' := congrFun (congrFun h false) true
  norm_num [matrix] at h'

private theorem bilinPayoff_single_bool (A : Bool → Bool → ℝ) (i j : Bool) :
    bilinPayoff A (StdSimplex.single i) (StdSimplex.single j) = A i j := by
  simp [bilinPayoff, StdSimplex.single, Finsupp.single_apply, ite_mul, mul_ite]

-- The matrix itself is not symmetric. The transpose creates a symmetric game with a
-- dominant true action for both players, so only the true diagonal pure pair is Nash.
example : IsSymmetricBimatrixNash matrix (StdSimplex.single true) := by
  change IsBimatrixNash matrix (fun i j ↦ matrix j i) _ _
  rw [isBimatrixNash_iff_forall_pure_deviation_le]
  constructor <;> intro i <;> cases i <;> norm_num [bilinPayoff_single_bool, matrix]

example : ¬ IsSymmetricBimatrixNash matrix (StdSimplex.single false) := by
  intro h
  have h' := (isSymmetricBimatrixNash_iff matrix _).mp h (StdSimplex.single true)
  norm_num [bilinPayoff_single_bool, matrix] at h'
