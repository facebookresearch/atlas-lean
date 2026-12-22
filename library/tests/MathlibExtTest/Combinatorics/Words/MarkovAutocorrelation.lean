/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Words.MarkovAutocorrelation
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.Combinatorics.Words.MarkovAutocorrelation

open MathlibExt.Combinatorics.Words.PatternOccurrenceMoments

private def patFT : Fin 2 → Bool := ![false, true]
private def patFF : Fin 2 → Bool := ![false, false]
private def patFTF : Fin 3 → Bool := ![false, true, false]

private lemma overlapsFT : autocorrSet patFT = {2} := by decide
private lemma overlapsFF : autocorrSet patFF = {1, 2} := by decide
private lemma overlapsFTF : autocorrSet patFTF = {1, 3} := by decide

private noncomputable def transition : Bool → Bool → ℝ
  | false, false => 1 / 4
  | false, true => 3 / 4
  | true, false => 1 / 2
  | true, true => 1 / 2

-- With no proper overlap, only the full overlap contributes, even with zero transition weights.
example : markovAutocorrelation (fun _ _ => 0) patFT = 1 := by
  norm_num [markovAutocorrelation, overlapsFT, Polynomial.monomial_zero_left]

-- With fair independent bits, 00 has autocorrelation polynomial 1 + z/2.
example : (markovAutocorrelation (fun _ _ => 1 / 2) patFF).coeff 1 = 1 / 2 := by
  norm_num [markovAutocorrelation, overlapsFF, Finset.sum_insert,
    Polynomial.coeff_monomial_apply, Polynomial.coeff_one]

-- The shift by two must use both transitions, including the edge out of the overlap.
example : (markovAutocorrelation transition patFTF).coeff 2 = 3 / 8 := by
  rw [markovAutocorrelation, overlapsFTF]
  norm_num [Finset.sum_insert, Polynomial.coeff_monomial_apply, Polynomial.coeff_one,
    patFTF, transition, Fin.prod_univ_two]

-- A shift by two is allowed, but a shift by one is not.
example : (markovAutocorrelation transition patFTF).coeff 1 = 0 := by
  norm_num [markovAutocorrelation, overlapsFTF, Finset.sum_insert,
    Polynomial.coeff_monomial_apply, Polynomial.coeff_one]

private def pat0120 : Fin 4 → Fin 3 := ![0, 1, 2, 0]

private lemma overlaps0120 : autocorrSet pat0120 = {1, 4} := by decide

-- The only positive weights point around the cycle 0 → 1 → 2 → 0.
private noncomputable def rotate : Fin 3 → Fin 3 → ℝ := fun i j => if j = i + 1 then 1 else 0

-- The two orientations give different weights to the overlap of length one.
example : (markovAutocorrelation rotate pat0120).coeff 3 = 1 := by
  rw [markovAutocorrelation, overlaps0120]
  norm_num [Finset.sum_insert, Polynomial.coeff_monomial_apply, Polynomial.coeff_one,
    pat0120, rotate, Fin.prod_univ_three]

example : (markovAutocorrelation (fun i j => rotate j i) pat0120).coeff 3 = 0 := by
  rw [markovAutocorrelation, overlaps0120]
  norm_num [Finset.sum_insert, Polynomial.coeff_monomial_apply, Polynomial.coeff_one,
    pat0120, rotate, Fin.prod_univ_three]

-- Fair independent bits form a stationary chain.
private lemma fairChain : IsStationaryChain (fun _ : Bool => (1 / 2 : ℝ)) (fun _ _ => 1 / 2) := by
  refine ⟨?_, fun _ => by norm_num, by simp, fun _ => by simp⟩
  rw [Matrix.mem_rowStochastic_iff_sum]
  exact ⟨fun _ _ => by simp, fun _ => by simp⟩

-- With fair independent bits, a copy of 00 at `t` is followed by another at `t + 1` with
-- probability `a₁ = 1/2`, so both occur with probability `1/4 · 1/2`.
example {n t : ℕ} (hn : t + 1 + 2 ≤ n) :
    (∑ w : Fin n → Bool,
      if (∀ i : Fin 2, ∀ h : t + i < n, w ⟨t + i, h⟩ = patFF i) ∧
          (∀ i : Fin 2, ∀ h : t + 1 + i < n, w ⟨t + 1 + i, h⟩ = patFF i) then
        markovProb (fun _ => 1 / 2) (fun _ _ => 1 / 2) w
      else 0) = 1 / 8 := by
  have hp : markovProb (fun _ : Bool => (1 / 2 : ℝ)) (fun _ _ => 1 / 2) patFF = 1 / 4 := by
    norm_num [markovProb]
  have ha : (markovAutocorrelation (fun _ _ => (1 / 2 : ℝ)) patFF).coeff 1 = 1 / 2 := by
    norm_num [markovAutocorrelation, overlapsFF, Finset.sum_insert,
      Polynomial.coeff_monomial_apply, Polynomial.coeff_one]
  rw [(markovAutocorrelation_coeff_joint_match _ _ fairChain patFF (by rw [hp]; norm_num)
    (j := 1) (by norm_num) hn).2.1, hp, ha]
  norm_num

-- A shift that the pattern 01 does not allow has conditional probability `0`.
example {n t : ℕ} (hn : t + 1 + 2 ≤ n) :
    (∑ w : Fin n → Bool,
      if (∀ i : Fin 2, ∀ h : t + i < n, w ⟨t + i, h⟩ = patFT i) ∧
          (∀ i : Fin 2, ∀ h : t + 1 + i < n, w ⟨t + 1 + i, h⟩ = patFT i) then
        markovProb (fun _ => 1 / 2) (fun _ _ => 1 / 2) w
      else 0) = 0 := by
  have hp : markovProb (fun _ : Bool => (1 / 2 : ℝ)) (fun _ _ => 1 / 2) patFT = 1 / 4 := by
    norm_num [markovProb]
  have ha : (markovAutocorrelation (fun _ _ => (1 / 2 : ℝ)) patFT).coeff 1 = 0 := by
    norm_num [markovAutocorrelation, overlapsFT, Polynomial.coeff_monomial_apply,
      Polynomial.coeff_one]
  rw [(markovAutocorrelation_coeff_joint_match _ _ fairChain patFT (by rw [hp]; norm_num)
    (j := 1) (by norm_num) hn).2.1, ha, mul_zero]

-- The chain `transition` with its stationary law `(2/5, 3/5)` is a stationary chain.
private noncomputable def transitionLaw : Bool → ℝ
  | false => 2 / 5
  | true => 3 / 5

private lemma transitionChain : IsStationaryChain transitionLaw transition := by
  refine ⟨?_, fun a => by cases a <;> norm_num [transitionLaw],
    by norm_num [transitionLaw], fun b => by cases b <;> norm_num [transitionLaw, transition]⟩
  rw [Matrix.mem_rowStochastic_iff_sum]
  exact ⟨fun a b => by cases a <;> cases b <;> norm_num [transition],
    fun a => by cases a <;> norm_num [transition]⟩

-- In this non-uniform chain, 010 at `t` and at `t + 2` has mass
-- `π(0) P(0,1) P(1,0) · P(0,1) P(1,0) = 3/20 · 3/8 = 9/160`.
example {n t : ℕ} (hn : t + 2 + 3 ≤ n) :
    (∑ w : Fin n → Bool,
      if (∀ i : Fin 3, ∀ h : t + i < n, w ⟨t + i, h⟩ = patFTF i) ∧
          (∀ i : Fin 3, ∀ h : t + 2 + i < n, w ⟨t + 2 + i, h⟩ = patFTF i) then
        markovProb transitionLaw transition w
      else 0) = 9 / 160 := by
  have hp : markovProb transitionLaw transition patFTF = 3 / 20 := by
    norm_num [markovProb, Fin.prod_univ_two, patFTF, transitionLaw, transition]
  have ha : (markovAutocorrelation transition patFTF).coeff 2 = 3 / 8 := by
    rw [markovAutocorrelation, overlapsFTF]
    norm_num [Finset.sum_insert, Polynomial.coeff_monomial_apply, Polynomial.coeff_one,
      patFTF, transition, Fin.prod_univ_two]
  rw [(markovAutocorrelation_coeff_joint_match _ _ transitionChain patFTF (by rw [hp]; norm_num)
    (j := 2) (by norm_num) hn).2.1, hp, ha]
  norm_num

end MathlibExtTest.Combinatorics.Words.MarkovAutocorrelation
