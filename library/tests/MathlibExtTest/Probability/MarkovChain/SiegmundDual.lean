/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.SiegmundDual
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Tests of order duality and the separation profile -/

noncomputable section
open Matrix Finset ProbabilityTheory MetaMathlibExt MathlibExt.Probability.Siegmund
open scoped Matrix ENNReal
namespace MathlibExtTest.Siegmund

-- P is doubly stochastic but not symmetric. Q is its actual time reversal.
private def P : Matrix (Fin 3) (Fin 3) ℝ :=
  !![3 / 5, 3 / 10, 1 / 10; 1 / 4, 2 / 5, 7 / 20; 3 / 20, 3 / 10, 11 / 20]
private def Q : Matrix (Fin 3) (Fin 3) ℝ := Pᵀ
private lemma stochastic : P ∈ rowStochastic ℝ (Fin 3) := by
  rw [mem_rowStochastic_iff_sum]; constructor
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [P]
  · intro i; fin_cases i <;> norm_num [P, Fin.sum_univ_succ]
private def π : PMF (Fin 3) := PMF.ofFintype (fun _ ↦ ENNReal.ofReal (1 / 3)) (by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by norm_num)]; norm_num)
private lemma val (i : Fin 3) : pmfReal π i = 1 / 3 := by norm_num [pmfReal, π]
private lemma pos (i : Fin 3) : 0 < pmfReal π i := by rw [val]; norm_num
private lemma stat : pmfReal π ᵥ* P = pmfReal π := by
  ext i; fin_cases i <;> norm_num [vecMul, dotProduct, P, Fin.sum_univ_succ, val]
private lemma rev : timeReversal (pmfReal π) P = Q := by
  ext i j; simp [timeReversal, Q, val]; ring
private lemma rev2 : timeReversal (pmfReal π) Q = P := by
  ext i j; simp [timeReversal, Q, val]; ring
private lemma mono (j : Fin 3) : Antitone (fun i ↦ cdf (timeReversal (pmfReal π) P) i j) := by
  rw [rev]; intro a b h
  fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [cdf, Q, P, Fin.sum_univ_succ] at *
private lemma last0 (a : ℝ) (f : Fin 2 → ℝ) : Fin.lastCases (motive := fun _ ↦ ℝ) a f 0 = f 0 :=
  Fin.lastCases_castSucc (motive := fun _ ↦ ℝ) (0 : Fin 2)
private lemma last1 (a : ℝ) (f : Fin 2 → ℝ) : Fin.lastCases (motive := fun _ ↦ ℝ) a f 1 = f 1 :=
  Fin.lastCases_castSucc (motive := fun _ ↦ ℝ) (1 : Fin 2)
private lemma last2 (a : ℝ) (f : Fin 2 → ℝ) : Fin.lastCases (motive := fun _ ↦ ℝ) a f 2 = a :=
  Fin.lastCases_last (motive := fun _ ↦ ℝ)
private lemma normalized_table : normalized (pmfReal π) P =
    !![3 / 10, 2 / 5, 3 / 10; 3 / 40, 1 / 4, 27 / 40; 0, 0, 1] := by
  ext i j; simp only [normalized, of_apply, dual]
  fin_cases i <;> fin_cases j <;>
    norm_num [last0, last1, last2, lowerMass, cdf, timeReversal, Q, P, pmfReal, π,
      Fin.sum_univ_succ]

-- Killing and normalization are different: 2/5 leaves row 0 of the raw dual.
-- Reversing the wrong matrix also changes the answer, even with uniform equilibrium.
example : completed Q (some 0) none = 2 / 5 ∧ dual Q 0 2 = 1 / 10 ∧
    normalized (pmfReal π) P 0 2 = 3 / 10 ∧ normalized (pmfReal π) Q 0 2 = 9 / 20 := by
  simp only [normalized, of_apply, dual, completed]
  norm_num [last0, last1, last2, lowerMass, cdf, timeReversal, Q, P, pmfReal, π,
      Fin.sum_univ_succ]

-- At time two the bottom row of P² is (9/20,33/100,11/50). The least likelihood
-- ratio is 33/50 at the top; it agrees with the chance the dual has arrived there.
example : separationDistance (rowLaw (pow_mem stochastic 2) 0) π = 17 / 50 ∧
    (normalized (pmfReal π) P ^ 2) 0 2 = 33 / 50 ∧ (P ^ 2) 0 2 = 11 / 50 := by
  rw [bottom_separation stochastic π pos stat mono, normalized_table]
  norm_num [P, pow_two, Matrix.mul_apply, Fin.sum_univ_succ, Fin.last]

-- The lower interval ending at the middle state is another genuine initial law.
example : separationDistance (rowLaw (mul_mem (link_stochastic pos) (pow_mem stochastic 1)) 1) π =
    13 / 40 := by
  rw [interval_separation stochastic π pos stat mono, normalized_table]; norm_num [Fin.last]

-- Merely being stochastic does not suffice for an order dual: the deterministic
-- two-state swap has a negative difference at the bottom.
private def swap : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
example : dual swap 0 0 = -1 ∧ completed swap ∉ rowStochastic ℝ (Option (Fin 2)) := by
  have h : dual swap 0 0 = -1 := by
    have z (f : Fin 1 → ℝ) : Fin.lastCases (motive := fun _ ↦ ℝ) 0 f 0 = f 0 :=
      Fin.lastCases_castSucc (0 : Fin 1)
    norm_num [dual, cdf, swap, Fin.sum_univ_succ, z]
  refine ⟨h, fun hs ↦ ?_⟩
  have a := (mem_rowStochastic_iff_sum.mp hs).1 (some 0) (some 0)
  change 0 ≤ dual swap 0 0 at a; linarith

-- A nonuniform equilibrium. The dual waits at zero with probability 1/4 and
-- otherwise goes to its absorbing top, so the exact separation tail is (1/4)^t.
private def U : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 4, 1 / 4; 1 / 2, 1 / 2]
private def ρ : PMF (Fin 2) := PMF.ofFintype (fun i ↦ ENNReal.ofReal (![2 / 3, 1 / 3] i)) (by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ by fin_cases i <;> norm_num)]
  norm_num [Fin.sum_univ_succ])
private lemma valρ (i : Fin 2) : pmfReal ρ i = ![2 / 3, 1 / 3] i := by
  fin_cases i <;> norm_num [pmfReal, ρ]
private lemma posρ (i : Fin 2) : 0 < pmfReal ρ i := by rw [valρ]; fin_cases i <;> norm_num
private lemma su : U ∈ rowStochastic ℝ (Fin 2) := by
  rw [mem_rowStochastic_iff_sum]; constructor
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [U]
  · intro i; fin_cases i <;> norm_num [U, Fin.sum_univ_succ]
private lemma stρ : pmfReal ρ ᵥ* U = pmfReal ρ := by
  ext i; fin_cases i <;> norm_num [vecMul, dotProduct, U, Fin.sum_univ_succ, valρ]
private lemma revU : timeReversal (pmfReal ρ) U = U := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [timeReversal, U, valρ]
private lemma monU (j : Fin 2) : Antitone (fun i ↦ cdf (timeReversal (pmfReal ρ) U) i j) := by
  rw [revU]; intro a b h
  fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [cdf, U, Fin.sum_univ_succ] at *
private lemma tableU : normalized (pmfReal ρ) U = !![1 / 4, 3 / 4; 0, 1] := by
  have z (f : Fin 1 → ℝ) : Fin.lastCases (motive := fun _ ↦ ℝ) 0 f 0 = f 0 :=
    Fin.lastCases_castSucc (0 : Fin 1)
  have o (f : Fin 1 → ℝ) : Fin.lastCases (motive := fun _ ↦ ℝ) 0 f 1 = 0 := Fin.lastCases_last
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [normalized, dual, lowerMass, cdf, timeReversal, U, pmfReal, ρ, z, o,
      Fin.sum_univ_succ]
example (t : ℕ) : separationDistance (rowLaw (pow_mem su t) 0) ρ = (1 / 4) ^ t := by
  let R := normalized (pmfReal ρ) U
  have hr := (normalized_stochastic su posρ (pmfReal_sum ρ) stρ monU).1
  have stay : (R ^ t) 0 0 = (1 / 4) ^ t := by
    induction t with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih, pow_succ]
      dsimp only [R]; rw [tableU]; simp
  have total := sum_row_of_mem_rowStochastic (pow_mem hr t) 0
  rw [Fin.sum_univ_two] at total; change (R ^ t) 0 0 + (R ^ t) 0 1 = 1 at total
  rw [bottom_separation su ρ posρ stρ monU]; change 1 - (R ^ t) 0 1 = _; linarith

-- Full support and monotonicity do not imply mixing. With the identity kernel the
-- normalized dual started below the top never arrives there.
example (t : ℕ) :
    separationDistance (rowLaw (T := (1 : Matrix (Fin 3) (Fin 3) ℝ) ^ t)
      (pow_mem (one_mem (rowStochastic ℝ (Fin 3))) t) 0) π = 1 := by
  have base : pmfReal (rowLaw (pow_mem (one_mem (rowStochastic ℝ (Fin 3))) t) (0 : Fin 3))
      (2 : Fin 3) = 0 := by
    norm_num [rowLaw, pmfReal, Matrix.one_apply]
  unfold separationDistance; apply (Finset.max'_eq_iff ..).mpr; constructor
  · refine mem_image.mpr ⟨2, mem_filter.mpr ⟨mem_univ _, (pos 2).ne'⟩, ?_⟩; rw [base]; simp
  · intro b hb; obtain ⟨j, _, rfl⟩ := mem_image.mp hb
    exact sub_le_self _ (div_nonneg ENNReal.toReal_nonneg (pos j).le)

end MathlibExtTest.Siegmund
