/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Sampling.IndependenceSampler
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Exact mixing profiles of independent-proposal Metropolis samplers -/

noncomputable section
open Finset Matrix MetaMathlibExt Cslib.MachineLearning.Sampling
open Cslib.MachineLearning.Sampling.IndependenceSampler
open MathlibExt.Probability.MarkovMixing (tvDist)
open scoped ENNReal Matrix
namespace CslibTest.IndependenceSampler

private def pmf {k : ℕ} (w : Fin k → ℝ) (h : ∀ i, 0 ≤ w i) (one : ∑ i, w i = 1) : PMF (Fin k) :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (w i))
    (by rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ h i), one, ENNReal.ofReal_one])
private lemma point {k : ℕ} (w : Fin k → ℝ) (h : ∀ i, 0 ≤ w i) (one : ∑ i, w i = 1) (x : Fin k) :
    pmfReal (pmf w h one) x = w x := ENNReal.toReal_ofReal (h x)
private def unif3 : PMF (Fin 3) := pmf (fun _ ↦ 1 / 3) (by intros; norm_num) (by norm_num)
private def target : PMF (Fin 3) :=
  pmf ![1 / 2, 1 / 3, 1 / 6] (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_succ])
private lemma pos : ∀ x, 0 < pmfReal target x := by
  intro i; fin_cases i <;> norm_num [target, point]
private lemma order3 : Monotone (ratio target unif3) := by
  intro i j le; fin_cases i <;> fin_cases j <;>
    norm_num [ratio, target, unif3, point] at *
private lemma minimum {k : ℕ} (p q : PMF (Fin (k + 1))) (ord : Monotone (ratio p q)) :
    ratio p q 0 = common p q := by
  unfold common
  apply le_antisymm (le_inf' _ _ (fun j _ ↦ ord (Fin.zero_le j))) (inf'_le _ (mem_univ _))
private lemma c3 : common target unif3 = 2 / 3 := by
  rw [← minimum _ _ order3]; norm_num [ratio, target, unif3, point]
private lemma modes : mode target unif3 = ![1 / 3, 1 / 6, 1] := by
  funext i; fin_cases i <;>
    norm_num [mode, ratio, target, unif3, point, Fin.sum_univ_succ, Fin.ext_iff]

private lemma contrasts3 (i x : Fin 3) : contrast target i x=
    ![![1 / 2, -1 / 2, -1 / 2], ![0, 1 / 6, -1 / 3], ![1, 1, 1]] i x := by
  fin_cases i <;> fin_cases x <;>
    norm_num [contrast, target, point, Fin.sum_univ_succ, Fin.ext_iff]

-- The nonextremal-to-nonextremal atom uses both contrast modes. At the same
-- horizon, separation is twice the maximal-weight start's distance to the target.
example (x : Fin 3) : separationDistance (run target unif3 x 2) target = 1 / 9 ∧
    tvDist (pmfReal (run target unif3 0 2)) (pmfReal target) = 1 / 18 ∧
    pmfReal (run target unif3 1 2) 2 = 19 / 108 := by
  rw [separation _ _ pos, extremal_tv _ _ pos (minimum _ _ order3), spectral_row _ _ pos order3,
    modes, c3]
  simp_rw [contrasts3]; norm_num [Fin.sum_univ_succ, target, point]
example : (mhMatrix target (fun _ ↦ unif3)).charpoly =
    (Polynomial.X - Polynomial.C (1 / 3 : ℝ)) *
      ((Polynomial.X - Polynomial.C (1 / 6 : ℝ)) * (Polynomial.X - 1)) := by
  rw [charpoly_eq _ _ pos order3, modes]; simp [Fin.prod_univ_succ]

private def tied : PMF (Fin 3) :=
  pmf ![2 / 5, 2 / 5, 1 / 5] (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_succ])
private lemma tpos : ∀ x, 0 < pmfReal tied x := by intro i; fin_cases i <;> norm_num [tied, point]
private lemma tord : Monotone (ratio tied unif3) := by
  intro i j le; fin_cases i <;> fin_cases j <;>
    norm_num [ratio, tied, unif3, point] at *
-- Equal target weights give two independent contrasts with the same eigenvalue.
example : (mhMatrix tied (fun _ ↦ unif3)).charpoly =
    (Polynomial.X - Polynomial.C (1 / 6 : ℝ)) ^ 2 * (Polynomial.X - 1) ∧
    tvDist (pmfReal (run tied unif3 0 2)) (pmfReal (run tied unif3 1 2)) = 1 / 36 := by
  have m : mode tied unif3 = ![1 / 6, 1 / 6, 1] := by
    funext i; fin_cases i <;>
      norm_num [mode, ratio, tied, unif3, point, Fin.sum_univ_succ, Fin.ext_iff]
  rw [charpoly_eq _ _ tpos tord, m,
    (diameter tied unif3 tpos 2).2 0 1 (minimum _ _ tord) (by decide),
    ← minimum _ _ tord]
  norm_num [ratio, tied, unif3, point, Fin.prod_univ_succ]; ring

-- When the proposal equals the target, one proposal suffices for every start
-- separation at time zero on the same three-state space is one.
example (x : Fin 3) : separationDistance (run target target x 0) target = 1 ∧
    ∀ t, run target target x (t + 1) = target := by
  have r (i) : ratio target target i = 1 := div_self (pos i).ne'
  have ord : Monotone (ratio target target) := by intro i j _; rw [r, r]
  have c := minimum _ _ ord; rw [r] at c
  rw [separation _ _ pos, ← c]; refine ⟨by norm_num, ?_⟩; intro t; ext y
  have all : ratio target target x = common target target := (r x).trans c
  have e := extremal_row target target pos all (t + 1) y; rw [← c] at e; simp at e
  rw [← ENNReal.ofReal_toReal ((run target target x (t + 1)).apply_ne_top y),
    ← ENNReal.ofReal_toReal (target.apply_ne_top y)]
  exact congrArg ENNReal.ofReal e

-- The maximal-weight start need not be the worst start for TV to stationarity.
private def fair : PMF (Fin 2) := pmf (fun _ ↦ 1 / 2) (by intros; norm_num) (by norm_num)
private def skew : PMF (Fin 2) :=
  pmf ![3 / 4, 1 / 4] (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_succ])
private lemma contrasts2 (i x : Fin 2) : contrast skew i x=
    ![![1 / 4, -3 / 4], ![1, 1]] i x := by
  fin_cases i <;> fin_cases x <;>
    norm_num [contrast, skew, point, Fin.sum_univ_succ, Fin.ext_iff]
private lemma modes2 (i : Fin 2) : mode skew fair i = ![1 / 3, 1] i := by
  fin_cases i <;>
    norm_num [mode, ratio, skew, fair, point, Fin.sum_univ_succ, Fin.ext_iff]
example : tvDist (pmfReal (run skew fair 0 1)) (pmfReal skew) = 1 / 12 ∧
    tvDist (pmfReal (run skew fair 1 1)) (pmfReal skew) = 1 / 4 := by
  have p (i) : 0 < pmfReal skew i := by fin_cases i <;> norm_num [skew, point]
  have o : Monotone (ratio skew fair) := by
    intro i j le; fin_cases i <;> fin_cases j <;>
      norm_num [ratio, skew, fair, point] at *
  have c := minimum _ _ o
  rw [extremal_tv _ _ p c, ← c]; constructor
  · norm_num [ratio, skew, fair, point]
  · rw [tvDist]; simp_rw [spectral_row skew fair p o 1 1]; simp_rw [contrasts2, modes2]
    norm_num [skew, point, Fin.sum_univ_succ]

-- Without ordering by q/π the tail sum need not even be an eigenvalue. For a fair
-- target and skew proposal the ratios are decreasing: the first tail sum is −1/2.
-- The actual transition from the minimizing state 1 to 0 has probability 1/4.
example : mode fair skew 0 = -(1 / 2 : ℝ) ∧
    ¬ Monotone (ratio fair skew) ∧ pmfReal (run fair skew 1 1) 0 = 1 / 4 := by
  have hp (i : Fin 2) : 0 < pmfReal fair i := by norm_num [fair, point]
  have ha : ratio fair skew 1 = common fair skew := by
    unfold common
    apply le_antisymm (le_inf' _ _ ?_) (inf'_le _ (mem_univ _))
    intro j _; fin_cases j <;> norm_num [ratio, fair, skew, point]
  refine ⟨?_, ?_, ?_⟩
  · norm_num [mode, ratio, fair, skew, point, Fin.sum_univ_succ, Fin.ext_iff]
  · intro h
    have bad := h (show (0 : Fin 2) ≤ 1 by decide)
    norm_num [ratio, fair, skew, point] at bad
  · rw [extremal_row fair skew hp ha, ← ha]
    norm_num [ratio, fair, skew, point]

-- In the same unsorted indexing the expansion gives 3/4 rather than the actual 1/4.
example : (∑ i, contrast fair i 1 * mode fair skew i ^ 1 * (pmfReal fair 0 * contrast fair i 0) /
    (∑ z, pmfReal fair z * (contrast fair i z) ^ 2)) = 3 / 4 := by
  have m (i : Fin 2) : mode fair skew i = ![-(1 / 2 : ℝ), 1] i := by
    fin_cases i <;> norm_num [mode, ratio, fair, skew, point, Fin.sum_univ_succ, Fin.ext_iff]
  have u (i x : Fin 2) : contrast fair i x = ![![1 / 2, -1 / 2], ![1, 1]] i x := by
    fin_cases i <;> fin_cases x <;>
      norm_num [contrast, fair, point, Fin.sum_univ_succ, Fin.ext_iff]
  simp_rw [m, u]
  norm_num [Fin.sum_univ_succ, fair, point]

-- A positive target is also essential to the normalized contrast formula. Here the
-- ratios are already sorted, but the proposed spectral sum at the zero-mass state
-- vanishes at time zero, whereas the point start puts mass one there.
example : let p := PMF.pure (1 : Fin 2)
    Monotone (ratio p p) ∧ pmfReal (run p p 0 0) 0 = 1 ∧
      (∑ i, contrast p i 0 * (mode p p i) ^ 0 * (pmfReal p 0 * contrast p i 0) /
        (∑ z, pmfReal p z * (contrast p i z) ^ 2)) = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro i j h; fin_cases i <;> fin_cases j <;> norm_num [ratio, pmfReal, PMF.pure_apply] at *
  · simp [run, pmfReal]
  · simp [pmfReal, PMF.pure_apply]

end CslibTest.IndependenceSampler
