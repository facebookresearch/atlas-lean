/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.HittingMixture
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A genuine two-component hitting law and a nonlazy counterexample -/

noncomputable section
open Finset MeasureTheory ProbabilityTheory Matrix StochasticMatrix
open MathlibExt.Probability.HittingMixture
open MathlibExt.Probability.HalfMassHittingTimeMixingAIMConvexGeometryProblem28Wanted (killedOn)
open scoped ENNReal Matrix
namespace MathlibExtTest.HittingMixture

private def starP : StochasticMatrix 2 where
  prob := ![![5 / 8, 1 / 4, 1 / 8], ![1 / 4, 3 / 4, 0], ![1 / 8, 0, 7 / 8]]
  nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num
  row_sum i := by fin_cases i <;> norm_num [Fin.sum_univ_succ]
private lemma starEntry (i j : Fin 3) : starP.prob i j = ![![5 / 8, 1 / 4, 1 / 8],
    ![1 / 4, 3 / 4, 0], ![1 / 8, 0, 7 / 8]] i j := rfl
private def U : Distribution 2 := ⟨fun _ ↦ 1 / 3, by intro; norm_num, by norm_num⟩
private abbrev A : Finset (Fin 3) := {0}
private lemma compA : Aᶜ = ({1, 2} : Finset (Fin 3)) := by decide
private lemma vol : outsideMass U A = 2 / 3 := by rw [outsideMass, compA]; norm_num [U]
private lemma flow : flux starP U A = 1 / 8 := by rw [flux, compA]; norm_num [U, starP, A]
private lemma irr : starP.IsIrreducible := by
  intro x y; refine ⟨2, by decide, ?_⟩
  fin_cases x <;> fin_cases y <;> norm_num [matPow, starP, Fin.sum_univ_succ]
private lemma bal : starP.DetailedBalance U := by
  intro x y; fin_cases x <;> fin_cases y <;> norm_num [U, starP]
private lemma hold : ∀ i, 1 / 2 ≤ starP.prob i i := by intro i; fin_cases i <;> norm_num [starP]
private def v (P : StochasticMatrix 2) (t : ℕ) :=
  (killed P A) ^ t *ᵥ (fun i ↦ if i ∈ A then (0 : ℝ) else 1)
private lemma vs (P : StochasticMatrix 2) (t : ℕ) : v P (t + 1) = killed P A *ᵥ v P t := by
  simp [v, pow_succ', mulVec_mulVec]
private lemma values (t : ℕ) : v starP t 1 = (3 / 4) ^ t ∧ v starP t 2 = (7 / 8) ^ t := by
  induction t with
  | zero => norm_num [v, A]
  | succ t ih =>
    rw [vs]
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, killed, killedOn, A,
      starEntry, ih.1, ih.2, pow_succ]
    constructor <;> ring
private abbrev S := tail (outsideLaw starP U A) A
private abbrev R := tail (exitLaw starP U A) A
private lemma tails (t : ℕ) :
    S t = ((3 / 4) ^ t + (7 / 8) ^ t) / 2 ∧
    R t = (2 / 3) * (3 / 4) ^ t + (1 / 3) * (7 / 8) ^ t := by
  have eq := matrix_tails starP U A t
  change S t = (∑ i ∈ Aᶜ, U.val i * v starP t i) / outsideMass U A ∧
    R t = (∑ j ∈ Aᶜ, (∑ i ∈ A, U.val i * starP.prob i j) * v starP t j) / flux starP U A at eq
  rw [eq.1, eq.2, compA, vol, flow]; obtain ⟨a, b⟩ := values t
  norm_num [A, U, starEntry, a, b]; constructor <;> ring

-- The two distinct rates give strictly log-convex survival and different means.
example : S 2 - (S 1) ^ 2 = 1 / 256 ∧ R 1 < S 1 := by
  rw [(tails 2).1, (tails 1).1, (tails 1).2]; norm_num
example : (∀ t, 0 < S t) ∧ Antitone (fun t : ℕ ↦ 1 - S (t + 1) / S t) :=
  hazard_antitone starP U A (singleton_nonempty _) (by rw [compA]; simp) irr bal hold

private abbrev T := hittingAfter (fun k (w : ℕ → Fin 3) ↦ w k) (A : Set (Fin 3)) 0
example : (∫⁻ z, ENat.toENNReal (T z) ∂outsideLaw starP U A) = 6 ∧
    (∫⁻ z, ENat.toENNReal (T z) ∂exitLaw starP U A) = 16 / 3 := by
  have stat := starP.detailedBalance_isStationary U bal
  have b : 0 < outsideMass U A := by rw [vol]; norm_num
  have z := exit_identity starP U A (singleton_nonempty _) b irr stat
  let := z.1
  have r (i : Fin 2) : 0 ≤ (![3 / 4, 7 / 8] i : ℝ) ∧ (![3 / 4, 7 / 8] i : ℝ) < 1 := by
    fin_cases i <;> norm_num
  have h (t) : S t = ∑ i : Fin 2, (1 / 2 : ℝ) * (![3 / 4, 7 / 8] i) ^ t := by
    rw [(tails _).1]; simp [Fin.sum_univ_succ]; ring
  have e := mean_of_mixture (outsideLaw starP U A) A r h
  have f := exit_mean starP U A (singleton_nonempty _) b irr stat
  change (∫⁻ z, ENat.toENNReal (T z) ∂outsideLaw starP U A) = _ at e
  change (∫⁻ z, ENat.toENNReal (T z) ∂exitLaw starP U A) = _ at f
  rw [e, f, flow, vol]; norm_num [Fin.sum_univ_succ, ENNReal.ofReal_div_of_pos]

-- Without the holding hypothesis, the stationary, reversible three-vertex path
-- started outside an endpoint violates log-convexity: 1/4 > (2/3)(1/3).
private def pathP : StochasticMatrix 2 where
  prob := ![![0, 1, 0], ![1 / 2, 0, 1 / 2], ![0, 1, 0]]
  nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num
  row_sum i := by fin_cases i <;> norm_num [Fin.sum_univ_succ]
private def pathπ : Distribution 2 := ⟨![1 / 4, 1 / 2, 1 / 4], by
    intro x; fin_cases x <;> norm_num, by norm_num [Fin.sum_univ_succ]⟩
private abbrev Ptail := tail (outsideLaw pathP pathπ A) A
private lemma pvol : outsideMass pathπ A = 3 / 4 := by rw [outsideMass, compA]; norm_num [pathπ]
private lemma pt (t : ℕ) : Ptail t = (v pathP t 1 / 2 + v pathP t 2 / 4) / (3 / 4) := by
  have eq := (matrix_tails pathP pathπ A t).1
  change Ptail t = (∑ i ∈ Aᶜ, pathπ.val i * v pathP t i) / _ at eq
  rw [eq, pvol, compA]; norm_num [pathπ]; ring
private lemma pathEntry (i j : Fin 3) : pathP.prob i j = ![![0, 1, 0], ![1 / 2, 0, 1 / 2],
    ![0, 1, 0]] i j := rfl
private lemma p1 (t : ℕ) : v pathP (t + 1) 1 = v pathP t 2 / 2 := by
  rw [vs]; change (∑ j, killed pathP A 1 j * v pathP t j) = _
  norm_num [Fin.sum_univ_succ, killed, killedOn, A, pathEntry]; ring
private lemma p2 (t : ℕ) : v pathP (t + 1) 2 = v pathP t 1 := by
  rw [vs]; change (∑ j, killed pathP A 2 j * v pathP t j) = _
  norm_num [Fin.sum_univ_succ, killed, killedOn, A, pathEntry]
example : pathP.DetailedBalance pathπ ∧ Ptail 1 = 2 / 3 ∧ Ptail 2 = 1 / 2 ∧ Ptail 3 = 1 / 3 ∧
    (Ptail 2) ^ 2 > Ptail 1 * Ptail 3 := by
  refine ⟨?_, ?_⟩
  · intro x y; fin_cases x <;> fin_cases y <;> norm_num [pathπ, pathP]
  · rw [pt 1, pt 2, pt 3]
    simp only [show (3 : ℕ) = 2 + 1 from rfl, show (2 : ℕ) = 1 + 1 from rfl, p1, p2]
    norm_num [v, A]

end MathlibExtTest.HittingMixture
