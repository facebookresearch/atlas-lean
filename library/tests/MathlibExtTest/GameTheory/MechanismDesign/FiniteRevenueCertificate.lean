/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.FiniteRevenueCertificate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.FiniteRevenueProgram

noncomputable section

private abbrev Types : Unit → Type := fun _ ↦ Unit
private def b₀ : (i : Unit) → Types i := fun _ ↦ ()
private def v : (i : Unit) → Types i → Unit → ℝ := fun _ _ _ ↦ -2
private def p : ((i : Unit) → Types i) → ℝ := fun _ ↦ 1

-- An outcome with value -2 requires a subsidy. The upper-bound proof needs a negative
-- multiplier on normalization, not a negative multiplier on the IR inequality.
private def certificate : UpperCertificate (ExPostUpperRow.lhs v) (revenueRow p) where
  size := 1
  row := fun _ ↦ .ir () b₀
  weight := fun _ ↦ 1
  weight_nonneg := fun _ ↦ zero_le_one
  massWeight := fun _ ↦ -2
  stationarity := by
    apply LinearMap.ext
    intro x
    simp only [revenueRow, Fintype.sum_unique, p, ExPostUpperRow.lhs, exPostIRRow,
      utilityRow_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.neg_apply,
      v, massRow, one_smul]
    have h : (default : (i : Unit) → Types i) = b₀ := Subsingleton.elim _ _
    rw [h, show (default : Unit) = () from rfl]
    ring

private def subsidized : Mechanism Types Unit := fun _ ↦ (.single (), fun _ ↦ -2)

private theorem subsidized_exPostFeasible : ExPostFeasible v (ofMechanism subsidized) := by
  rw [exPostFeasible_ofMechanism_iff]
  refine ⟨fun _ _ _ ↦ le_rfl, ?_⟩
  intro i b
  norm_num [utility, subsidized, Taxation.quasilinearUtility, expectedValue, v]

private theorem subsidized_revenue : revenueRow p (ofMechanism subsidized) = -2 := by
  norm_num [expectedRevenue, subsidized, p, Fintype.sum_unique]

example : exPostOPT v p = -2 := by
  have hc : certificate.bound ExPostUpperRow.rhs = -2 := by
    unfold UpperCertificate.bound
    change (∑ j : Fin 1, 1 * ExPostUpperRow.rhs
      (ExPostUpperRow.ir (F := Unit) () b₀)) + (∑ _ : (i : Unit) → Types i, (-2 : ℝ)) = -2
    norm_num [ExPostUpperRow.rhs, Fintype.sum_unique]
  exact (exPost_isGreatest_of_certificate certificate subsidized_exPostFeasible
    (subsidized_revenue.trans hc.symm)).csSup_eq.trans subsidized_revenue

private def coinPoint : Point Types Bool :=
  fun (_, c) ↦ c.elim (fun a ↦ if a then 3 / 4 else 1 / 4) (fun _ ↦ 0)

private theorem coinPoint_feasible : SimplexFeasible coinPoint := by
  intro b
  constructor
  · intro a
    cases a <;> norm_num [probability, coinPoint]
  · norm_num [massRow, LinearMap.sum_apply, probability, coinPoint, Fintype.sum_bool]

-- Use an actual joint lottery with mass 1/4 on the indexed event, so both signs and RHSs matter.
example :
    let x := ofMechanism (toMechanism coinPoint coinPoint_feasible)
    let lo := SimplexUpperRow.nonneg b₀ {false}
    let hi := SimplexUpperRow.capacity b₀ {false}
    (lo.lhs x, lo.rhs, hi.lhs x, hi.rhs) = (-(1 / 4), 0, 1 / 4, 1) := by
  simp only [ofMechanism_toMechanism, SimplexUpperRow.lhs, SimplexUpperRow.rhs,
    LinearMap.neg_apply, Finset.sum_singleton]
  rfl

private theorem p_nonneg (b : (i : Unit) → Types i) : 0 ≤ p b := zero_le_one

private theorem p_sum : ∑ b, p b = 1 := by simp [p]

private theorem bayesIR_lhs :
    BayesUpperRow.lhs v p (.ir () ()) = ExPostUpperRow.lhs v (.ir () b₀) := by
  have h : (Finset.univ.filter fun b : (i : Unit) → Types i ↦ b () = ()) = {b₀} := by
    ext b
    have hb : b = b₀ := Subsingleton.elim _ _
    simp [hb]
  change interimIRRow v p () () = exPostIRRow v () b₀
  rw [interimIRRow_eq_sum_exPostIRRow, h, Finset.sum_singleton]
  simp [p]

private def bayesCertificate : UpperCertificate (BayesUpperRow.lhs v p) (revenueRow p) where
  size := 1
  row := fun _ ↦ .ir () ()
  weight := fun _ ↦ 1
  weight_nonneg := fun _ ↦ zero_le_one
  massWeight := fun _ ↦ -2
  stationarity := by
    simp only [bayesIR_lhs]
    exact certificate.stationarity

-- Check a genuine Bayesian feasible witness, its membership in the revenue set, and its OPT.
example : (-2 : ℝ) ∈ bayesRevenues v p p_nonneg p_sum ∧ bayesOPT v p p_nonneg p_sum = -2 := by
  have hx := bayesFeasible_of_exPostFeasible v p p_nonneg p_sum subsidized_exPostFeasible
  have hc : bayesCertificate.bound BayesUpperRow.rhs = -2 := by
    unfold UpperCertificate.bound
    change (∑ _ : Fin 1, 1 * BayesUpperRow.rhs
      (BayesUpperRow.ir (Θ := Types) (F := Unit) () ())) +
      (∑ _ : (i : Unit) → Types i, (-2 : ℝ)) = -2
    norm_num [BayesUpperRow.rhs, Fintype.sum_unique]
  constructor
  · rw [← primalRevenues_bayes v p p_nonneg p_sum]
    exact ⟨ofMechanism subsidized, hx, subsidized_revenue⟩
  · exact (bayes_isGreatest_of_certificate p_nonneg p_sum bayesCertificate hx
      (subsidized_revenue.trans hc.symm)).csSup_eq.trans subsidized_revenue
