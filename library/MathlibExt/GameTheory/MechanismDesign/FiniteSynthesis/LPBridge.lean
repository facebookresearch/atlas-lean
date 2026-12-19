/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis
public import MathlibExt.GameTheory.MechanismDesign.FiniteSynthesisLP

/-!
# Exact synthesis in the direct-mechanism semantics

A normalized joint prior, private valuations, allowed outcomes, and two report-dependent payoff
coefficients determine the LP instance. The outside utility is zero. No type with marginal
probability zero is removed from the report space, and no bound or sign is imposed on charges.
This identifies the feasible objective values of matrix synthesis with those of the direct
mechanisms of the selected class; it does not assert that a solver finds an optimum.
-/

@[expose] public section

namespace MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis

open Convexity Finset Matrix

namespace LPBridge

variable {I O : Type*} {T : I → Type*} [Fintype I] [DecidableEq I]
  [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] [Fintype O]

/-- Economic input with a genuine common prior. The two objective coefficients are payoffs
*conditional* on the true profile, before weighting by its probability. -/
structure Model (T : I → Type*) (O : Type*) where
  /-- Normalized joint type distribution. -/
  prior : StdSimplex ℝ (Reports T)
  /-- Agent's private value, evaluated at its true type. -/
  value : ∀ i, T i → O → ℝ
  /-- Set of allowed outcomes represented by a finite decision table. -/
  allowed : Reports T → O → Bool
  /-- Designer payoff for a given outcome. -/
  benefit : Reports T → O → ℝ
  /-- Marginal contribution of each charge to the designer's payoff. -/
  chargeWeight : Reports T → I → ℝ

/-- Assemble matrix data from economic primitives, multiplying the objective by the prior once. -/
noncomputable def Model.data (m : Model T O) : FiniteSynthesisLP.Instance I T O ℝ where
  value := m.value
  outside _ _ := 0
  prior := m.prior.weights
  allowed := m.allowed
  outcomeWeight r o := m.prior.weights r * m.benefit r o
  chargeWeight r i := m.prior.weights r * m.chargeWeight r i

/-- A rule must give every forbidden outcome probability zero at every report, even if all four
flags are off. It must satisfy dominant-strategy IC, ex-post IR, Bayesian IC and interim IR
whenever their respective flags are on. Participation uses outside utility zero. -/
def Admissible (req : FiniteSynthesisLP.Requirements) (m : Model T O) (f : Rule T O) : Prop :=
  Respects (fun r o => m.allowed r o = true) f ∧
  (req.dsic = true → IsDominantStrategyIncentiveCompatible (payoff m.value) f) ∧
  (req.exPostIR = true → Participates m.value f) ∧
  (req.bic = true → IsBayesIncentiveCompatible m.prior.weights m.prior.weights_nonneg
    m.prior.total_of_fintype (fun i r => payoff m.value i (r i)) f) ∧
  (req.interimIR = true → InterimParticipates m.prior m.value f)

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] in
private theorem utility_eq (m : Model T O) (f : Rule T O) (i : I) (s : T i) (r : Reports T) :
    FiniteSynthesisLP.utility m.data (fun r => (f r).1.weights) (fun r => (f r).2) i s r =
      payoff m.value i s (f r) := by
  simp only [FiniteSynthesisLP.utility, payoff, Model.data, mul_comm]

private theorem fiber_eq (m : Model T O) (f : Reports T → Contract I O) (i : I) (s : T i) :
    (∑ r ∈ FiniteSynthesisLP.fiber i s, m.prior.weights r * payoff m.value i s (f r)) =
    interimUtility m.prior.weights (fun j r => payoff m.value j (r j)) i s f := by
  apply sum_congr rfl
  intro r hr
  change r ∈ univ.filter (fun r : Reports T => r i = s) at hr
  change _ = m.prior.weights r * payoff m.value i (r i) (f r)
  rw [(mem_filter.mp hr).2]

/-- A direct rule is admissible if and only if its lottery-weight and signed-charge tables
satisfy the feasibility conditions of the compiled instance with the same requirements. -/
theorem admissible_iff (req : FiniteSynthesisLP.Requirements) (m : Model T O) (f : Rule T O) :
    Admissible req m f ↔ FiniteSynthesisLP.IsFeasibleRule req m.data
      (fun r => (f r).1.weights) (fun r => (f r).2) := by
  have hds : FiniteSynthesisLP.IsDSIC m.data (fun r => (f r).1.weights) (fun r => (f r).2) ↔
      IsDominantStrategyIncentiveCompatible (payoff m.value) f := by
    simp only [FiniteSynthesisLP.IsDSIC, IsDominantStrategyIncentiveCompatible, utility_eq]
  have hir : FiniteSynthesisLP.IsExPostIR m.data (fun r => (f r).1.weights) (fun r => (f r).2) ↔
      Participates m.value f := by
    simp only [FiniteSynthesisLP.IsExPostIR, utility_eq, Participates]
    rfl
  have hbi : FiniteSynthesisLP.IsBIC m.data (fun r => (f r).1.weights) (fun r => (f r).2) ↔
      IsBayesIncentiveCompatible m.prior.weights m.prior.weights_nonneg m.prior.total_of_fintype
        (fun i r => payoff m.value i (r i)) f := by
    unfold FiniteSynthesisLP.IsBIC IsBayesIncentiveCompatible
    simp only [utility_eq]
    congr! 3 with i s a
    change (∑ r ∈ FiniteSynthesisLP.fiber i s, m.prior.weights r *
      payoff m.value i s (f (Function.update r i a))) ≤
      (∑ r ∈ FiniteSynthesisLP.fiber i s, m.prior.weights r * payoff m.value i s (f r)) ↔ _
    rw [fiber_eq m (fun r => f (Function.update r i a)) i s, fiber_eq m f i s]
  have hii : FiniteSynthesisLP.IsInterimIR m.data (fun r => (f r).1.weights) (fun r => (f r).2) ↔
      InterimParticipates m.prior m.value f := by
    simp only [FiniteSynthesisLP.IsInterimIR, utility_eq, InterimParticipates]
    change (∀ i s, (∑ r ∈ FiniteSynthesisLP.fiber i s, m.prior.weights r * 0) ≤
      ∑ r ∈ FiniteSynthesisLP.fiber i s, m.prior.weights r * payoff m.value i s (f r)) ↔ _
    simp only [mul_zero, sum_const_zero, fiber_eq]
  constructor
  · rintro ⟨ha, hd, he, hb, hi⟩
    exact ⟨fun r => (f r).1.weights_nonneg, fun r => (f r).1.total_of_fintype,
      fun r o h => ha r o (by simpa [Model.data] using h), fun h => hds.2 (hd h),
      fun h => hir.2 (he h), fun h => hbi.2 (hb h), fun h => hii.2 (hi h)⟩
  · intro h
    exact ⟨fun r o hn => h.forbidden r o (by simpa [Model.data] using hn),
      fun e => hds.1 (h.dsic e),
      fun e => hir.1 (h.exPostIR e), fun e => hbi.1 (h.bic e), fun e => hii.1 (h.interimIR e)⟩

omit [∀ i, DecidableEq (T i)] in
/-- For every direct rule, the compiled objective on its lottery weights and signed charges
equals the designer's expected payoff under the joint prior. No feasibility hypothesis is needed. -/
theorem objective_eq (m : Model T O) (f : Rule T O) :
    FiniteSynthesisLP.objective m.data (fun r => (f r).1.weights) (fun r => (f r).2) =
      objective m.prior m.benefit m.chargeWeight f := by
  simp only [FiniteSynthesisLP.objective, Model.data, objective, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  congr 1
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro o _
  rw [mul_comm (m.benefit r o)]

variable [DecidableEq O]

/-- **Soundness.** Any feasible real matrix point constructs an admissible semantic mechanism.
The mechanism has the same lottery probabilities, signed charges and designer value. -/
theorem exists_rule_of_point {req : FiniteSynthesisLP.Requirements} (m : Model T O)
    {x : FiniteSynthesisLP.Col T O → ℝ} (hx : FiniteSynthesisLP.IsLPFeasible req m.data x) :
    ∃ f : Rule T O, Admissible req m f ∧
      (∀ r o, (f r).1.weights o = FiniteSynthesisLP.decodeQ x r o) ∧
      (∀ r, (f r).2 = FiniteSynthesisLP.decodeT x r) ∧
      objective m.prior m.benefit m.chargeWeight f =
        dotProduct (FiniteSynthesisLP.objectiveCoeff m.data) x := by
  obtain ⟨h, ho⟩ := FiniteSynthesisLP.isFeasibleRule_decode hx
  let f := ruleOfRows (FiniteSynthesisLP.decodeQ x) (FiniteSynthesisLP.decodeT x)
    h.nonneg h.sum_eq_one
  have hq : (fun r o => (f r).1.weights o) = FiniteSynthesisLP.decodeQ x := by
    funext r o
    exact StdSimplex.ofWeights_weights _ (h.nonneg r) (h.sum_eq_one r) o
  have ht : (fun r => (f r).2) = FiniteSynthesisLP.decodeT x := rfl
  refine ⟨f, (admissible_iff _ _ _).2 ?_, fun r o => congrFun (congrFun hq r) o,
    fun r => congrFun ht r, ?_⟩
  · simpa only [hq, ht] using h
  · rw [← objective_eq, hq, ht]
    exact ho.symm

/-- **Completeness.** Every admissible real semantic mechanism gives a feasible matrix point
with the same decoded lottery weights, net charges and objective value. Charges may be negative. -/
theorem exists_point_of_rule {req : FiniteSynthesisLP.Requirements} (m : Model T O)
    {f : Rule T O} (hf : Admissible req m f) :
    ∃ x : FiniteSynthesisLP.Col T O → ℝ, FiniteSynthesisLP.IsLPFeasible req m.data x ∧
      FiniteSynthesisLP.decodeQ x = (fun r o => (f r).1.weights o) ∧
      FiniteSynthesisLP.decodeT x = (fun r => (f r).2) ∧
      dotProduct (FiniteSynthesisLP.objectiveCoeff m.data) x =
        objective m.prior m.benefit m.chargeWeight f := by
  obtain ⟨hp, hq, ht, ho⟩ := FiniteSynthesisLP.isLPFeasible_encode ((admissible_iff _ _ _).1 hf)
  exact ⟨_, hp, hq, ht, ho.trans (objective_eq m f)⟩

/-- The two optimization problems have exactly the same feasible objective values; unlike an
optimal-witness statement this applies also when the feasible set is empty. -/
theorem attainable_iff (req : FiniteSynthesisLP.Requirements) (m : Model T O) (z : ℝ) :
    (∃ f : Rule T O, Admissible req m f ∧ objective m.prior m.benefit m.chargeWeight f = z) ↔
      ∃ x : FiniteSynthesisLP.Col T O → ℝ, FiniteSynthesisLP.IsLPFeasible req m.data x ∧
        dotProduct (FiniteSynthesisLP.objectiveCoeff m.data) x = z := by
  constructor
  · rintro ⟨f, hf, he⟩
    obtain ⟨x, hx, -, -, ho⟩ := exists_point_of_rule m hf
    exact ⟨x, hx, ho.trans he⟩
  · rintro ⟨x, hx, he⟩
    obtain ⟨f, hf, -, -, ho⟩ := exists_rule_of_point m hx
    exact ⟨f, hf, ho.trans he⟩

end LPBridge

end MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis
