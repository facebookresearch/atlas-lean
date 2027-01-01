/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.ChainOfThoughtLikelihood
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
**Tests of the bounds with several chains and of the averaged estimate.** With two chains of
probabilities $1/2$ each, under which the answer has probability $1/4$ and $3/4$, the bounds with
one and two chains are $\tfrac12 \log \tfrac3{16}$ and $\tfrac14 \log \tfrac3{64}$, strictly
increasing and strictly below $\log \tfrac12$, and the rate gives a gap at most $1/(4n)$ with $n$
chains. With two draws, the estimate averaged over the answers has an explicit form, and for a
logistic law of the chains and a fixed law of the answers the averaged estimate has at most the
variance of the leave-one-out estimate.

Source: derived here.
-/

namespace CSLibExtTest.MachineLearning.ChainOfThoughtLikelihood

open Cslib.MachineLearning ChainOfThoughtLikelihood LeaveOneOutBaseline Finset
open scoped Gradient

/-! ### Two chains -/

-- The law of the chains and the probabilities of the answer.
private noncomputable def q₂ : Bool → ℝ := fun _ => 1 / 2
private noncomputable def p₂ : Bool → ℝ := fun b => if b then 3 / 4 else 1 / 4

private theorem chainBound_one :
    chainBound q₂ p₂ 1 = 1 / 2 * Real.log (3 / 4) + 1 / 2 * Real.log (1 / 4) := by
  rw [chainBound, ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
  simp [q₂, p₂]

private theorem chainBound_two :
    chainBound q₂ p₂ 2 = 1 / 4 * Real.log (3 / 4) + 1 / 2 * Real.log (1 / 2) +
      1 / 4 * Real.log (1 / 4) := by
  rw [chainBound, ← (piFinTwoEquiv fun _ => Bool).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Fin.sum_univ_two, Fin.prod_univ_two, piFinTwoEquiv_symm_apply,
    Fin.cons_zero, Fin.cons_one, q₂, p₂, ↓reduceIte, Bool.false_eq_true]
  norm_num
  ring

-- With one and two chains the bounds increase strictly and stay strictly below `log (1 / 2)`,
-- the logarithm of the probability of the answer.
theorem chainBound_two_chains :
    chainBound q₂ p₂ 1 < chainBound q₂ p₂ 2 ∧ chainBound q₂ p₂ 2 < Real.log (1 / 2) := by
  have h4 : Real.log (1 / 4) = 2 * Real.log (1 / 2) := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h3 : Real.log (3 / 4) < 0 := Real.log_neg (by norm_num) (by norm_num)
  rw [chainBound_one, chainBound_two, h4]
  constructor <;> linarith

-- The rate: with `n` chains, the gap is at most `1 / (4 n)`.
theorem chainBound_two_chains_rate (n : ℕ) (hn : 1 ≤ n) :
    Real.log (1 / 2) - chainBound q₂ p₂ n ≤ 1 / (4 * n) := by
  have h := (chainBound_bounds (q := q₂) (p := p₂) (fun _ => by norm_num [q₂])
    (by simp [q₂]) fun b => by cases b <;> norm_num [p₂]).2.2.1 (1 / 4)
    (by norm_num) (fun b _ => by cases b <;> norm_num [p₂]) n hn
  have hpb : ∑ c, q₂ c * p₂ c = 1 / 2 := by
    simp [q₂, p₂]
    norm_num
  have hV : ∑ c, q₂ c * (p₂ c - ∑ c', q₂ c' * p₂ c') ^ 2 = 1 / 16 := by
    rw [hpb]
    simp [q₂, p₂]
    norm_num
  rw [hV, hpb] at h
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  calc Real.log (1 / 2) - chainBound q₂ p₂ n ≤ 1 / 16 / (2 * n * (1 / 4) * (1 / 2)) := h.2
    _ = 1 / (4 * n) := by field_simp; ring

/-! ### Two draws for the averaged estimate -/

variable {E C A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

-- With two draws, each chain is compared with the other one.
theorem averagedDirection_two (p : E → PMF C) (q : E → C → PMF A) (ans : A) (c : Fin 2 → C)
    (θₜ : E) :
    averagedDirection p q ans c θₜ = (1 / 2 : ℝ) •
      ((((q θₜ (c 0) ans).toReal - (q θₜ (c 1) ans).toReal) •
          ∇ (fun θ => Real.log (p θ (c 0)).toReal) θₜ + ∇ (fun θ => (q θ (c 0) ans).toReal) θₜ) +
        (((q θₜ (c 1) ans).toReal - (q θₜ (c 0) ans).toReal) •
          ∇ (fun θ => Real.log (p θ (c 1)).toReal) θₜ +
            ∇ (fun θ => (q θ (c 1) ans).toReal) θₜ)) := by
  have e0 : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have e1 : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
  simp only [averagedDirection, Fin.sum_univ_two, e0, e1, sum_singleton]
  norm_num

/-! ### A logistic law of the chains -/

-- The law on `Bool` that gives `true` the probability `r`.
private noncomputable def bern (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal (if b then r else 1 - r)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add h0 (by linarith)]
    simp)

private theorem bern_apply (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (b : Bool) :
    bern r h0 h1 b = ENNReal.ofReal (if b then r else 1 - r) := rfl

private theorem bern_toReal (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (b : Bool) :
    (bern r h0 h1 b).toReal = if b then r else 1 - r := by
  rw [bern_apply, ENNReal.toReal_ofReal]
  split_ifs <;> linarith

private theorem bern_pos (r : ℝ) (h0 : 0 < r) (h1 : r < 1) (b : Bool) :
    0 < bern r h0.le h1.le b := by
  rw [bern_apply, ENNReal.ofReal_pos]
  split_ifs <;> linarith

-- The logistic function.
private noncomputable def sigm (θ : ℝ) : ℝ := 1 / (1 + Real.exp (-θ))

private theorem sigm_pos (θ : ℝ) : 0 < sigm θ := by
  unfold sigm
  positivity

private theorem sigm_lt_one (θ : ℝ) : sigm θ < 1 := by
  unfold sigm
  rw [div_lt_one (by positivity)]
  linarith [Real.exp_pos (-θ)]

private theorem differentiable_sigm : Differentiable ℝ sigm := by
  unfold sigm
  exact (differentiable_const _).div ((differentiable_const _).add
    (Real.differentiable_exp.comp differentiable_neg)) fun θ => by positivity

-- Chains with a logistic law in the parameter, and answers whose law depends on the chain only.
private noncomputable def chainLaw (θ : ℝ) : PMF Bool :=
  bern (sigm θ) (sigm_pos θ).le (sigm_lt_one θ).le

private noncomputable def answerLaw (_ : ℝ) (c : Bool) : PMF Bool :=
  bern (if c then 3 / 4 else 1 / 4) (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)

-- For two draws of this model, the averaged estimate has at most the variance of the
-- leave-one-out estimate.
theorem logistic_variance_le (θₜ : ℝ) :
    let g : (Fin 2 → Bool) → (Fin 2 → Bool) → ℝ := fun c a =>
      leaveOneOutDirection (fun θ (_ : Unit) (y : Bool × Bool) =>
        (chainLaw θ y.1).toReal * (answerLaw θ y.1 y.2).toReal)
        (fun _ y => if y.2 = true then 1 else 0) () (fun i => (c i, a i)) θₜ
    let G : ℝ := ∇ (fun θ => ∑ c, (chainLaw θ c).toReal * (answerLaw θ c true).toReal) θₜ
    ∑ c : Fin 2 → Bool, (∏ i, (chainLaw θₜ (c i)).toReal) *
        ‖averagedDirection chainLaw answerLaw true c θₜ - G‖ ^ 2 ≤
      ∑ c : Fin 2 → Bool, ∑ a : Fin 2 → Bool,
        (∏ i, (chainLaw θₜ (c i)).toReal * (answerLaw θₜ (c i) (a i)).toReal) *
          ‖g c a - G‖ ^ 2 := by
  intro g G
  have hp : ∀ c, 0 < chainLaw θₜ c := fun c => bern_pos _ (sigm_pos θₜ) (sigm_lt_one θₜ) c
  have hq : ∀ c a, 0 < answerLaw θₜ c a := fun c a =>
    bern_pos _ (by split_ifs <;> norm_num) (by split_ifs <;> norm_num) a
  have hdp : ∀ c, DifferentiableAt ℝ (fun θ => (chainLaw θ c).toReal) θₜ := by
    intro c
    have e : (fun θ => (chainLaw θ c).toReal) = fun θ => if c then sigm θ else 1 - sigm θ := by
      funext θ
      exact bern_toReal _ _ _ c
    rw [e]
    cases c
    · exact DifferentiableAt.const_sub (differentiable_sigm θₜ) 1
    · exact differentiable_sigm θₜ
  have hdq : ∀ c a, DifferentiableAt ℝ (fun θ => (answerLaw θ c a).toReal) θₜ := fun c a =>
    differentiableAt_const _
  obtain ⟨-, -, -, h⟩ := averagedDirection_variance chainLaw answerLaw true θₜ le_rfl hp hq hdp hdq
  have h0 : 0 ≤ ∑ c : Fin 2 → Bool, ∑ a : Fin 2 → Bool,
      (∏ i, (chainLaw θₜ (c i)).toReal * (answerLaw θₜ (c i) (a i)).toReal) *
        ‖g c a - averagedDirection chainLaw answerLaw true c θₜ‖ ^ 2 :=
    sum_nonneg fun c _ => sum_nonneg fun a _ => mul_nonneg (prod_nonneg fun i _ =>
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (sq_nonneg _)
  exact h ▸ le_add_of_nonneg_right h0

end CSLibExtTest.MachineLearning.ChainOfThoughtLikelihood
