/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.IIDRepeatProbability
public import MathlibExt.Probability.ProbabilityMassFunction.Expectation

/-!
# Individual and cumulative minimax prediction risk

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §32.1.4, Proposition 32.7, (32.23)–(32.25), p. 611. The proposition
compares risks of distribution estimators with loss on pairs of laws. This formalization adapts
the comparison and random-prefix argument to randomized actions with nonnegative loss depending
on the parameter, action and next observation.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
-/

public section

namespace InformationTheory.SequentialPrediction

open Finset
open scoped ENNReal

variable {Θ Z A : Type*} [Fintype Z]

/-- **Risk of a prediction rule.** Let $P_\theta$ be a probability distribution on a finite
observation alphabet, indexed by a parameter $\theta$. A rule maps $k$ past observations to a
probability mass function on actions. Its risk at $\theta$ is the expected loss when the $k$
observations are independent draws from $P_\theta$, an action is drawn from the rule's output and
scored on a further independent observation from $P_\theta$. The loss takes values in $[0, \infty]$
and may also depend on $\theta$, so parameter-dependent estimation losses are included.

Source: adapted from Y. Polyanskiy and Y. Wu,
[*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
prepublication version of August 16, 2024, §32.1.4, (32.23) and (32.24), p. 611, where the
estimators take values in distributions on the observation space and the loss is a function of the
true and the estimated distribution. -/
@[expose] noncomputable def iidPredictionRisk (P : Θ → PMF Z) (loss : Θ → A → Z → ℝ≥0∞)
    {k : ℕ} (q : (Fin k → Z) → PMF A) (θ : Θ) : ℝ≥0∞ :=
  ((P θ).iidTuple k).expectENN fun w ↦ (q w).expectENN fun a ↦ (P θ).expectENN (loss θ a)

/-- **Individual minimax risk.** $R_n$ is the least worst-case risk of predicting observation
$n$ using $n-1$ past observations. Stages are numbered starting at one.

Source: adapted from Y. Polyanskiy and Y. Wu,
[*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
prepublication version of August 16, 2024, §32.1.4, (32.24), p. 611 (one-step minimax risk), where
the estimators take values in distributions on the observation space and the loss is a function of
the true and the estimated distribution. -/
@[expose] noncomputable def individualRisk (P : Θ → PMF Z) (loss : Θ → A → Z → ℝ≥0∞)
    (n : ℕ) : ℝ≥0∞ :=
  ⨅ q : (Fin (n-1) → Z) → PMF A, ⨆ θ, iidPredictionRisk P loss q θ

/-- **Cumulative minimax risk.** $C_n$ is the infimum, over sequential randomized rules for $n$
stages, of the worst case over the parameter of the sum of the stages' risks. For $i < n$, stage
$i + 1$ reads exactly the first $i$ observations. As for the risk of a prediction rule, the
observation alphabet is finite, $(P_\theta)$ is a family of probability distributions on it, the
loss takes values in $[0, \infty]$, and under parameter $\theta$ the observations are independent
draws from $P_\theta$.

Source: adapted from Y. Polyanskiy and Y. Wu,
[*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
prepublication version of August 16, 2024, §32.1.4, (32.23), p. 611 (cumulative minimax risk),
where the estimators take values in distributions on the observation space and the loss is a
function of the true and the estimated distribution. -/
@[expose] noncomputable def cumulativeRisk (P : Θ → PMF Z) (loss : Θ → A → Z → ℝ≥0∞)
    (n : ℕ) : ℝ≥0∞ :=
  ⨅ q : (i : Fin n) → (Fin i.val → Z) → PMF A, ⨆ θ, ∑ i, iidPredictionRisk P loss (q i) θ

private theorem expect_init (p : PMF Z) {k : ℕ} (f : (Fin k → Z) → ℝ≥0∞) :
    ((p.iidTuple (k+1)).expectENN fun w ↦ f (Fin.init w)) = (p.iidTuple k).expectENN f := by
  simp only [PMF.expectENN_eq_sum, PMF.iidTuple_apply]
  rw [← (Fin.snocEquiv (fun _ : Fin (k+1) ↦ Z)).sum_comp
    (fun w ↦ (∏ i, p (w i)) * f (Fin.init w)), Fintype.sum_prod_type]
  have term (a : Z) (w : Fin k → Z) :
      (∏ i, p (Fin.snoc (α := fun _ : Fin (k+1) ↦ Z) w a i)) *
        f (Fin.init (α := fun _ : Fin (k+1) ↦ Z) (Fin.snoc (α := fun _ : Fin (k+1) ↦ Z) w a)) =
      p a * ((∏ i, p (w i)) * f w) := by
    rw [Fin.prod_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.init_snoc]; ac_rfl
  simp only [Fin.snocEquiv, Equiv.coe_fn_mk, term, ← mul_sum, ← sum_mul,
    ← tsum_fintype (L := .unconditional Z) (fun a ↦ p a), p.tsum_coe, one_mul]

private theorem expect_prefix (p : PMF Z) {k n : ℕ} (h : k ≤ n) (f : (Fin k → Z) → ℝ≥0∞) :
    ((p.iidTuple n).expectENN fun w ↦ f (w ∘ Fin.castLE h)) = (p.iidTuple k).expectENN f := by
  induction n, h using Nat.le_induction with
  | base => simp only [Fin.castLE_rfl, Function.comp_id]
  | succ n h ih =>
    exact (expect_init p (fun w ↦ f (w ∘ Fin.castLE h))).trans ih

private theorem expect_bind {U V : Type*} (p : PMF U) (K : U → PMF V) (f : V → ℝ≥0∞) :
    (p.bind K).expectENN f = p.expectENN (fun u ↦ (K u).expectENN f) := by
  simp only [PMF.expectENN, PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left,
    mul_assoc]
  exact tsum_comm

private abbrev Strategy (Z A : Type*) (n : ℕ) := (i : Fin n) → (Fin i.val → Z) → PMF A

/-- **Random-time prefix predictor.** Given $n$ observations and an $(n + 1)$-stage strategy,
choose a stage uniformly and apply its decision rule to just the prefix it would have seen.

Source: adapted from Y. Polyanskiy and Y. Wu,
[*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
prepublication version of August 16, 2024, §32.1.4, proof of Proposition 32.7, p. 611 (the
randomized predictor for the first inequality of (32.25)), stated there for estimators with values
in distributions on the observation space. -/
@[expose] noncomputable def randomTimeRule {n : ℕ}
    (q : (i : Fin (n + 1)) → (Fin i.val → Z) → PMF A) (w : Fin n → Z) : PMF A :=
  (PMF.uniformFintype (Fin (n + 1))).bind fun i ↦ q i (w ∘ Fin.castLE (Nat.le_of_lt_succ i.isLt))

private theorem randomTime_risk (P : Θ → PMF Z) (loss : Θ → A → Z → ℝ≥0∞) {n : ℕ}
    (q : Strategy Z A (n + 1)) (θ : Θ) :
    ((n+1 : ℕ) : ℝ≥0∞) * iidPredictionRisk P loss (randomTimeRule q) θ =
      ∑ i, iidPredictionRisk P loss (q i) θ := by
  let f (i : Fin (n + 1)) (w : Fin i.val → Z) :=
    (q i w).expectENN fun a ↦ (P θ).expectENN (loss θ a)
  let g (i : Fin (n + 1)) (w : Fin n → Z) := f i (w ∘ Fin.castLE (Nat.le_of_lt_succ i.isLt))
  let N : ℝ≥0∞ := (n+1 : ℕ)
  have he (w : Fin n → Z) : ((randomTimeRule q w).expectENN fun a ↦ (P θ).expectENN (loss θ a)) =
      N⁻¹ * ∑ i, g i w := by
        rw [randomTimeRule, expect_bind, PMF.expectENN_uniformOfFintype, Fintype.card_fin]
  have hc (p : PMF (Fin n → Z)) : p.expectENN (fun w ↦ N⁻¹ * ∑ i, g i w) =
      N⁻¹ * p.expectENN (fun w ↦ ∑ i, g i w) := by
    simp only [PMF.expectENN, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun w ↦ mul_left_comm ..
  change N * ((P θ).iidTuple n).expectENN _ = _
  simp_rw [he]
  rw [hc, ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (ENNReal.natCast_ne_top _), one_mul,
    PMF.expectENN_sum]
  exact sum_congr rfl fun i _ ↦ expect_prefix (P θ) (Nat.le_of_lt_succ i.isLt) (f i)

private theorem lower (P : Θ → PMF Z) (loss : Θ → A → Z → ℝ≥0∞) (n : ℕ) :
    ((n+1 : ℕ) : ℝ≥0∞) * individualRisk P loss (n + 1) ≤ cumulativeRisk P loss (n + 1) := by
  apply le_iInf
  intro q
  calc _ ≤ ((n+1 : ℕ) : ℝ≥0∞) * (⨆ θ, iidPredictionRisk P loss (randomTimeRule q) θ) := by
         exact mul_le_mul_of_nonneg_left
           (iInf_le (fun p ↦ ⨆ θ, iidPredictionRisk P loss p θ) (randomTimeRule q)) (by positivity)
       _ ≤ _ := by
         rw [ENNReal.mul_iSup]
         exact iSup_mono fun θ ↦ (randomTime_risk P loss q θ).le

private theorem extend_le (P : Θ → PMF Z) (loss : Θ → A → Z → ℝ≥0∞) (n : ℕ) :
    cumulativeRisk P loss (n + 1) ≤ cumulativeRisk P loss n + individualRisk P loss (n + 1) := by
  apply ENNReal.le_iInf_add_iInf
  intro q p
  let Q : Strategy Z A (n + 1) := Fin.lastCases (motive := fun i ↦ (Fin i.val → Z) → PMF A) p q
  refine iInf_le_of_le Q <| iSup_le fun θ ↦ ?_
  rw [Fin.sum_univ_castSucc]
  simp only [Q, Fin.lastCases_castSucc, Fin.lastCases_last]
  exact add_le_add (le_iSup (fun η ↦ ∑ i, iidPredictionRisk P loss (q i) η) θ)
    (le_iSup (fun η ↦ iidPredictionRisk P loss p η) θ)

private theorem cumulative_le_sum (P : Θ → PMF Z) (loss : Θ → A → Z → ℝ≥0∞) (n : ℕ) :
    cumulativeRisk P loss n ≤ ∑ j ∈ range n, individualRisk P loss (j+1) := by
  induction n with
  | zero =>
    refine iInf_le_of_le (fun i : Fin 0 ↦ Fin.elim0 i) ?_
    simp
  | succ n ih =>
    rw [sum_range_succ]
    exact (extend_le P loss n).trans (add_le_add ih le_rfl)

/-- **Comparison of minimax prediction values.** Let $(P_\theta)_{\theta \in \Theta}$ be probability
distributions on a finite observation alphabet, and let the loss, with values in $[0, \infty]$,
depend on the parameter, the action and the observation. Under parameter $\theta$, the
observations, including the one being predicted, are independent draws from $P_\theta$. For
$t \ge 1$ let $R_t$ be the individual minimax risk of predicting observation $t$ from $t - 1$ past
observations, and for $t \ge 0$ let $C_t$ be the cumulative minimax risk of $t$ sequential
predictions. For every $N \ge 1$, $N R_N \le C_N \le C_{N-1} + R_N \le \sum_{t=1}^{N} R_t$. Each
decision can be randomized, with no requirement that a minimizing strategy exist.

Source: adapted from Y. Polyanskiy and Y. Wu,
[*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
prepublication version of August 16, 2024, §32.1.4, Proposition 32.7, (32.25), p. 611, which states
it for estimators with values in distributions on the observation space and a loss of the true and
the estimated distribution with values in the extended reals; here the observation alphabet is
finite, the action set is arbitrary, the loss is a function of the parameter, the action and the
predicted observation with values in $[0, \infty]$, and the rules return probability mass functions
on actions. -/
theorem minimax_prediction_chain (P : Θ → PMF Z) (loss : Θ → A → Z → ℝ≥0∞) (n : ℕ) :
    let R := individualRisk P loss
    let C := cumulativeRisk P loss
    (((n+1 : ℕ) : ℝ≥0∞) * R (n + 1) ≤ C (n + 1)) ∧
      C (n + 1) ≤ C n + R (n + 1) ∧ C n + R (n + 1) ≤ ∑ j ∈ range (n + 1), R (j+1) := by
  refine ⟨lower P loss n, extend_le P loss n, ?_⟩
  rw [sum_range_succ]
  exact add_le_add (cumulative_le_sum P loss n) le_rfl

end InformationTheory.SequentialPrediction
