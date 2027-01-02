/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Hedge
import Mathlib.Analysis.Complex.Exponential

/-!
# Hedge: the variance form of the regret bound

Over the setting of `CSLibExt.MachineLearning.Hedge` (weights multiplied by `exp (-η ℓ i)` after
each round, the algorithm paying the weighted average loss `roundLoss`), this file bounds the
regret of Hedge by the summed variances of the losses under the played distributions:

* `algVar`: the summed variances `∑_t ∑_j p_t(j) (ℓ_t(j) - m_t)²`, where `p_t` is the played
  distribution and `m_t = roundLoss` its mean loss.
* `algLoss_le_var`: for `0 < η ≤ 1` and losses in `[0, 1]`, the regret against every expert `i`
  is at most `log n / η + η * algVar`.
* `algVar_le_algSq`: the variance of a round is at most its second moment (`roundSq`), so the
  bound is never weaker than the second-order bound `algLoss_le_sq` of the same coefficient, under
  these hypotheses. It is much stronger when all the experts' losses are shifted by a common
  amount, which leaves the variances unchanged.

## Implementation notes

The proof follows that of `algLoss_le_sq`. A round multiplies the total weight by
`∑_j p(j) exp (-η ℓ_j) = exp (-η m) ∑_j p(j) exp (-η (ℓ_j - m))`. Since `|η (ℓ_j - m)| ≤ 1`,
Mathlib's `Real.abs_exp_sub_one_sub_id_le` gives `exp x ≤ 1 + x + x²`, and the first-order terms
cancel because `m` is the mean, so the factor is at most
`exp (-η m) (1 + η² V) ≤ exp (-η m + η² V)`.

## References

* N. Cesa-Bianchi, Y. Mansour and G. Stoltz, *Improved Second-Order Bounds for Prediction with
  Expert Advice*, Machine Learning, 2007 (not read; unverified), as background.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.Hedge

open Finset Real

variable {n : ℕ}

/-- **Summed variances of the Hedge losses.** Let $\eta$ be a learning rate, $w \in \mathbb{R}^n$
initial weights on $n$ experts and $\ell_1, \dots, \ell_T \in \mathbb{R}^n$ the losses of $T$
rounds. Set $w_1 = w$ and $w_{t+1}(j) = w_t(j) e^{-\eta \ell_t(j)}$, let $W_t = \sum_j w_t(j)$ be
the total weight of round $t$ and $m_t = \bigl(\sum_j w_t(j) \ell_t(j)\bigr) / W_t$ the
algorithm's loss in that round. The summed variance is
$\sum_{t=1}^T \bigl(\sum_j w_t(j) (\ell_t(j) - m_t)^2\bigr) / W_t$, the sum over the rounds of the
variance of that round's losses under $w_t / W_t$, which for positive weights is the played
distribution; a round whose total weight is $0$ contributes $0$. -/
noncomputable def algVar (η : ℝ) : List (Fin n → ℝ) → (Fin n → ℝ) → ℝ
  | [], _ => 0
  | ℓ :: ls, w => (∑ i, w i * (ℓ i - roundLoss w ℓ) ^ 2) / total w + algVar η ls (update η w ℓ)

-- The variance of a round is at most its second moment: `∑ w (ℓ - m)² = ∑ w ℓ² - m² W`.
theorem roundVar_le_roundSq (w ℓ : Fin n → ℝ) :
    (∑ i, w i * (ℓ i - roundLoss w ℓ) ^ 2) / total w ≤ roundSq w ℓ := by
  rcases eq_or_ne (total w) 0 with hW | hW
  · simp [roundSq, hW]
  have hsum : ∑ i, w i * ℓ i = roundLoss w ℓ * total w := by
    rw [roundLoss, div_mul_cancel₀ _ hW]
  have hexp : ∑ i, w i * (ℓ i - roundLoss w ℓ) ^ 2 =
      ∑ i, w i * ℓ i ^ 2 - roundLoss w ℓ ^ 2 * total w := by
    have e : ∀ i, w i * (ℓ i - roundLoss w ℓ) ^ 2 =
        w i * ℓ i ^ 2 - 2 * roundLoss w ℓ * (w i * ℓ i) + roundLoss w ℓ ^ 2 * w i :=
      fun i => by ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, hsum]
    rw [total]
    ring
  rw [hexp, roundSq, sub_div, mul_div_assoc, div_self hW, mul_one]
  linarith [sq_nonneg (roundLoss w ℓ)]

-- The summed variances are at most the summed second moments.
theorem algVar_le_algSq (η : ℝ) :
    ∀ (ls : List (Fin n → ℝ)) (w : Fin n → ℝ), algVar η ls w ≤ algSq η ls w
  | [], w => by simp [algVar, algSq]
  | ℓ :: ls, w => by
      simp only [algVar, algSq]
      exact add_le_add (roundVar_le_roundSq w ℓ) (algVar_le_algSq η ls _)

-- A round multiplies the total weight by at most `exp (-η m + η² V)`.
private theorem total_update_le_var {η : ℝ} {w ℓ : Fin n → ℝ} (hw : ∀ i, 0 < w i) (hn : 0 < n)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hℓ0 : ∀ i, 0 ≤ ℓ i) (hℓ1 : ∀ i, ℓ i ≤ 1) :
    total (update η w ℓ) ≤ total w * exp (-η * roundLoss w ℓ +
      η ^ 2 * ((∑ i, w i * (ℓ i - roundLoss w ℓ) ^ 2) / total w)) := by
  have hW : 0 < total w := sum_pos (fun i _ => hw i) ⟨⟨0, hn⟩, mem_univ _⟩
  set m := roundLoss w ℓ with hm
  have hsum : ∑ i, w i * ℓ i = m * total w := by
    rw [hm, roundLoss, div_mul_cancel₀ _ hW.ne']
  -- The mean loss lies in `[0, 1]`.
  have hm0 : 0 ≤ m := div_nonneg (sum_nonneg fun i _ => mul_nonneg (hw i).le (hℓ0 i)) hW.le
  have hm1 : m ≤ 1 := by
    rw [hm, roundLoss, div_le_one hW]
    exact sum_le_sum fun i _ => mul_le_of_le_one_right (hw i).le (hℓ1 i)
  -- Each centred exponent has absolute value at most `1`.
  have hx : ∀ i, |-η * (ℓ i - m)| ≤ 1 := fun i => by
    have h1 : |ℓ i - m| ≤ 1 := abs_le.2 ⟨by linarith [hℓ0 i], by linarith [hℓ1 i]⟩
    rw [abs_mul, abs_neg, abs_of_nonneg hη0]
    nlinarith [abs_nonneg (ℓ i - m)]
  have hexp : ∀ i, exp (-η * ℓ i) ≤ exp (-η * m) * (1 + -η * (ℓ i - m) + (-η * (ℓ i - m)) ^ 2) :=
    fun i => by
      have h := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (hx i))).2
      have e : exp (-η * ℓ i) = exp (-η * m) * exp (-η * (ℓ i - m)) := by
        rw [← exp_add]; congr 1; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
  set V := (∑ i, w i * (ℓ i - m) ^ 2) / total w with hV
  have hVsum : ∑ i, w i * (ℓ i - m) ^ 2 = V * total w := by
    rw [hV, div_mul_cancel₀ _ hW.ne']
  have hbound : total (update η w ℓ) ≤ exp (-η * m) * (total w * (1 + η ^ 2 * V)) := by
    unfold update
    rw [total]
    calc ∑ i, w i * exp (-η * ℓ i)
        ≤ ∑ i, w i * (exp (-η * m) * (1 + -η * (ℓ i - m) + (-η * (ℓ i - m)) ^ 2)) :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hexp i) (hw i).le
      _ = exp (-η * m) * (∑ i, w i - η * (∑ i, w i * ℓ i - m * ∑ i, w i) +
            η ^ 2 * ∑ i, w i * (ℓ i - m) ^ 2) := by
          have e : ∀ i, w i * (exp (-η * m) * (1 + -η * (ℓ i - m) + (-η * (ℓ i - m)) ^ 2)) =
              exp (-η * m) * (w i - η * (w i * ℓ i - m * w i) + η ^ 2 * (w i * (ℓ i - m) ^ 2)) :=
            fun i => by ring
          simp only [e, ← mul_sum, sum_add_distrib, sum_sub_distrib]
      _ = exp (-η * m) * (total w * (1 + η ^ 2 * V)) := by
          rw [hsum, hVsum, ← total]
          ring
  calc total (update η w ℓ) ≤ exp (-η * m) * (total w * (1 + η ^ 2 * V)) := hbound
    _ ≤ exp (-η * m) * (total w * exp (η ^ 2 * V)) := by
        gcongr
        linarith [add_one_le_exp (η ^ 2 * V)]
    _ = total w * exp (-η * m + η ^ 2 * V) := by
        rw [exp_add]; ring

-- Over a run, the total weight is at most `W exp (-η L + η² V)`.
private theorem total_weights_le_var {η : ℝ} (hn : 0 < n) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    ∀ (ls : List (Fin n → ℝ)) (w : Fin n → ℝ), (∀ i, 0 < w i) → Bounded ls →
    total (weights η ls w) ≤ total w * exp (-η * algLoss η ls w + η ^ 2 * algVar η ls w)
  | [], w, _, _ => by simp [weights, algLoss, algVar]
  | ℓ :: ls, w, hw, hb => by
      have hb' : Bounded ls := fun ℓ' h => hb ℓ' (List.mem_cons_of_mem _ h)
      have hℓ := hb ℓ List.mem_cons_self
      have ih := total_weights_le_var hn hη0 hη1 ls (update η w ℓ) (update_pos hw ℓ) hb'
      have hstep := total_update_le_var hw hn hη0 hη1 (fun i => (hℓ i).1) (fun i => (hℓ i).2)
      simp only [weights, algLoss, algVar]
      calc total (weights η ls (update η w ℓ))
          ≤ total (update η w ℓ) *
              exp (-η * algLoss η ls (update η w ℓ) + η ^ 2 * algVar η ls (update η w ℓ)) := ih
        _ ≤ total w * exp (-η * roundLoss w ℓ +
              η ^ 2 * ((∑ i, w i * (ℓ i - roundLoss w ℓ) ^ 2) / total w)) *
              exp (-η * algLoss η ls (update η w ℓ) + η ^ 2 * algVar η ls (update η w ℓ)) :=
          mul_le_mul_of_nonneg_right hstep (exp_pos _).le
        _ = total w * exp (-η * (roundLoss w ℓ + algLoss η ls (update η w ℓ)) +
              η ^ 2 * ((∑ i, w i * (ℓ i - roundLoss w ℓ) ^ 2) / total w +
                algVar η ls (update η w ℓ))) := by
          rw [mul_assoc, ← exp_add]; ring_nf

/-- **The variance form of the Hedge regret bound.** Let $0 < \eta \le 1$, and let
$\ell_1, \dots, \ell_T$ be loss vectors in $[0, 1]^n$ for $n$ experts. Run Hedge with learning
rate $\eta$ from unit weights, that is $w_1(j) = 1$ and $w_{t+1}(j) = w_t(j) e^{-\eta \ell_t(j)}$,
and let $p_t(j) = w_t(j) / \sum_k w_t(k)$ be the distribution played in round $t$, with mean loss
$m_t = \sum_j p_t(j) \ell_t(j)$ and variance $V_t = \sum_j p_t(j) (\ell_t(j) - m_t)^2$. Then for
every expert $i$,
$$\sum_{t=1}^T m_t \le \sum_{t=1}^T \ell_t(i) + \frac{\log n}{\eta} + \eta \sum_{t=1}^T V_t,$$
where $\log$ is the real logarithm: the regret against expert $i$ is at most
$\log n / \eta + \eta \sum_t V_t$.

Source: derived here. Background: N. Cesa-Bianchi, Y. Mansour and G. Stoltz, *Improved
Second-Order Bounds for Prediction with Expert Advice*, Machine Learning, 2007 (not read;
unverified). -/
theorem algLoss_le_var {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (ls : List (Fin n → ℝ)) (hb : Bounded ls) (i : Fin n) :
    algLoss η ls (fun _ => 1) ≤
      expertLoss i ls + log n / η + η * algVar η ls (fun _ => 1) := by
  have hn : 0 < n := Fin.pos i
  have hup := total_weights_le_var hn hη.le hη1 ls (fun _ => 1) (fun _ => one_pos) hb
  have htot : total (fun _ : Fin n => (1 : ℝ)) = n := by simp [total]
  rw [htot] at hup
  have hlow : weights η ls (fun _ => 1) i ≤ total (weights η ls fun _ => 1) :=
    single_le_sum (fun j _ => by rw [weights_apply]; positivity) (mem_univ i)
  rw [weights_apply, one_mul] at hlow
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have := log_le_log (exp_pos _) (hlow.trans hup)
  rw [log_exp, log_mul hnpos.ne' (exp_pos _).ne', log_exp] at this
  have key : η * algLoss η ls (fun _ => 1) ≤
      η * (expertLoss i ls + log n / η + η * algVar η ls (fun _ => 1)) := by
    rw [mul_add, mul_add, mul_div_cancel₀ _ hη.ne']
    nlinarith
  exact le_of_mul_le_mul_left key hη

end Cslib.MachineLearning.Hedge
