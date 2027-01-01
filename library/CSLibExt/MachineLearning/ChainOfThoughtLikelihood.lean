/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.VerifiableRewards.LeaveOneOutBaseline
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import MathlibExt.Probability.FiniteProbability

/-!
# Lower bounds of a log-likelihood with several chains of thought

A language model given a prompt $x$ first writes a chain of thought $c \sim \pi(\cdot \mid x)$ and
then an answer $a \sim \pi(\cdot \mid x, c)$. For a reference answer $a^*$ the log-likelihood
$\log \pi(a^* \mid x) = \log \mathbb{E}_c\, \pi(a^* \mid x, c)$ is bounded below, with $n$
independent chains $c_1, \dots, c_n$, by
$$L_n = \mathbb{E} \log \frac1n \sum_{i=1}^{n} \pi(a^* \mid x, c_i).$$
In the statements the chains range over a finite type `C` with law `q`, and `p c` stands for
$\pi(a^* \mid x, c)$; any positive `p` is allowed. The bound with `n` chains is `chainBound q p n`.

## Results

* `chainBound_bounds`: $L_n$ increases with $n$ and stays below $\log \bar p$, where
  $\bar p = \sum_c q(c) p(c)$; the gap with one chain is the relative entropy from `q` to the
  posterior law of the chain given the answer; and with $m$ a lower bound of `p` on the support of
  `q`, the gap with $n$ chains is at most $\mathrm{Var}_q(p) / (2 n m \bar p)$, so it decreases at
  the rate $1/n$ and $L_n \to \log \bar p$.
* `averagedDirection_variance`: for $n \ge 2$ independent pairs of a chain and an answer, the
  leave-one-out policy gradient estimate of the probability of $a^*$, with reward
  $1\{a = a^*\}$, has the estimate `averagedDirection`, which uses the probabilities of $a^*$
  after the sampled chains instead of the sampled answers, as conditional mean given the chains;
  both are unbiased, and the variance of the first is that of the second plus the mean square of
  their difference.

## Implementation notes

The expectation over $n$ independent draws is the sum over `Fin n → C` weighted by the products of
the laws. The bound with $n + 1$ chains is compared with the bound with $n$ chains through the
averages that leave one draw out, Jensen's inequality for the logarithm and the exchangeability
of the draws (`Fin.insertNthEquiv`); the rate uses
$-\log(1 + \delta) \le -\delta + \delta^2 / (2 \min(1, 1 + \delta))$ for $\delta > -1$, with
$1 + \delta = \bar X / \bar p$ for the average $\bar X$ of the draws. The leave-one-out estimate is
`Cslib.MachineLearning.LeaveOneOutBaseline.leaveOneOutDirection`, with the pairs of a chain and an
answer as responses; its conditional mean uses the expectations under independent draws with a
different law for each draw, `sum_prod_smul_apply_of_laws` and
`sum_prod_smul_smul_apply_of_laws`, and the score identities
`PMF.gradient_sum_toReal_mul` and `PMF.sum_toReal_smul_gradient_log_eq_zero`. The variance
identity is the theorem of Pythagoras for each choice of the chains.

## References

* [Y. Tang, S. Wang, L. Madaan and R. Munos, *Beyond Verifiable Rewards: Scaling Reinforcement
  Learning for Language Models to Unverifiable Data*, arXiv:2503.19618, 2025][tang2025beyond] (read:
  Sections 3, 4 and 5.2 and the appendix on variance reduction).
* Y. Burda, R. Grosse and R. Salakhutdinov, *Importance weighted autoencoders*, ICLR 2016
  (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.ChainOfThoughtLikelihood

open Finset Filter Topology InnerProductSpace LeaveOneOutBaseline
open scoped Gradient

/-! ### Lower bounds with several chains -/

section Bound

variable {C : Type*} [Fintype C]

-- The lower bound with `n` chains: the mean, over `n` independent chains `c i` with law `q`, of the
-- logarithm of the average of the `p (c i)`.
@[nolint docBlame]
noncomputable def chainBound (q p : C → ℝ) (n : ℕ) : ℝ :=
  ∑ c : Fin n → C, (∏ i, q (c i)) * Real.log ((∑ i, p (c i)) / n)

variable {q p : C → ℝ}

-- The weights of `n` independent draws add up to `1`.
private theorem sum_prod_eq_one (hq1 : ∑ c, q c = 1) (n : ℕ) :
    ∑ c : Fin n → C, ∏ i, q (c i) = 1 := by
  rw [← Fintype.prod_sum (fun _ c => q c)]
  simp [hq1]

-- The expectation of a function of one draw.
private theorem sum_prod_mul_apply (hq1 : ∑ c, q c = 1) {n : ℕ} (f : C → ℝ) (i : Fin n) :
    ∑ c : Fin n → C, (∏ k, q (c k)) * f (c i) = ∑ z, q z * f z := by
  simpa only [smul_eq_mul] using sum_prod_smul_apply q hq1 f i

-- The expectation of a product of functions of two different draws.
private theorem sum_prod_mul_mul_apply (hq1 : ∑ c, q c = 1) {n : ℕ} (a f : C → ℝ) {i j : Fin n}
    (hij : j ≠ i) :
    ∑ c : Fin n → C, (∏ k, q (c k)) * (a (c j) * f (c i)) =
      (∑ u, q u * a u) * ∑ z, q z * f z := by
  simpa only [smul_eq_mul] using sum_prod_smul_smul_apply q hq1 a f hij

-- The average of `n ≥ 1` draws has mean `∑ q p`.
private theorem sum_prod_mul_avg (hq1 : ∑ c, q c = 1) {n : ℕ} (hn : 1 ≤ n) :
    ∑ c : Fin n → C, (∏ k, q (c k)) * ((∑ i, p (c i)) / n) = ∑ z, q z * p z := by
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  simp_rw [mul_div_assoc', ← sum_div, mul_sum]
  rw [sum_comm]
  simp_rw [sum_prod_mul_apply hq1 p]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

-- The average of `n ≥ 1` draws has variance `∑ q (p - ∑ q p)² / n`.
private theorem sum_prod_mul_avg_sub_sq (hq1 : ∑ c, q c = 1) {n : ℕ} (hn : 1 ≤ n) :
    ∑ c : Fin n → C, (∏ k, q (c k)) * ((∑ i, p (c i)) / n - ∑ z, q z * p z) ^ 2 =
      (∑ z, q z * (p z - ∑ u, q u * p u) ^ 2) / n := by
  classical
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set m := ∑ u, q u * p u with hm
  set d : C → ℝ := fun z => p z - m with hd
  have hd0 : ∑ z, q z * d z = 0 := by
    simp only [hd, mul_sub, sum_sub_distrib, ← sum_mul, hq1, one_mul, hm, sub_self]
  have e : ∀ c : Fin n → C, ((∑ i, p (c i)) / n - m) ^ 2 =
      (∑ i, ∑ j, d (c j) * d (c i)) / (n : ℝ) ^ 2 := by
    intro c
    have : (∑ i, p (c i)) / n - m = (∑ i, d (c i)) / n := by
      simp only [hd, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [this, div_pow, sq, sum_mul_sum]
    congr 1
    rw [sum_comm]
  simp_rw [e, mul_div_assoc', ← sum_div, mul_sum]
  rw [sum_comm]
  have hi : ∀ i : Fin n, ∑ c : Fin n → C, ∑ j, (∏ k, q (c k)) * (d (c j) * d (c i)) =
      ∑ z, q z * d z ^ 2 := by
    intro i
    rw [sum_comm, ← add_sum_erase _ _ (mem_univ i)]
    have h1 : ∑ c : Fin n → C, (∏ k, q (c k)) * (d (c i) * d (c i)) = ∑ z, q z * d z ^ 2 := by
      rw [← sum_prod_mul_apply hq1 (fun z => d z ^ 2) i]
      exact sum_congr rfl fun c _ => by ring
    have h2 : ∀ j ∈ univ.erase i, ∑ c : Fin n → C, (∏ k, q (c k)) * (d (c j) * d (c i)) = 0 :=
      fun j hj => by rw [sum_prod_mul_mul_apply hq1 d d (ne_of_mem_erase hj), hd0, zero_mul]
    rw [h1, sum_congr rfl h2, sum_const_zero, add_zero]
  rw [sum_congr rfl fun i _ => hi i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  rfl

-- The average of `n + 1` numbers is the average of the `n + 1` averages that leave one out.
private theorem avg_eq_avg_avg {n : ℕ} (hn : 1 ≤ n) (x : Fin (n + 1) → ℝ) :
    (∑ i, x i) / (n + 1 : ℕ) =
      ∑ j : Fin (n + 1), 1 / ((n : ℝ) + 1) * ((∑ k, x (j.succAbove k)) / n) := by
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h : ∑ j : Fin (n + 1), ∑ k, x (j.succAbove k) = n * ∑ i, x i := by
    have : ∀ j, ∑ k, x (j.succAbove k) = ∑ i, x i - x j := fun j => by
      rw [Fin.sum_univ_succAbove x j]
      ring
    rw [sum_congr rfl fun j _ => this j, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  rw [← mul_sum, ← sum_div, h]
  push_cast
  field_simp

-- Leaving out one of `n + 1` independent draws gives the bound with `n` chains.
private theorem sum_prod_mul_log_succAbove (hq1 : ∑ c, q c = 1) (n : ℕ) (j : Fin (n + 1)) :
    ∑ c : Fin (n + 1) → C, (∏ k, q (c k)) * Real.log ((∑ k, p (c (j.succAbove k))) / n) =
      chainBound q p n := by
  rw [← (Fin.insertNthEquiv (fun _ => C) j).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.insertNthEquiv_apply, Fin.prod_univ_succAbove _ j, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove, mul_assoc, ← mul_sum]
  rw [← sum_mul, hq1, one_mul, chainBound]

-- For `y > 0`, `-log y ≤ 1 - y + (y - 1)² / (2 min 1 y)`.
private theorem neg_log_le {y : ℝ} (hy : 0 < y) :
    -Real.log y ≤ 1 - y + (y - 1) ^ 2 / (2 * min 1 y) := by
  rcases le_total 1 y with h1 | h1
  · rw [min_eq_left h1]
    -- `t ↦ log t - (t - 1) + (t - 1)² / 2` increases on `t > 0`
    set f : ℝ → ℝ := fun t => Real.log t - (t - 1) + (t - 1) ^ 2 / 2 with hf
    have hd : ∀ t, 0 < t → HasDerivAt f (t⁻¹ - 1 + (t - 1)) t := fun t ht => by
      have := ((Real.hasDerivAt_log ht.ne').sub ((hasDerivAt_id t).sub_const 1)).add
        ((((hasDerivAt_id t).sub_const 1).pow 2).div_const 2)
      convert this using 1
      · funext x
        simp only [hf, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id]
      · simp only [id]
        ring
    have hmono : MonotoneOn f (Set.Ioi 0) := monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (by rwa [interior_Ioi] at ht)).differentiableAt.differentiableWithinAt)
      fun t ht => by
        rw [interior_Ioi] at ht
        rw [(hd t ht).deriv]
        have ht0 : t ≠ 0 := (Set.mem_Ioi.1 ht).ne'
        have : t⁻¹ - 1 + (t - 1) = (t - 1) ^ 2 / t := by
          field_simp
          ring
        rw [this]
        exact div_nonneg (sq_nonneg _) (Set.mem_Ioi.1 ht).le
    have := hmono (Set.mem_Ioi.2 one_pos) (Set.mem_Ioi.2 hy) h1
    simp only [hf, Real.log_one] at this
    linarith
  · rw [min_eq_right h1]
    -- `t ↦ log t - t / 2 + t⁻¹ / 2` decreases on `t > 0`
    set f : ℝ → ℝ := fun t => Real.log t - t / 2 + t⁻¹ / 2 with hf
    have hd : ∀ t, 0 < t → HasDerivAt f (t⁻¹ - 1 / 2 + -(t ^ 2)⁻¹ / 2) t := fun t ht => by
      have := ((Real.hasDerivAt_log ht.ne').sub ((hasDerivAt_id t).div_const 2)).add
        ((hasDerivAt_inv ht.ne').div_const 2)
      convert this using 1
      funext x
      simp only [hf, Pi.add_apply, Pi.sub_apply, id]
    have hanti : AntitoneOn f (Set.Ioi 0) := antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (by rwa [interior_Ioi] at ht)).differentiableAt.differentiableWithinAt)
      fun t ht => by
        rw [interior_Ioi] at ht
        rw [(hd t ht).deriv]
        have ht0 : t ≠ 0 := (Set.mem_Ioi.1 ht).ne'
        have : t⁻¹ - 1 / 2 + -(t ^ 2)⁻¹ / 2 = -((t - 1) ^ 2 / (2 * t ^ 2)) := by
          field_simp
          ring
        rw [this, neg_nonpos]
        positivity
    have := hanti (Set.mem_Ioi.2 hy) (Set.mem_Ioi.2 one_pos) h1
    simp only [hf, Real.log_one, inv_one] at this
    have e : 1 - y + (y - 1) ^ 2 / (2 * y) = y⁻¹ / 2 - y / 2 := by
      field_simp
      ring
    rw [e]
    linarith

omit [Fintype C] in
-- The average of `n ≥ 1` positive numbers is positive.
private theorem avg_pos (hp : ∀ c, 0 < p c) {n : ℕ} (hn : 1 ≤ n) (c : Fin n → C) :
    0 < (∑ i, p (c i)) / n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact div_pos (sum_pos (fun i _ => hp _) univ_nonempty) (by exact_mod_cast hn)

/-- **The bound of a log-likelihood with $n$ chains of thought increases with $n$, and its gap
decreases at the rate $1/n$.** Let $C$ be a finite set, $q$ a probability vector on $C$, that is
$q(c) \ge 0$ and $\sum_c q(c) = 1$, and $p : C \to \mathbb{R}$ a positive function, with
$\bar p = \sum_c q(c)\, p(c)$. For $n \ge 1$ let
$$L_n = \sum_{c_1, \dots, c_n \in C} q(c_1) \cdots q(c_n)
  \log \frac{p(c_1) + \dots + p(c_n)}{n},$$
the mean of the logarithm of the average of $p$ over $n$ independent draws with law $q$. Then:

1. $L_n \le L_{n+1}$ and $L_n \le \log \bar p$ for every $n \ge 1$;
2. $\log \bar p - L_1 = \sum_c q(c) \log \frac{q(c)}{q(c)\, p(c) / \bar p}$, the relative
   entropy from $q$ to the law $c \mapsto q(c)\, p(c) / \bar p$, the terms with $q(c) = 0$
   being $0$;
3. if $m > 0$ and $m \le p(c)$ whenever $q(c) > 0$, then for every $n \ge 1$
   $$0 \le \log \bar p - L_n \le \frac{\sum_c q(c)\, (p(c) - \bar p)^2}{2 n\, m\, \bar p};$$
4. $L_n \to \log \bar p$ as $n \to \infty$.

For a model that writes a chain of thought $c$ with law $q$ and then an answer, with $p(c)$ the
probability of a given answer after the chain $c$, the number $\bar p$ is the probability of that
answer and $L_n$ is the lower bound of its logarithm computed from $n$ sampled chains: the bound
improves with every chain added, its gap with one chain is the relative entropy from the law of
the chains to their law given the answer, and the gap decreases at the rate $1/n$.

Source: [Y. Tang, S. Wang, L. Madaan and R. Munos, *Beyond Verifiable Rewards: Scaling Reinforcement
Learning for Language Models to Unverifiable Data*, arXiv:2503.19618, 2025][tang2025beyond] (read:
Sections 3, 4 and 5.2 and the appendix on variance reduction), who define the bounds with one and
$n$ chains, give item 2, and recall items 1 and 4 from Y. Burda, R. Grosse and R. Salakhutdinov,
*Importance weighted autoencoders*, ICLR 2016 (not read; unverified). Derived here: the rate in item
3, any positive function $p$, and the proofs. -/
theorem chainBound_bounds (hq0 : ∀ c, 0 ≤ q c) (hq1 : ∑ c, q c = 1) (hp : ∀ c, 0 < p c) :
    (∀ n, 1 ≤ n → chainBound q p n ≤ chainBound q p (n + 1) ∧
      chainBound q p n ≤ Real.log (∑ c, q c * p c)) ∧
    Real.log (∑ c, q c * p c) - chainBound q p 1 =
      ∑ c, q c * Real.log (q c / (q c * p c / ∑ c', q c' * p c')) ∧
    (∀ m, 0 < m → (∀ c, 0 < q c → m ≤ p c) → ∀ n, 1 ≤ n →
      0 ≤ Real.log (∑ c, q c * p c) - chainBound q p n ∧
      Real.log (∑ c, q c * p c) - chainBound q p n ≤
        (∑ c, q c * (p c - ∑ c', q c' * p c') ^ 2) / (2 * n * m * ∑ c, q c * p c)) ∧
    Tendsto (chainBound q p) atTop (𝓝 (Real.log (∑ c, q c * p c))) := by
  set pb := ∑ c, q c * p c with hpb
  have hW0 : ∀ {n} (c : Fin n → C), 0 ≤ ∏ i, q (c i) := fun c => prod_nonneg fun i _ => hq0 _
  have hpb0 : 0 < pb := by
    obtain ⟨c, -, hc⟩ := (sum_pos_iff_of_nonneg fun c _ => hq0 c).1 (by rw [hq1]; exact one_pos)
    exact (mul_pos hc (hp c)).trans_le (single_le_sum (f := fun c => q c * p c)
      (fun c _ => mul_nonneg (hq0 c) (hp c).le) (mem_univ c))
  -- Jensen: the bound is at most `log pb`
  have hle : ∀ n, 1 ≤ n → chainBound q p n ≤ Real.log pb := by
    intro n hn
    have h := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := univ)
      (w := fun c : Fin n → C => ∏ i, q (c i)) (p := fun c => (∑ i, p (c i)) / n)
      (fun c _ => hW0 c) (sum_prod_eq_one hq1 n) fun c _ => avg_pos hp hn c
    simp only [smul_eq_mul] at h
    rwa [sum_prod_mul_avg hq1 hn] at h
  -- the bound increases with the number of chains
  have hmono : ∀ n, 1 ≤ n → chainBound q p n ≤ chainBound q p (n + 1) := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hterm : ∀ c : Fin (n + 1) → C, ∑ j : Fin (n + 1), 1 / ((n : ℝ) + 1) *
        Real.log ((∑ k, p (c (j.succAbove k))) / n) ≤ Real.log ((∑ i, p (c i)) / (n + 1 : ℕ)) := by
      intro c
      have h := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := univ)
        (w := fun _ : Fin (n + 1) => 1 / ((n : ℝ) + 1))
        (p := fun j => (∑ k, p (c (j.succAbove k))) / n) (fun j _ => by positivity)
        (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; field_simp)
        fun j _ => avg_pos hp hn _
      simp only [smul_eq_mul] at h
      have e := avg_eq_avg_avg hn fun i => p (c i)
      rw [e]
      exact h
    calc chainBound q p n = ∑ j : Fin (n + 1), 1 / ((n : ℝ) + 1) * chainBound q p n := by
          rw [← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          field_simp
      _ = ∑ c : Fin (n + 1) → C, (∏ k, q (c k)) * ∑ j : Fin (n + 1), 1 / ((n : ℝ) + 1) *
            Real.log ((∑ k, p (c (j.succAbove k))) / n) := by
          simp_rw [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun j _ => ?_
          rw [← sum_prod_mul_log_succAbove hq1 n j, mul_sum]
          exact sum_congr rfl fun c _ => by ring
      _ ≤ chainBound q p (n + 1) :=
          sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hterm c) (hW0 c)
  -- one chain: the gap is the relative entropy to the posterior
  have hone : Real.log pb - chainBound q p 1 = ∑ c, q c * Real.log (q c / (q c * p c / pb)) := by
    have h1 : chainBound q p 1 = ∑ c, q c * Real.log (p c) := by
      rw [chainBound, ← (Equiv.funUnique (Fin 1) C).symm.sum_comp]
      simp
    rw [h1]
    have h2 : Real.log pb = ∑ c, q c * Real.log pb := by rw [← sum_mul, hq1, one_mul]
    rw [h2, ← sum_sub_distrib]
    refine sum_congr rfl fun c _ => ?_
    rcases (hq0 c).lt_or_eq with hc | hc
    · rw [div_div_eq_mul_div, mul_div_mul_left _ _ hc.ne', Real.log_div hpb0.ne' (hp c).ne']
      ring
    · rw [← hc]
      simp
  -- the rate
  have hrate : ∀ m, 0 < m → (∀ c, 0 < q c → m ≤ p c) → ∀ n, 1 ≤ n →
      Real.log pb - chainBound q p n ≤
        (∑ c, q c * (p c - pb) ^ 2) / (2 * n * m * pb) := by
    intro m hm hmp n hn
    -- `m ≤ pb`, as `m` bounds `p` below on the support of `q`
    have hmpb : m ≤ pb := by
      calc m = ∑ c, q c * m := by rw [← sum_mul, hq1, one_mul]
        _ ≤ pb := sum_le_sum fun c _ => by
          rcases (hq0 c).lt_or_eq with hc | hc
          · exact mul_le_mul_of_nonneg_left (hmp c hc) hc.le
          · rw [← hc, zero_mul, zero_mul]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hsum1 := sum_prod_eq_one hq1 n
    have hterm : ∀ c : Fin n → C, (∏ i, q (c i)) * (Real.log pb - Real.log ((∑ i, p (c i)) / n)) ≤
        (∏ i, q (c i)) * ((pb - (∑ i, p (c i)) / n) / pb +
          ((∑ i, p (c i)) / n - pb) ^ 2 / (2 * m * pb)) := by
      intro c
      set X := (∑ i, p (c i)) / n
      have hX := avg_pos hp hn c
      rcases (hW0 c).lt_or_eq with hW | hW
      · refine mul_le_mul_of_nonneg_left ?_ hW.le
        -- every draw is in the support of `q`, so the average is at least `m`
        have hXm : m ≤ X := by
          have hc : ∀ i, 0 < q (c i) := fun i => by
            by_contra h
            have h0 : q (c i) = 0 := le_antisymm (not_lt.1 h) (hq0 _)
            exact hW.ne' (prod_eq_zero (mem_univ i) h0)
          rw [le_div_iff₀ hn0]
          calc m * n = ∑ _i : Fin n, m := by
                rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
            _ ≤ ∑ i, p (c i) := sum_le_sum fun i _ => hmp _ (hc i)
        -- `log (pb / X) = -log (X / pb)` and `min 1 (X / pb) ≥ m / pb`
        have hy : 0 < X / pb := div_pos hX hpb0
        have hl : Real.log pb - Real.log X = -Real.log (X / pb) := by
          rw [Real.log_div hX.ne' hpb0.ne']
          ring
        rw [hl]
        refine (neg_log_le hy).trans ?_
        have hmin : m / pb ≤ min 1 (X / pb) :=
          le_min ((div_le_one hpb0).2 hmpb) (div_le_div_of_nonneg_right hXm hpb0.le)
        have h1 : 1 - X / pb = (pb - X) / pb := by
          field_simp
        have h2 : (X / pb - 1) ^ 2 / (2 * min 1 (X / pb)) ≤ (X - pb) ^ 2 / (2 * m * pb) := by
          have e : (X / pb - 1) ^ 2 = (X - pb) ^ 2 / pb ^ 2 := by
            field_simp
          rw [e, div_div]
          refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
          calc 2 * m * pb = pb ^ 2 * (2 * (m / pb)) := by
                field_simp
            _ ≤ pb ^ 2 * (2 * min 1 (X / pb)) := by gcongr
        linarith
      · rw [← hW]
        simp
    have h1 := sum_le_sum fun c (_ : c ∈ univ) => hterm c
    have e1 : ∑ c : Fin n → C, (∏ i, q (c i)) * (Real.log pb - Real.log ((∑ i, p (c i)) / n)) =
        Real.log pb - chainBound q p n := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hsum1, one_mul, chainBound]
    have e2 : ∑ c : Fin n → C, (∏ i, q (c i)) * ((pb - (∑ i, p (c i)) / n) / pb +
        ((∑ i, p (c i)) / n - pb) ^ 2 / (2 * m * pb)) =
        (∑ c, q c * (p c - pb) ^ 2) / (2 * n * m * pb) := by
      have s1 : ∑ c : Fin n → C, (∏ i, q (c i)) * (pb - (∑ i, p (c i)) / n) = 0 := by
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, hsum1, one_mul]
        rw [sum_prod_mul_avg hq1 hn, sub_self]
      calc ∑ c : Fin n → C, (∏ i, q (c i)) * ((pb - (∑ i, p (c i)) / n) / pb +
            ((∑ i, p (c i)) / n - pb) ^ 2 / (2 * m * pb))
          = (∑ c : Fin n → C, (∏ i, q (c i)) * (pb - (∑ i, p (c i)) / n)) / pb +
            (∑ c : Fin n → C, (∏ i, q (c i)) * ((∑ i, p (c i)) / n - pb) ^ 2) / (2 * m * pb) := by
            rw [sum_div, sum_div, ← sum_add_distrib]
            exact sum_congr rfl fun c _ => by ring
        _ = (∑ c, q c * (p c - pb) ^ 2) / (2 * n * m * pb) := by
            rw [s1, sum_prod_mul_avg_sub_sq hq1 hn]
            field_simp
            simp only [zero_mul, zero_add]
            rfl
    rw [e1, e2] at h1
    exact h1
  refine ⟨fun n hn => ⟨hmono n hn, hle n hn⟩, hone, fun m hm hmp n hn =>
    ⟨sub_nonneg.2 (hle n hn), hrate m hm hmp n hn⟩, ?_⟩
  -- the limit, with `m` the least value of `p`
  have hne : (univ : Finset C).Nonempty := by
    obtain ⟨c, -, -⟩ := (sum_pos_iff_of_nonneg fun c _ => hq0 c).1 (by rw [hq1]; exact one_pos)
    exact ⟨c, mem_univ c⟩
  obtain ⟨c₀, -, hc₀⟩ := exists_min_image univ p hne
  set V := ∑ c, q c * (p c - pb) ^ 2
  have hlow : Tendsto (fun n : ℕ => Real.log pb - V / (2 * p c₀ * pb) * (1 / (n : ℝ))) atTop
      (𝓝 (Real.log pb)) := by
    have := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (V / (2 * p c₀ * pb))
    rw [mul_zero] at this
    simpa using tendsto_const_nhds.sub this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (eventually_atTop.2 ⟨1, fun n hn => hle n hn⟩)
  refine eventually_atTop.2 ⟨1, fun n hn => ?_⟩
  have h := hrate (p c₀) (hp c₀) (fun c _ => hc₀ c (mem_univ c)) n hn
  have e : V / (2 * p c₀ * pb) * (1 / (n : ℝ)) = V / (2 * n * p c₀ * pb) := by
    field_simp
  rw [e]
  linarith

end Bound

/-! ### Averaging the policy gradient estimate over the answers -/

section Gradients

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

-- The gradient of a function with a derivative.
private theorem gradient_of_hasFDerivAt {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E}
    (h : HasFDerivAt f f' x) : ∇ f x = (toDual ℝ E).symm f' := by
  rw [gradient, h.fderiv]

-- The gradient of a product.
private theorem gradient_mul {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    ∇ (fun y => f y * g y) x = f x • ∇ g x + g x • ∇ f x := by
  rw [gradient_of_hasFDerivAt (hf.hasFDerivAt.fun_mul hg.hasFDerivAt), gradient, gradient, map_add,
    map_smul, map_smul]

-- The gradient of a finite sum.
private theorem gradient_sum {ι : Type*} [Fintype ι] {f : ι → E → ℝ} {x : E}
    (hf : ∀ i, DifferentiableAt ℝ (f i) x) :
    ∇ (fun y => ∑ i, f i y) x = ∑ i, ∇ (f i) x := by
  rw [gradient_of_hasFDerivAt (HasFDerivAt.fun_sum fun i _ => (hf i).hasFDerivAt), map_sum]
  rfl

-- A positive differentiable function times the gradient of its logarithm is its gradient.
private theorem smul_gradient_log {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hpos : 0 < f x) : f x • ∇ (fun y => Real.log (f y)) x = ∇ f x := by
  rw [gradient_of_hasFDerivAt (hf.hasFDerivAt.log hpos.ne'), map_smul, smul_smul,
    mul_inv_cancel₀ hpos.ne', one_smul]
  rfl

-- The gradient of the logarithm of a product of two positive differentiable functions.
private theorem gradient_log_mul {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (hfx : 0 < f x) (hgx : 0 < g x) :
    ∇ (fun y => Real.log (f y * g y)) x =
      ∇ (fun y => Real.log (f y)) x + ∇ (fun y => Real.log (g y)) x := by
  have hev : (fun y => Real.log (f y * g y)) =ᶠ[𝓝 x]
      fun y => Real.log (f y) + Real.log (g y) := by
    filter_upwards [hf.continuousAt.eventually (lt_mem_nhds hfx),
      hg.continuousAt.eventually (lt_mem_nhds hgx)] with y hy1 hy2
    exact Real.log_mul hy1.ne' hy2.ne'
  rw [hev.gradient_eq, gradient_of_hasFDerivAt ((hf.hasFDerivAt.log hfx.ne').fun_add
    (hg.hasFDerivAt.log hgx.ne')), map_add, gradient_of_hasFDerivAt (hf.hasFDerivAt.log hfx.ne'),
    gradient_of_hasFDerivAt (hg.hasFDerivAt.log hgx.ne')]

end Gradients

section Estimate

variable {E C A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype C] [Fintype A] {n : ℕ}

-- The policy gradient estimate averaged over the answers: for the chains `c i`, the score of the
-- chain times the probability of the answer `ans` minus its mean over the other chains, plus the
-- gradient of the probability of `ans`.
@[nolint docBlame]
noncomputable def averagedDirection (p : E → PMF C) (q : E → C → PMF A) (ans : A)
    (c : Fin n → C) (θₜ : E) : E :=
  (1 / (n : ℝ)) • ∑ i, ((((q θₜ (c i) ans).toReal -
    1 / ((n : ℝ) - 1) * ∑ j ∈ univ.erase i, (q θₜ (c j) ans).toReal) •
      ∇ (fun θ => Real.log (p θ (c i)).toReal) θₜ) + ∇ (fun θ => (q θ (c i) ans).toReal) θₜ)

open MathlibExt.Probability.FiniteProbability (sum_toReal_eq_one)

-- The weights of `n` independent draws, the draw `k` with law `π k`, add up to `1`.
private theorem sum_prod_laws_eq_one {Y : Type*} [Fintype Y] (π : Fin n → Y → ℝ)
    (hπ : ∀ k, ∑ z, π k z = 1) : ∑ y : Fin n → Y, ∏ k, π k (y k) = 1 := by
  rw [← Fintype.prod_sum π]
  simp [hπ]

variable [DecidableEq A]

omit [Fintype C] in
-- Given the chains, the estimate averaged over the answers is the conditional mean of the
-- leave-one-out estimate.
private theorem sum_answers (p : E → PMF C) (q : E → C → PMF A) (ans : A) (θₜ : E)
    (hp : ∀ c, 0 < p θₜ c) (hq : ∀ c a, 0 < q θₜ c a)
    (hdp : ∀ c, DifferentiableAt ℝ (fun θ => (p θ c).toReal) θₜ)
    (hdq : ∀ c a, DifferentiableAt ℝ (fun θ => (q θ c a).toReal) θₜ) (c : Fin n → C) :
    ∑ a : Fin n → A, (∏ i, (q θₜ (c i) (a i)).toReal) •
      leaveOneOutDirection (fun θ (_ : Unit) (y : C × A) => (p θ y.1).toReal * (q θ y.1 y.2).toReal)
        (fun _ y => if y.2 = ans then 1 else 0) () (fun i => (c i, a i)) θₜ =
      averagedDirection p q ans c θₜ := by
  set π : Fin n → A → ℝ := fun k b => (q θₜ (c k) b).toReal with hπdef
  have hπ : ∀ k, ∑ z, π k z = 1 := fun k => sum_toReal_eq_one _
  set L : Fin n → E := fun i => ∇ (fun θ => Real.log (p θ (c i)).toReal) θₜ with hL
  set M : C → A → E := fun z b => ∇ (fun θ => Real.log (q θ z b).toReal) θₜ with hM
  have hpos : ∀ z, 0 < (p θₜ z).toReal := fun z =>
    ENNReal.toReal_pos (hp z).ne' ((p θₜ).apply_ne_top z)
  have hqpos : ∀ z b, 0 < (q θₜ z b).toReal := fun z b =>
    ENNReal.toReal_pos (hq z b).ne' ((q θₜ z).apply_ne_top b)
  have hsplit : ∀ i (a : Fin n → A), ∇ (fun θ => Real.log ((p θ (c i)).toReal *
      (q θ (c i) (a i)).toReal)) θₜ = L i + M (c i) (a i) := fun i a =>
    gradient_log_mul (hdp _) (hdq _ _) (hpos _) (hqpos _ _)
  -- the conditional means of the four kinds of terms
  have e1 : ∀ j (V : E), ∑ a : Fin n → A, (∏ k, π k (a k)) •
      ((if a j = ans then (1 : ℝ) else 0) • V) = (q θₜ (c j) ans).toReal • V := fun j V => by
    have h := sum_prod_smul_apply_of_laws π hπ (fun b => (if b = ans then (1 : ℝ) else 0) • V) j
    rw [h, sum_eq_single ans (fun b _ hb => by simp [hb]) (by simp)]
    simp [hπdef]
  have e2 : ∀ i, ∑ a : Fin n → A, (∏ k, π k (a k)) •
      ((if a i = ans then (1 : ℝ) else 0) • M (c i) (a i)) =
      ∇ (fun θ => (q θ (c i) ans).toReal) θₜ := fun i => by
    have h := sum_prod_smul_apply_of_laws π hπ
      (fun b => (if b = ans then (1 : ℝ) else 0) • M (c i) b) i
    rw [h, sum_eq_single ans (fun b _ hb => by simp [hb]) (by simp)]
    simp only [↓reduceIte, one_smul, hπdef, hM]
    exact smul_gradient_log (hdq _ _) (hqpos _ _)
  have e3 : ∀ i j, j ≠ i → ∑ a : Fin n → A, (∏ k, π k (a k)) •
      ((if a j = ans then (1 : ℝ) else 0) • M (c i) (a i)) = 0 := fun i j hij => by
    have h := sum_prod_smul_smul_apply_of_laws π hπ (fun b => if b = ans then (1 : ℝ) else 0)
      (fun b => M (c i) b) hij
    have h0 := PMF.sum_toReal_smul_gradient_log_eq_zero (fun θ => q θ (c i)) (hq (c i))
      (hdq (c i))
    rw [h]
    simp only [hπdef, hM]
    rw [h0, smul_zero]
  -- the conditional mean of the term of the chain `i`
  have hi : ∀ i, ∑ a : Fin n → A, (∏ k, π k (a k)) •
      (((if a i = ans then (1 : ℝ) else 0) -
        1 / ((n : ℝ) - 1) * ∑ j ∈ univ.erase i, (if a j = ans then (1 : ℝ) else 0)) •
          (L i + M (c i) (a i))) =
      ((q θₜ (c i) ans).toReal - 1 / ((n : ℝ) - 1) * ∑ j ∈ univ.erase i, (q θₜ (c j) ans).toReal) •
        L i + ∇ (fun θ => (q θ (c i) ans).toReal) θₜ := by
    intro i
    set ρ : (Fin n → A) → Fin n → ℝ := fun a j => if a j = ans then (1 : ℝ) else 0 with hρ
    have hT : ∀ a : Fin n → A, (ρ a i - 1 / ((n : ℝ) - 1) * ∑ j ∈ univ.erase i, ρ a j) •
        (L i + M (c i) (a i)) = ρ a i • L i + ρ a i • M (c i) (a i) -
          (1 / ((n : ℝ) - 1)) • ∑ j ∈ univ.erase i, (ρ a j • L i + ρ a j • M (c i) (a i)) := by
      intro a
      rw [sum_add_distrib, ← sum_smul, ← sum_smul]
      module
    have hswap : ∑ a : Fin n → A, (∏ k, π k (a k)) • ((1 / ((n : ℝ) - 1)) •
        ∑ j ∈ univ.erase i, (ρ a j • L i + ρ a j • M (c i) (a i))) =
        (1 / ((n : ℝ) - 1)) • ∑ j ∈ univ.erase i, ((q θₜ (c j) ans).toReal • L i) := by
      calc _ = (1 / ((n : ℝ) - 1)) • ∑ a : Fin n → A, (∏ k, π k (a k)) •
            ∑ j ∈ univ.erase i, (ρ a j • L i + ρ a j • M (c i) (a i)) := by
            rw [smul_sum]
            exact sum_congr rfl fun a _ => smul_comm _ _ _
        _ = _ := by
            congr 1
            simp_rw [smul_sum, smul_add]
            rw [sum_comm]
            refine sum_congr rfl fun j hj => ?_
            rw [sum_add_distrib, e1, e3 i j (ne_of_mem_erase hj), add_zero]
    have hT' : ∀ a : Fin n → A, (∏ k, π k (a k)) •
        ((ρ a i - 1 / ((n : ℝ) - 1) * ∑ j ∈ univ.erase i, ρ a j) • (L i + M (c i) (a i))) =
        (∏ k, π k (a k)) • (ρ a i • L i) + (∏ k, π k (a k)) • (ρ a i • M (c i) (a i)) -
          (∏ k, π k (a k)) • ((1 / ((n : ℝ) - 1)) •
            ∑ j ∈ univ.erase i, (ρ a j • L i + ρ a j • M (c i) (a i))) := fun a => by
      rw [hT a]
      module
    rw [sum_congr rfl fun a _ => hT' a, sum_sub_distrib, sum_add_distrib, hswap, e1, e2,
      sub_smul, mul_smul, sum_smul]
    abel
  unfold leaveOneOutDirection averagedDirection
  simp only [hsplit]
  have h1 : ∀ a : Fin n → A, (∏ k, π k (a k)) • ((1 / (n : ℝ)) • ∑ i,
      (((if a i = ans then (1 : ℝ) else 0) -
        1 / ((n : ℝ) - 1) * ∑ j ∈ univ.erase i, (if a j = ans then (1 : ℝ) else 0)) •
          (L i + M (c i) (a i)))) =
      (1 / (n : ℝ)) • ∑ i, (∏ k, π k (a k)) •
        (((if a i = ans then (1 : ℝ) else 0) -
          1 / ((n : ℝ) - 1) * ∑ j ∈ univ.erase i, (if a j = ans then (1 : ℝ) else 0)) •
            (L i + M (c i) (a i))) := fun a => by
    rw [smul_comm, smul_sum]
  rw [sum_congr rfl fun a _ => h1 a, ← smul_sum, sum_comm]
  congr 1
  exact sum_congr rfl fun i _ => hi i

omit [Fintype A] [DecidableEq A] in
-- The estimate averaged over the answers has mean the gradient of the probability of `ans`.
private theorem sum_chains (p : E → PMF C) (q : E → C → PMF A) (ans : A) (θₜ : E)
    (hn : 2 ≤ n) (hp : ∀ c, 0 < p θₜ c)
    (hdp : ∀ c, DifferentiableAt ℝ (fun θ => (p θ c).toReal) θₜ)
    (hdq : ∀ c a, DifferentiableAt ℝ (fun θ => (q θ c a).toReal) θₜ) :
    ∑ c : Fin n → C, (∏ i, (p θₜ (c i)).toReal) • averagedDirection p q ans c θₜ =
      ∇ (fun θ => ∑ c, (p θ c).toReal * (q θ c ans).toReal) θₜ := by
  set P : C → ℝ := fun z => (p θₜ z).toReal with hPdef
  have hP : ∑ z, P z = 1 := sum_toReal_eq_one _
  set qs : C → ℝ := fun z => (q θₜ z ans).toReal with hqs
  set Lz : C → E := fun z => ∇ (fun θ => Real.log (p θ z).toReal) θₜ with hLz
  set Gz : C → E := fun z => ∇ (fun θ => (q θ z ans).toReal) θₜ with hGz
  have hpos : ∀ z, 0 < P z := fun z => ENNReal.toReal_pos (hp z).ne' ((p θₜ).apply_ne_top z)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  -- the gradient of the probability of `ans`
  set Gsum : E := ∑ z, (P z • (qs z • Lz z) + P z • Gz z) with hGsum
  have hJ : ∇ (fun θ => ∑ c, (p θ c).toReal * (q θ c ans).toReal) θₜ = Gsum := by
    rw [gradient_sum (f := fun c θ => (p θ c).toReal * (q θ c ans).toReal)
      fun c => (hdp c).mul (hdq c ans)]
    refine sum_congr rfl fun z _ => ?_
    rw [gradient_mul (hdp z) (hdq z ans), ← smul_gradient_log (hdp z) (hpos z)]
    simp only [hPdef, hqs, hLz, hGz]
    rw [smul_comm (q θₜ z ans).toReal, add_comm]
  have hscore : ∑ z, P z • Lz z = 0 := PMF.sum_toReal_smul_gradient_log_eq_zero p hp hdp
  -- the mean of the term of the chain `i`
  have hi : ∀ i : Fin n, ∑ c : Fin n → C, (∏ k, P (c k)) •
      ((qs (c i) - 1 / ((n : ℝ) - 1) * ∑ j ∈ univ.erase i, qs (c j)) • Lz (c i) + Gz (c i)) =
      Gsum := by
    intro i
    have hT : ∀ c : Fin n → C, (∏ k, P (c k)) •
        ((qs (c i) - 1 / ((n : ℝ) - 1) * ∑ j ∈ univ.erase i, qs (c j)) • Lz (c i) + Gz (c i)) =
        (∏ k, P (c k)) • (qs (c i) • Lz (c i)) + (∏ k, P (c k)) • Gz (c i) -
          (1 / ((n : ℝ) - 1)) • ∑ j ∈ univ.erase i, (∏ k, P (c k)) • (qs (c j) • Lz (c i)) :=
      fun c => by
        rw [← smul_sum, ← sum_smul]
        module
    rw [sum_congr rfl fun c _ => hT c, sum_sub_distrib, sum_add_distrib,
      sum_prod_smul_apply P hP (fun z => qs z • Lz z) i, sum_prod_smul_apply P hP Gz i,
      ← smul_sum, sum_comm, sum_congr rfl fun j hj => sum_prod_smul_smul_apply P hP qs Lz
        (ne_of_mem_erase hj)]
    simp only [hscore, smul_zero, sum_const_zero, sub_zero, hGsum, sum_add_distrib]
  unfold averagedDirection
  rw [hJ]
  have h1 : ∀ c : Fin n → C, (∏ k, P (c k)) • ((1 / (n : ℝ)) • ∑ i,
      ((qs (c i) - 1 / ((n : ℝ) - 1) * ∑ j ∈ univ.erase i, qs (c j)) • Lz (c i) + Gz (c i))) =
      (1 / (n : ℝ)) • ∑ i, (∏ k, P (c k)) •
        ((qs (c i) - 1 / ((n : ℝ) - 1) * ∑ j ∈ univ.erase i, qs (c j)) • Lz (c i) + Gz (c i)) :=
    fun c => by rw [smul_comm, smul_sum]
  rw [sum_congr rfl fun c _ => h1 c, ← smul_sum, sum_comm, sum_congr rfl fun i _ => hi i,
    sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div,
    inv_mul_cancel₀ (by linarith : (n : ℝ) ≠ 0), one_smul]

/-- **Averaging the leave-one-out policy gradient estimate over the answers keeps its mean and
lowers its variance by exactly the mean square of the difference.** Let $E$ be a real Hilbert
space of parameters, $C$ and $A$ finite sets of chains and answers, $\theta \mapsto p_\theta$ a
family of probability laws on $C$ and, for each $c \in C$, $\theta \mapsto q_\theta(\cdot \mid c)$
a family of probability laws on $A$, indexed by $E$. Let $a^* \in A$, $n \ge 2$ and
$\theta_t \in E$ with $p_{\theta_t}(c) > 0$ and $q_{\theta_t}(a \mid c) > 0$, and
$\theta \mapsto p_\theta(c)$ and $\theta \mapsto q_\theta(a \mid c)$ differentiable at
$\theta_t$, for all $c$ and $a$. For chains $c_1, \dots, c_n$ and answers $a_1, \dots, a_n$ let
$$g = \frac1n \sum_{i=1}^{n} \Bigl(1\{a_i = a^*\} - \frac{1}{n-1} \sum_{j \ne i}
  1\{a_j = a^*\}\Bigr) \nabla \log \bigl(p_\theta(c_i)\, q_\theta(a_i \mid c_i)\bigr)$$
be the leave-one-out REINFORCE estimate with reward $1\{a = a^*\}$, and
$$\hat g = \frac1n \sum_{i=1}^{n} \Bigl[\Bigl(q_\theta(a^* \mid c_i) - \frac{1}{n-1}
  \sum_{j \ne i} q_\theta(a^* \mid c_j)\Bigr) \nabla \log p_\theta(c_i) +
  \nabla q_\theta(a^* \mid c_i)\Bigr],$$
the probabilities and gradients being taken at $\theta_t$ and $\log$ being the natural
logarithm. Let $J(\theta) = \sum_c p_\theta(c)\, q_\theta(a^* \mid c)$, the probability of the
answer $a^*$. When the pairs $(c_i, a_i)$ are independent with law
$p_{\theta_t}(c)\, q_{\theta_t}(a \mid c)$:

1. the conditional mean of $g$ given the chains is $\hat g$;
2. $\hat g$ has mean $\nabla J(\theta_t)$;
3. $g$ has mean $\nabla J(\theta_t)$;
4. $\mathbb{E} \|g - \nabla J(\theta_t)\|^2 = \mathbb{E} \|\hat g - \nabla J(\theta_t)\|^2 +
   \mathbb{E} \|g - \hat g\|^2$, so $\hat g$ has at most the variance of $g$.

The expectations are the sums over all chains and answers weighted by the products of the laws at
$\theta_t$. For a model that writes a chain of thought and then an answer, $\hat g$ replaces the
sampled answers by the probabilities of the reference answer after the sampled chains: it
estimates the same gradient of the probability of that answer, and its variance is smaller by
the mean square difference of the two estimates.

Source: [Y. Tang, S. Wang, L. Madaan and R. Munos, *Beyond Verifiable Rewards: Scaling Reinforcement
Learning for Language Models to Unverifiable Data*, arXiv:2503.19618, 2025][tang2025beyond] (read:
Sections 3, 4 and 5.2 and the appendix on variance reduction), who prove item 1 and the identity of
item 4, in the proof that $\hat g$ has at most the variance of $g$. The estimate $g$ is the
leave-one-out estimate, whose mean is known to be the gradient: [W. Kool, H. van Hoof and M.
Welling, *Buy 4 REINFORCE Samples, Get a Baseline for Free!*][kool2019buy] (not read; unverified);
[A. Ahmadian, C. Cremer, M. Gallé, M. Fadaee, J. Kreutzer, O. Pietquin, A. Üstün and S. Hooker,
*Back to Basics: Revisiting REINFORCE-Style Optimization for Learning from Human Feedback in
LLMs*][ahmadian2024back] (not read; unverified). Derived here: items 2 and 3 in this form,
parameters in any real Hilbert space, and the proofs. -/
theorem averagedDirection_variance (p : E → PMF C) (q : E → C → PMF A) (ans : A) (θₜ : E)
    (hn : 2 ≤ n) (hp : ∀ c, 0 < p θₜ c) (hq : ∀ c a, 0 < q θₜ c a)
    (hdp : ∀ c, DifferentiableAt ℝ (fun θ => (p θ c).toReal) θₜ)
    (hdq : ∀ c a, DifferentiableAt ℝ (fun θ => (q θ c a).toReal) θₜ) :
    let g : (Fin n → C) → (Fin n → A) → E := fun c a =>
      leaveOneOutDirection (fun θ (_ : Unit) (y : C × A) => (p θ y.1).toReal * (q θ y.1 y.2).toReal)
        (fun _ y => if y.2 = ans then 1 else 0) () (fun i => (c i, a i)) θₜ
    let G : E := ∇ (fun θ => ∑ c, (p θ c).toReal * (q θ c ans).toReal) θₜ
    (∀ c, ∑ a : Fin n → A, (∏ i, (q θₜ (c i) (a i)).toReal) • g c a =
      averagedDirection p q ans c θₜ) ∧
    ∑ c : Fin n → C, (∏ i, (p θₜ (c i)).toReal) • averagedDirection p q ans c θₜ = G ∧
    ∑ c : Fin n → C, ∑ a : Fin n → A,
      (∏ i, (p θₜ (c i)).toReal * (q θₜ (c i) (a i)).toReal) • g c a = G ∧
    ∑ c : Fin n → C, ∑ a : Fin n → A,
      (∏ i, (p θₜ (c i)).toReal * (q θₜ (c i) (a i)).toReal) * ‖g c a - G‖ ^ 2 =
      ∑ c : Fin n → C, (∏ i, (p θₜ (c i)).toReal) * ‖averagedDirection p q ans c θₜ - G‖ ^ 2 +
      ∑ c : Fin n → C, ∑ a : Fin n → A, (∏ i, (p θₜ (c i)).toReal * (q θₜ (c i) (a i)).toReal) *
        ‖g c a - averagedDirection p q ans c θₜ‖ ^ 2 := by
  intro g G
  have h1 : ∀ c, ∑ a : Fin n → A, (∏ i, (q θₜ (c i) (a i)).toReal) • g c a =
      averagedDirection p q ans c θₜ := sum_answers p q ans θₜ hp hq hdp hdq
  have h2 := sum_chains p q ans θₜ hn hp hdp hdq
  have hQ1 : ∀ c : Fin n → C, ∑ a : Fin n → A, ∏ i, (q θₜ (c i) (a i)).toReal = 1 := fun c =>
    sum_prod_laws_eq_one (fun k b => (q θₜ (c k) b).toReal) fun k => sum_toReal_eq_one _
  have hW : ∀ (c : Fin n → C) (a : Fin n → A),
      ∏ i, (p θₜ (c i)).toReal * (q θₜ (c i) (a i)).toReal =
        (∏ i, (p θₜ (c i)).toReal) * ∏ i, (q θₜ (c i) (a i)).toReal := fun c a => prod_mul_distrib
  refine ⟨h1, h2, ?_, ?_⟩
  · simp_rw [hW, mul_smul, ← smul_sum, h1]
    exact h2
  · -- Pythagoras for each choice of the chains
    have hc : ∀ c : Fin n → C, ∑ a : Fin n → A, (∏ i, (q θₜ (c i) (a i)).toReal) *
        ‖g c a - G‖ ^ 2 = ‖averagedDirection p q ans c θₜ - G‖ ^ 2 +
        ∑ a : Fin n → A, (∏ i, (q θₜ (c i) (a i)).toReal) *
          ‖g c a - averagedDirection p q ans c θₜ‖ ^ 2 := by
      intro c
      set gh := averagedDirection p q ans c θₜ
      have e : ∀ a, ‖g c a - G‖ ^ 2 = ‖g c a - gh‖ ^ 2 +
          2 * inner ℝ (g c a - gh) (gh - G) + ‖gh - G‖ ^ 2 := fun a => by
        rw [← norm_add_sq_real]
        congr 2
        abel
      have hinner : ∑ a : Fin n → A, (∏ i, (q θₜ (c i) (a i)).toReal) *
          inner ℝ (g c a - gh) (gh - G) = 0 := by
        have h0 : ∑ a : Fin n → A, (∏ i, (q θₜ (c i) (a i)).toReal) • (g c a - gh) = 0 := by
          simp_rw [smul_sub]
          rw [sum_sub_distrib, h1, ← sum_smul, hQ1, one_smul, sub_self]
        calc ∑ a : Fin n → A, (∏ i, (q θₜ (c i) (a i)).toReal) * inner ℝ (g c a - gh) (gh - G)
            = inner ℝ (∑ a : Fin n → A, (∏ i, (q θₜ (c i) (a i)).toReal) • (g c a - gh))
                (gh - G) := by
              rw [sum_inner]
              simp_rw [real_inner_smul_left]
          _ = 0 := by rw [h0, inner_zero_left]
      calc ∑ a : Fin n → A, (∏ i, (q θₜ (c i) (a i)).toReal) * ‖g c a - G‖ ^ 2
          = ∑ a : Fin n → A, (∏ i, (q θₜ (c i) (a i)).toReal) * ‖g c a - gh‖ ^ 2 +
            2 * ∑ a : Fin n → A, (∏ i, (q θₜ (c i) (a i)).toReal) * inner ℝ (g c a - gh) (gh - G) +
            (∑ a : Fin n → A, ∏ i, (q θₜ (c i) (a i)).toReal) * ‖gh - G‖ ^ 2 := by
            rw [mul_sum, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
            exact sum_congr rfl fun a _ => by rw [e a]; ring
        _ = _ := by
            rw [hinner, hQ1]
            ring
    simp_rw [hW, mul_assoc, ← mul_sum, hc, mul_add, sum_add_distrib]

end Estimate

end Cslib.MachineLearning.ChainOfThoughtLikelihood
