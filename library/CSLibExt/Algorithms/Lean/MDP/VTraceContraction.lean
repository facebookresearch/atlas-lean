/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.VTraceOperator

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The V-trace operator is a contraction

V-trace evaluates a target policy $\pi$ from trajectories of a behavior policy $\mu$ with the
weights $\rho_t = \min(\bar\rho, \pi(a_t \mid x_t)/\mu(a_t \mid x_t))$ and
$c_s = \min(\bar c, \pi(a_s \mid x_s)/\mu(a_s \mid x_s))$, $\bar\rho \ge \bar c \ge 0$, through the
operator
$$
\mathcal{R}V(x) = V(x) + \sum_{t \ge 0} \gamma^t\,
  \mathbb{E}_\mu[(c_0 \cdots c_{t-1}) \rho_t (r_t + \gamma V(x_{t+1}) - V(x_t)) \mid x_0 = x].
$$
Is it a contraction, and with which modulus? In a finite Markov decision process with
$0 \le \gamma < 1$, $\mathcal{R}$ moves by at most $\eta(x)$ times the largest difference of two
value functions, at each state $x$; $\eta \le 1 - (1 - \gamma)\beta$ when
$\mathbb{E}_\mu[\rho_0 \mid x_0] \ge \beta$, so $\mathcal{R}$ is a contraction in the sup distance
for $\beta > 0$.

* `rhoMean`, `expectedWeight`, `modulus`: the mean of $\rho_0$, the means of the products of weights
  and the modulus $\eta$.
* `abs_operator_sub_operator_le`: the bound at each state.
* `modulus_mem`, `modulus_eq`: the bounds on $\eta$ and the form of $\eta$ for $\gamma > 0$.
* `dist_operator_le`: the contraction in the sup distance.

The proof writes $\mathcal{R}V_1 - \mathcal{R}V_2$ as a positive linear map of $V_1 - V_2$, using
$c \le \rho$ and $\mathbb{E}_\mu[\rho_0 \mid x_0] \le 1$, and computes it at constants.

## References

* L. Espeholt, H. Soyer, R. Munos, K. Simonyan, V. Mnih, T. Ward, Y. Doron, V. Firoiu, T. Harley, I.
  Dunning, S. Legg and K. Kavukcuoglu, *IMPALA: Scalable Distributed Deep-RL with Importance
  Weighted Actor-Learner Architectures*, ICML 2018, supplementary material, Appendix A.1, Theorem 1.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.VTrace

open Finset Matrix
open Cslib.Algorithms.Lean.MarkovDecision.Simplex (StochasticPolicy)

universe u

variable {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S]

/-- **Mean truncated weight at a state.** For stochastic policies $\pi$ and $\mu$ on finitely many
actions and a level $\bar\rho$, the number
$$
\sum_a \mu(a \mid x) \min\bigl(\bar\rho, \pi(a \mid x)/\mu(a \mid x)\bigr)
  = \mathbb{E}_\mu[\rho_0 \mid x_0 = x],
$$
with the convention $z/0 = 0$.

Source: L. Espeholt et al., *IMPALA*, ICML 2018, supplementary material, Theorem 1, the mean of
$\rho_0$ in its hypothesis, in substance. -/
noncomputable def rhoMean (rhobar : ℝ) (π μ : StochasticPolicy S A) (x : S) : ℝ :=
  ∑ a, μ.prob x a * truncatedRatio rhobar π μ x a

/-- **Expected product of the V-trace weights at time $t$.** For a stochastic finite Markov decision
process, stochastic policies $\pi$, $\mu$ and levels $\bar\rho \ge \bar c \ge 0$, the mean
$\mathbb{E}_\mu[(c_0 \cdots c_{t-1}) \rho_t \mid x_0 = x]$ over the trajectory
$(x_0, a_0, \dots, x_{t+1})$ of $\mu$ from $x$, where
$\rho_t = \min(\bar\rho, \pi(a_t \mid x_t)/\mu(a_t \mid x_t))$,
$c_s = \min(\bar c, \pi(a_s \mid x_s)/\mu(a_s \mid x_s))$, $z/0 = 0$, and the empty product is $1$.

Source: L. Espeholt et al., *IMPALA*, ICML 2018, supplementary material, Theorem 1, the expectations
in the modulus, in substance. -/
noncomputable def expectedWeight (P : Parameters) (M : MDP S A ℝ) (hM : M.Stochastic)
    (π μ : StochasticPolicy S A) (x : S) (t : ℕ) : ℝ :=
  ∑ p : History S A t × (A × S),
    (HistoryPolicy.law M hM (μ.toHistoryPolicy) x (t + 1) p).toReal *
      (traceProduct P.cBar π μ t p.1 * truncatedRatio P.rhoBar π μ (History.last t p.1) p.2.1)

/-- **Contraction modulus of the V-trace operator at a state.** With these weights and a discount
$\gamma$, the number
$$
\eta(x) = 1 - (1 - \gamma) \sum_{t \ge 0} \gamma^t\,
  \mathbb{E}_\mu[(c_0 \cdots c_{t-1}) \rho_t \mid x_0 = x],
$$
the sum of a divergent series being $0$.

Source: L. Espeholt et al., *IMPALA*, ICML 2018, supplementary material, Theorem 1, the modulus
$\eta$, in substance; rearranged here. -/
noncomputable def modulus (P : Parameters) (M : MDP S A ℝ) (hM : M.Stochastic)
    (π μ : StochasticPolicy S A) (x : S) : ℝ :=
  1 - (1 - P.discount) * ∑' t : ℕ, P.discount ^ t * expectedWeight P M hM π μ x t

omit [Fintype S] [DecidableEq S] in
-- the mean truncated weight lies in `[0, 1]`
private theorem rhoMean_mem {rhobar : ℝ} (hρ : 0 ≤ rhobar) (π μ : StochasticPolicy S A) (x : S) :
    0 ≤ rhoMean rhobar π μ x ∧ rhoMean rhobar π μ x ≤ 1 := by
  refine ⟨sum_nonneg fun a _ => mul_nonneg (μ.prob_nonneg x a)
    (le_min hρ (div_nonneg (π.prob_nonneg x a) (μ.prob_nonneg x a))), ?_⟩
  calc rhoMean rhobar π μ x ≤ ∑ a, π.prob x a :=
        sum_le_sum fun a _ => prob_mul_truncatedRatio_le rhobar π μ x a
    _ = 1 := π.sum_prob x

-- the expected weight at time `t` is `(K^t a)(x)`
private theorem expectedWeight_eq_mulVec (P : Parameters) (M : MDP S A ℝ) (hM : M.Stochastic)
    (π μ : StochasticPolicy S A) (x : S) (t : ℕ) :
    expectedWeight P M hM π μ x t =
      (traceKernel P.cBar M π μ ^ t *ᵥ rhoMean P.rhoBar π μ) x := by
  rw [expectedWeight, ← sum_law_traceProduct_mul P.cBar M hM π μ x t]
  rw [HistoryPolicy.sum_law_succ_mul M hM (μ.toHistoryPolicy) x t
    (fun h a _ => traceProduct P.cBar π μ t h * truncatedRatio P.rhoBar π μ (History.last t h) a)]
  refine sum_congr rfl fun h _ => ?_
  congr 1
  simp only [StochasticPolicy.toHistoryPolicy_actionLaw_toReal, rhoMean, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_sum, ← sum_mul, hM.2, one_mul]
  ring

-- the powers of a nonnegative kernel send nonnegative functions to nonnegative functions
private theorem pow_traceKernel_mulVec_nonneg {cbar : ℝ} (hc : 0 ≤ cbar) {M : MDP S A ℝ}
    (hM : M.Stochastic) (π μ : StochasticPolicy S A) {f : S → ℝ} (hf : ∀ y, 0 ≤ f y) (t : ℕ)
    (x : S) : 0 ≤ (traceKernel cbar M π μ ^ t *ᵥ f) x := by
  induction t generalizing x with
  | zero => simpa using hf x
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    exact sum_nonneg fun y _ => mul_nonneg (traceKernel_nonneg hc hM π μ x y) (ih y)

-- the powers of a nonnegative kernel are monotone on functions
private theorem pow_traceKernel_mulVec_le {cbar : ℝ} (hc : 0 ≤ cbar) {M : MDP S A ℝ}
    (hM : M.Stochastic) (π μ : StochasticPolicy S A) {f g : S → ℝ} (hfg : ∀ y, f y ≤ g y)
    (t : ℕ) (x : S) :
    (traceKernel cbar M π μ ^ t *ᵥ f) x ≤ (traceKernel cbar M π μ ^ t *ᵥ g) x := by
  have h := pow_traceKernel_mulVec_nonneg hc hM π μ (f := g - f)
    (fun y => sub_nonneg.2 (hfg y)) t x
  rw [Matrix.mulVec_sub, Pi.sub_apply] at h
  linarith

omit [DecidableEq S] in
-- the difference of the one-step corrections at two value functions
private theorem oneStep_sub (rhobar γ : ℝ) (M : MDP S A ℝ) (π μ : StochasticPolicy S A)
    (V₁ V₂ : S → ℝ) (y : S) :
    oneStep rhobar γ M π μ V₁ y - oneStep rhobar γ M π μ V₂ y =
      γ * (traceKernel rhobar M π μ *ᵥ (V₁ - V₂)) y - rhoMean rhobar π μ y * (V₁ - V₂) y := by
  have hK : (traceKernel rhobar M π μ *ᵥ (V₁ - V₂)) y = ∑ a, μ.prob y a *
      truncatedRatio rhobar π μ y a * ∑ z, M.prob y a z * (V₁ z - V₂ z) := by
    simp only [traceKernel, Matrix.mulVec, dotProduct, Pi.sub_apply, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun z _ => by ring
  rw [hK, oneStep, oneStep, rhoMean, Pi.sub_apply, mul_sum, sum_mul, ← sum_sub_distrib,
    ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  simp only [mul_sub, sum_sub_distrib]
  ring

-- the difference of the operator at two value functions, as a series in their difference
private theorem operator_sub_eq (P : Parameters) {M : MDP S A ℝ} (hM : M.Stochastic)
    (π μ : StochasticPolicy S A) (V₁ V₂ : S → ℝ) (x : S) :
    HasSum (fun t : ℕ => P.discount ^ t * (traceKernel P.cBar M π μ ^ t *ᵥ
      (fun y => P.discount * (traceKernel P.rhoBar M π μ *ᵥ (V₁ - V₂)) y -
        rhoMean P.rhoBar π μ y * (V₁ - V₂) y)) x)
      (operator P M hM π μ V₁ x - operator P M hM π μ V₂ x - (V₁ x - V₂ x)) := by
  have hs : ∀ V : S → ℝ, Summable fun t : ℕ => P.discount ^ t *
      (traceKernel P.cBar M π μ ^ t *ᵥ oneStep P.rhoBar P.discount M π μ V) x := fun V => by
    have h := (summable_abs_discountedTerm P hM π μ V x).of_abs
    simpa only [expectedTerm_eq_mulVec] using h
  have h := (hs V₁).hasSum.sub (hs V₂).hasSum
  rw [operator_eq_tsum_mulVec, operator_eq_tsum_mulVec]
  convert h using 1
  · funext t
    rw [← mul_sub, ← Pi.sub_apply (traceKernel P.cBar M π μ ^ t *ᵥ _), ← Matrix.mulVec_sub]
    congr 3
    funext y
    rw [Pi.sub_apply (oneStep P.rhoBar P.discount M π μ V₁), oneStep_sub]
  · ring

-- the operator is monotone
private theorem operator_mono (P : Parameters) {M : MDP S A ℝ} (hM : M.Stochastic)
    (π μ : StochasticPolicy S A) {V₁ V₂ : S → ℝ} (h : ∀ y, V₂ y ≤ V₁ y) (x : S) :
    operator P M hM π μ V₂ x ≤ operator P M hM π μ V₁ x := by
  set γ := P.discount
  set K := traceKernel P.cBar M π μ
  set W : S → ℝ := V₁ - V₂
  set a := rhoMean P.rhoBar π μ
  set g : S → ℝ := fun y => γ * (traceKernel P.rhoBar M π μ *ᵥ W) y - a y * W y
  have hρ : 0 ≤ P.rhoBar := P.cBar_nonneg.trans P.cBar_le_rhoBar
  have hW : ∀ y, 0 ≤ W y := fun y => sub_nonneg.2 (h y)
  -- the traces with the weight `ρ` dominate those with the weight `c` times the mean of `ρ`
  have hdom : ∀ y, (K *ᵥ fun z => a z * W z) y ≤ (traceKernel P.rhoBar M π μ *ᵥ W) y := by
    intro y
    simp only [Matrix.mulVec, dotProduct]
    refine sum_le_sum fun z _ => ?_
    simp only [K, traceKernel, sum_mul]
    refine sum_le_sum fun b _ => ?_
    have hc0 : 0 ≤ truncatedRatio P.cBar π μ y b :=
      le_min P.cBar_nonneg (div_nonneg (π.prob_nonneg y b) (μ.prob_nonneg y b))
    have hca : truncatedRatio P.cBar π μ y b * a z ≤ truncatedRatio P.rhoBar π μ y b :=
      (mul_le_of_le_one_right hc0 (rhoMean_mem hρ π μ z).2).trans
        (min_le_min_right _ P.cBar_le_rhoBar)
    have := mul_le_mul_of_nonneg_left hca
      (mul_nonneg (mul_nonneg (μ.prob_nonneg y b) (hM.1 y b z)) (hW z))
    linarith
  -- the partial sums stay above `γ^n K^n (a W)`, which is nonnegative
  have hinv : ∀ n : ℕ, ∀ y, γ ^ n * (K ^ n *ᵥ fun z => a z * W z) y ≤
      W y + ∑ t ∈ range n, γ ^ t * (K ^ t *ᵥ g) y := by
    intro n
    induction n with
    | zero =>
      intro y
      simp only [pow_zero, Matrix.one_mulVec, one_mul, range_zero, sum_empty, add_zero]
      exact mul_le_of_le_one_left (hW y) (rhoMean_mem hρ π μ y).2
    | succ n ih =>
      intro y
      rw [sum_range_succ, ← add_assoc]
      have h1 := ih y
      have h2 : γ ^ (n + 1) * (K ^ (n + 1) *ᵥ fun z => a z * W z) y ≤
          γ ^ n * (K ^ n *ᵥ fun z => a z * W z) y + γ ^ n * (K ^ n *ᵥ g) y := by
        rw [← mul_add, ← Pi.add_apply (K ^ n *ᵥ _), ← Matrix.mulVec_add, pow_succ,
          pow_succ, ← Matrix.mulVec_mulVec, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg P.discount_nonneg n)
        have h3 : (fun z => a z * W z) + g = γ • (traceKernel P.rhoBar M π μ *ᵥ W) := by
          funext z
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, g]
          ring
        rw [h3, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (pow_traceKernel_mulVec_le P.cBar_nonneg hM π μ hdom n y)
          P.discount_nonneg
      linarith
  have hsum := (operator_sub_eq P hM π μ V₁ V₂ x).tendsto_sum_nat
  have hlow : -W x ≤ operator P M hM π μ V₁ x - operator P M hM π μ V₂ x - (V₁ x - V₂ x) :=
    ge_of_tendsto' hsum fun n => by
      have h1 := hinv n x
      have h2 : 0 ≤ γ ^ n * (K ^ n *ᵥ fun z => a z * W z) x :=
        mul_nonneg (pow_nonneg P.discount_nonneg n) (pow_traceKernel_mulVec_nonneg P.cBar_nonneg
          hM π μ (fun z => mul_nonneg (rhoMean_mem hρ π μ z).1 (hW z)) n x)
      linarith
  have hWx : W x = V₁ x - V₂ x := rfl
  linarith

-- the expected weights lie in `[0, 1]`
private theorem expectedWeight_mem (P : Parameters) {M : MDP S A ℝ} (hM : M.Stochastic)
    (π μ : StochasticPolicy S A) (x : S) (t : ℕ) :
    0 ≤ expectedWeight P M hM π μ x t ∧ expectedWeight P M hM π μ x t ≤ 1 := by
  have hρ : 0 ≤ P.rhoBar := P.cBar_nonneg.trans P.cBar_le_rhoBar
  rw [expectedWeight_eq_mulVec]
  refine ⟨pow_traceKernel_mulVec_nonneg P.cBar_nonneg hM π μ (fun y => (rhoMean_mem hρ π μ y).1)
    t x, ?_⟩
  have h := abs_pow_traceKernel_mulVec_le P.cBar_nonneg hM π μ (f := rhoMean P.rhoBar π μ)
    (B := 1) (fun y => by
      rw [abs_of_nonneg (rhoMean_mem hρ π μ y).1]; exact (rhoMean_mem hρ π μ y).2) t x
  exact (le_abs_self _).trans h

-- the discounted expected weights are summable
private theorem summable_expectedWeight (P : Parameters) {M : MDP S A ℝ} (hM : M.Stochastic)
    (π μ : StochasticPolicy S A) (x : S) :
    Summable fun t : ℕ => P.discount ^ t * expectedWeight P M hM π μ x t := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one P.discount_nonneg
    P.discount_lt_one) fun t => ?_
  have h := expectedWeight_mem P hM π μ x t
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg P.discount_nonneg t), abs_of_nonneg h.1]
  exact mul_le_of_le_one_right (pow_nonneg P.discount_nonneg t) h.2

-- adding a constant `d` to the value function adds `d η(x)` to the operator
private theorem operator_add_const (P : Parameters) {M : MDP S A ℝ} (hM : M.Stochastic)
    (π μ : StochasticPolicy S A) (V : S → ℝ) (d : ℝ) (x : S) :
    operator P M hM π μ (fun y => V y + d) x =
      operator P M hM π μ V x + d * modulus P M hM π μ x := by
  have hρ : 0 ≤ P.rhoBar := P.cBar_nonneg.trans P.cBar_le_rhoBar
  have h := operator_sub_eq P hM π μ (fun y => V y + d) V x
  -- the series is `-(1 - γ) d` times the series of the mean weights
  have hK1 : ∀ y, (traceKernel P.rhoBar M π μ *ᵥ ((fun y => V y + d) - V)) y =
      d * rhoMean P.rhoBar π μ y := fun y => by
    simp only [traceKernel, rhoMean, Matrix.mulVec, dotProduct, Pi.sub_apply, add_sub_cancel_left,
      sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [← sum_mul, ← mul_sum, hM.2]
    ring
  have hg : (fun y => P.discount * (traceKernel P.rhoBar M π μ *ᵥ ((fun y => V y + d) - V)) y -
      rhoMean P.rhoBar π μ y * ((fun y => V y + d) - V) y) =
      (-(1 - P.discount) * d) • rhoMean P.rhoBar π μ := by
    funext y
    rw [hK1, Pi.sub_apply, add_sub_cancel_left, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [hg, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at h
  have hs := summable_expectedWeight P hM π μ x
  have h2 := hs.hasSum.mul_left (-(1 - P.discount) * d)
  simp only [expectedWeight_eq_mulVec] at h2
  have h3 := h.unique (by convert h2 using 2 with t; ring)
  rw [modulus]
  simp only [add_sub_cancel_left] at h3
  simp only [expectedWeight_eq_mulVec]
  linear_combination h3

/-- **For a stochastic finite Markov decision process, $0 \le \gamma < 1$, stochastic policies $\pi$
(target) and $\mu$ (behavior) and levels $\bar\rho \ge \bar c \ge 0$, the V-trace operator moves by
at most $\eta(x) d$ at $x$ when two value functions differ by at most $d$.** If
$|V_1(y) - V_2(y)| \le d$ at every state $y$, then
$|\mathcal{R}V_1(x) - \mathcal{R}V_2(x)| \le \eta(x)\, d$ at every state $x$.

Source: L. Espeholt et al., *IMPALA*, ICML 2018, supplementary material, Theorem 1, in substance;
derived here. -/
theorem abs_operator_sub_operator_le (P : Parameters) {M : MDP S A ℝ} (hM : M.Stochastic)
    (π μ : StochasticPolicy S A) {V₁ V₂ : S → ℝ} {d : ℝ} (h : ∀ y, |V₁ y - V₂ y| ≤ d) (x : S) :
    |operator P M hM π μ V₁ x - operator P M hM π μ V₂ x| ≤ modulus P M hM π μ x * d := by
  have hlo := operator_mono P hM π μ (V₁ := V₁) (V₂ := fun y => V₂ y + -d)
    (fun y => by linarith [(abs_le.1 (h y)).1]) x
  have hhi := operator_mono P hM π μ (V₁ := fun y => V₂ y + d) (V₂ := V₁)
    (fun y => by linarith [(abs_le.1 (h y)).2]) x
  rw [operator_add_const] at hlo hhi
  rw [abs_le]
  constructor <;> nlinarith

/-- **For a stochastic finite Markov decision process, $0 \le \gamma < 1$, stochastic policies $\pi$
(target) and $\mu$ (behavior) and levels $\bar\rho \ge \bar c \ge 0$, if
$\mathbb{E}_\mu[\rho_0 \mid x_0 = y] \ge \beta$ at every state $y$, then
$0 \le \eta(x) \le 1 - (1 - \gamma)\beta$, and $1 - (1 - \gamma)\beta < 1$ when $\beta > 0$.** Here
$\rho_0 = \min(\bar\rho, \pi(a_0 \mid x_0)/\mu(a_0 \mid x_0))$ with $z/0 = 0$.

Source: L. Espeholt et al., *IMPALA*, ICML 2018, supplementary material, Theorem 1, in substance;
derived here. -/
theorem modulus_mem (P : Parameters) {M : MDP S A ℝ} (hM : M.Stochastic)
    (π μ : StochasticPolicy S A) {β : ℝ} (hβ : ∀ y, β ≤ rhoMean P.rhoBar π μ y) (x : S) :
    0 ≤ modulus P M hM π μ x ∧ modulus P M hM π μ x ≤ 1 - (1 - P.discount) * β ∧
      (0 < β → 1 - (1 - P.discount) * β < 1) := by
  have hs := summable_expectedWeight P hM π μ x
  have h1 : 0 ≤ 1 - P.discount := by linarith [P.discount_lt_one]
  have hne : 1 - P.discount ≠ 0 := by linarith [P.discount_lt_one]
  refine ⟨?_, ?_, fun hβ0 => by nlinarith [P.discount_lt_one]⟩
  · have hle : ∑' t : ℕ, P.discount ^ t * expectedWeight P M hM π μ x t ≤ (1 - P.discount)⁻¹ := by
      rw [← tsum_geometric_of_lt_one P.discount_nonneg P.discount_lt_one]
      exact hs.tsum_le_tsum (fun t => mul_le_of_le_one_right (pow_nonneg P.discount_nonneg t)
        (expectedWeight_mem P hM π μ x t).2)
        (summable_geometric_of_lt_one P.discount_nonneg P.discount_lt_one)
    have := mul_le_mul_of_nonneg_left hle h1
    rw [mul_inv_cancel₀ hne] at this
    rw [modulus]
    linarith
  · have h0 := hs.le_tsum 0 fun t _ =>
      mul_nonneg (pow_nonneg P.discount_nonneg t) (expectedWeight_mem P hM π μ x t).1
    rw [pow_zero, one_mul, expectedWeight_eq_mulVec, pow_zero, Matrix.one_mulVec] at h0
    have := mul_le_mul_of_nonneg_left ((hβ x).trans h0) h1
    rw [modulus]
    linarith

/-- **For a stochastic finite Markov decision process, $0 \le \gamma < 1$, stochastic policies $\pi$
(target) and $\mu$ (behavior) and levels $\bar\rho \ge \bar c \ge 0$ and $\gamma > 0$, the modulus
is $\gamma^{-1}$ minus $(\gamma^{-1} - 1)$ times the expected discounted sum of the products
$(\prod_{i=0}^{t-2} c_i) \rho_{t-1}$, $t \ge 0$.** With $c_{-1} = \rho_{-1} = 1$ and empty products
$1$,
$$
\eta(x) = \gamma^{-1} - (\gamma^{-1} - 1)\Bigl(1 + \sum_{t \ge 0} \gamma^{t+1}\,
  \mathbb{E}_\mu[(c_0 \cdots c_{t-1}) \rho_t \mid x_0 = x]\Bigr).
$$

Source: L. Espeholt et al., *IMPALA*, ICML 2018, supplementary material, Theorem 1, the definition
of $\eta$, in substance; derived here. -/
theorem modulus_eq (P : Parameters) {M : MDP S A ℝ} (hM : M.Stochastic)
    (π μ : StochasticPolicy S A) (hγ : 0 < P.discount) (x : S) :
    modulus P M hM π μ x = P.discount⁻¹ - (P.discount⁻¹ - 1) *
      (1 + ∑' t : ℕ, P.discount ^ (t + 1) * expectedWeight P M hM π μ x t) := by
  have e : ∑' t : ℕ, P.discount ^ (t + 1) * expectedWeight P M hM π μ x t =
      P.discount * ∑' t : ℕ, P.discount ^ t * expectedWeight P M hM π μ x t := by
    rw [← tsum_mul_left]
    exact tsum_congr fun t => by ring
  rw [e, modulus]
  field_simp
  ring

/-- **For a stochastic finite Markov decision process, $0 \le \gamma < 1$, stochastic policies $\pi$
(target) and $\mu$ (behavior) and levels $\bar\rho \ge \bar c \ge 0$, if $\beta \le 1$ and
$\mathbb{E}_\mu[\rho_0 \mid x_0 = y] \ge \beta$ at every state $y$, then the V-trace operator is
Lipschitz with constant $1 - (1 - \gamma)\beta$ in the sup distance:**
$$
\max_x |\mathcal{R}V_1(x) - \mathcal{R}V_2(x)|
  \le (1 - (1 - \gamma)\beta) \max_x |V_1(x) - V_2(x)|.
$$

Source: L. Espeholt et al., *IMPALA*, ICML 2018, supplementary material, Theorem 1, in substance;
derived here. -/
theorem dist_operator_le (P : Parameters) {M : MDP S A ℝ} (hM : M.Stochastic)
    (π μ : StochasticPolicy S A) {β : ℝ} (hβ1 : β ≤ 1) (hβ : ∀ y, β ≤ rhoMean P.rhoBar π μ y)
    (V₁ V₂ : S → ℝ) :
    dist (operator P M hM π μ V₁) (operator P M hM π μ V₂) ≤
      (1 - (1 - P.discount) * β) * dist V₁ V₂ := by
  have hκ : 0 ≤ 1 - (1 - P.discount) * β := by
    nlinarith [P.discount_nonneg, P.discount_lt_one]
  refine dist_pi_le_iff (mul_nonneg hκ dist_nonneg) |>.2 fun x => ?_
  rw [Real.dist_eq]
  have h := abs_operator_sub_operator_le P hM π μ (V₁ := V₁) (V₂ := V₂) (d := dist V₁ V₂)
    (fun y => by rw [← Real.dist_eq]; exact dist_le_pi_dist V₁ V₂ y) x
  exact h.trans (mul_le_mul_of_nonneg_right (modulus_mem P hM π μ hβ x).2.1 dist_nonneg)

end Cslib.Algorithms.Lean.MarkovDecision.VTrace
