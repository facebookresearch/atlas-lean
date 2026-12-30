/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.VerifiableRewards.PassAtK
public import MathlibExt.Probability.ProbabilityMassFunction.ScoreFunction

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The pass@k policy gradient

A policy $\pi_\theta$ on a finite set $Y$ of responses, of which those in $C \subseteq Y$ are
correct, solves the task with probability $p(\theta) = \sum_{y \in C} \pi_\theta(y)$ and solves it
at least once in $k$ independent attempts with probability
$J_k(\theta) = 1 - (1 - p(\theta))^k$. Its gradient is $k (1 - p)^{k-1} \nabla_\theta p$.

From $n \ge k$ independent responses $y_1, \dots, y_n$, of which $c$ are correct, the estimate

$$\sum_{i=1}^{n} w_i \nabla_\theta \log \pi_\theta(y_i)$$

of $\nabla_\theta J_k$ is unbiased when a correct response gets the weight $w_i = k/n$ and an
incorrect one the weight
$w_i = \frac{k}{n} \bigl(1 - \binom{n-c-1}{k-1} / \binom{n-1}{k-1}\bigr)$, which is $k/n$ times the
pass@(k−1) estimate from the other $n - 1$ responses. Subtracting from each weight a baseline
computed from the other responses keeps the estimate unbiased.

## Main definitions and statements

* The success probability of a policy and the gradient of its pass@k.
* The number of correct responses among independent draws has the binomial law, in the form of a
  finite sum; the pass@k estimate is unbiased under independent draws.
* The weights, the gradient estimate, its unbiasedness, and the same with a baseline computed
  from the other responses.

## Conventions

The gradient is Mathlib's, taken in a real Hilbert space of parameters, and the logarithm is the
natural logarithm. The expectation over $n$ independent draws is the sum over all
$(y_1, \dots, y_n) \in Y^n$ weighted by $\prod_i \pi_\theta(y_i)$. Responses are indexed from $0$.

## References

* [Y. Tang, K. Zheng, G. Synnaeve and R. Munos, *Optimizing language models for inference time
  objectives using reinforcement learning*][tang2025optimizing] (not read; unverified)
* [C. Walder and D. Karkhanis, *Pass@K policy optimization: solving harder reinforcement learning
  problems*][walder2025passk] (not read; unverified)
-/

@[expose] public section

open Finset InnerProductSpace MeasureTheory ProbabilityTheory
open scoped Gradient unitInterval

namespace Cslib.MachineLearning.VerifiableRewards

variable {E Y : Type*}

/-! ### Correct responses among independent draws -/

section Count

/-- **Number of correct responses.** For a set $Y$ of responses, a finite subset $C \subseteq Y$ of
correct responses and responses $y_1, \dots, y_N \in Y$, the number of correct responses is the
number of indices $i$ with $y_i \in C$.

Source: introduced here. -/
def successCount [DecidableEq Y] (C : Finset Y) {N : ℕ} (y : Fin N → Y) : ℕ :=
  ∑ i, if y i ∈ C then 1 else 0

-- The binomial weights `C(N, m) q^m (1 - q)^(N - m)` against a function of the count.
private noncomputable def binSum (q : ℝ) (N : ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ m ∈ range (N + 1), (N.choose m : ℝ) * q ^ m * (1 - q) ^ (N - m) * g m

private theorem binSum_succ (q : ℝ) (N : ℕ) (g : ℕ → ℝ) :
    binSum q (N + 1) g = q * binSum q N (fun m => g (m + 1)) + (1 - q) * binSum q N g := by
  unfold binSum
  rw [sum_range_succ', mul_sum, mul_sum]
  have h1 : ∀ m ∈ range (N + 1), ((N + 1).choose (m + 1) : ℝ) * q ^ (m + 1) *
      (1 - q) ^ (N + 1 - (m + 1)) * g (m + 1) =
      q * ((N.choose m : ℝ) * q ^ m * (1 - q) ^ (N - m) * g (m + 1)) +
        (N.choose (m + 1) : ℝ) * q ^ (m + 1) * (1 - q) ^ (N - m) * g (m + 1) := by
    intro m _
    rw [Nat.choose_succ_succ', Nat.cast_add, Nat.add_sub_add_right, pow_succ]
    ring
  rw [sum_congr rfl h1, sum_add_distrib, add_assoc]
  congr 1
  rw [sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_mul, zero_mul, add_zero,
    sum_range_succ' (fun m => (1 - q) * ((N.choose m : ℝ) * q ^ m * (1 - q) ^ (N - m) * g m))]
  congr 1
  · refine sum_congr rfl fun m hm => ?_
    have hm' : m < N := mem_range.mp hm
    rw [show N - m = (N - (m + 1)) + 1 by omega, pow_succ]
    ring
  · simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero, pow_succ]
    ring

-- A sum over `Y^(N + 1)`, split into the first `N` draws and the last one.
private theorem sum_fun_succ [Fintype Y] {M : Type*} [AddCommMonoid M] (N : ℕ)
    (F : (Fin (N + 1) → Y) → M) :
    ∑ y, F y = ∑ h : Fin N → Y, ∑ v, F (Fin.snoc (α := fun _ => Y) h v) := by
  rw [← (Fin.snocEquiv fun _ => Y).sum_comp, Fintype.sum_prod_type_right]
  rfl

private theorem successCount_snoc [DecidableEq Y] (C : Finset Y) {N : ℕ} (h : Fin N → Y) (v : Y) :
    successCount C (Fin.snoc (α := fun _ => Y) h v) =
      successCount C h + if v ∈ C then 1 else 0 := by
  simp only [successCount, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

-- The total weight of the draws is `1`.
theorem sum_prod_eq_one [Fintype Y] (π : Y → ℝ) (hπ : ∑ z, π z = 1) (N : ℕ) :
    ∑ y : Fin N → Y, ∏ i, π (y i) = 1 := by
  rw [← Fintype.prod_sum (fun _ z => π z), hπ, prod_const_one]

/-- **The number of correct responses among independent draws is binomial.** Let $Y$ be a finite
set, $\pi : Y \to \mathbb{R}$ with $\sum_{z \in Y} \pi(z) = 1$, $C \subseteq Y$, and
$q = \sum_{z \in C} \pi(z)$. For an integer $N \ge 0$ and every function
$g : \mathbb{N} \to \mathbb{R}$,

$$\sum_{y \in Y^N} \Bigl(\prod_{i=1}^{N} \pi(y_i)\Bigr) g(c(y))
  = \sum_{m=0}^{N} \binom{N}{m} q^m (1 - q)^{N - m}\, g(m),$$

where $c(y)$ is the number of indices $i$ with $y_i \in C$. When $\pi$ is a probability, this says
that the number of correct responses among $N$ independent draws from $\pi$ has the binomial law
with parameters $N$ and $q$.

Source: derived here. -/
theorem sum_prod_mul_successCount [Fintype Y] [DecidableEq Y] (π : Y → ℝ) (hπ : ∑ z, π z = 1)
    (C : Finset Y) (N : ℕ) (g : ℕ → ℝ) :
    ∑ y : Fin N → Y, (∏ i, π (y i)) * g (successCount C y) =
      ∑ m ∈ range (N + 1), (N.choose m : ℝ) * (∑ z, π z * if z ∈ C then 1 else 0) ^ m *
        (1 - ∑ z, π z * if z ∈ C then 1 else 0) ^ (N - m) * g m := by
  set q := ∑ z, π z * if z ∈ C then 1 else 0 with hq
  change _ = binSum q N g
  induction N generalizing g with
  | zero =>
    simp [binSum, successCount]
  | succ N ih =>
    rw [binSum_succ, ← ih, ← ih, mul_sum, mul_sum, ← sum_add_distrib, sum_fun_succ]
    refine sum_congr rfl fun h _ => ?_
    have hv : ∀ v, (∏ i, π (Fin.snoc (α := fun _ => Y) h v i)) *
        g (successCount C (Fin.snoc (α := fun _ => Y) h v)) =
        (∏ i, π (h i)) * (π v * (if v ∈ C then 1 else 0) * g (successCount C h + 1) +
          (π v - π v * (if v ∈ C then 1 else 0)) * g (successCount C h)) := by
      intro v
      rw [Fin.prod_univ_castSucc, successCount_snoc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      split_ifs <;> simp <;> ring
    rw [sum_congr rfl fun v _ => hv v, ← mul_sum, sum_add_distrib, ← sum_mul, ← sum_mul,
      sum_sub_distrib, hπ, ← hq]
    ring

-- The pass@k estimate is unbiased under independent draws: if `y_1, …, y_N` are drawn
-- independently from the weights `π` and `c` of them are in `C`, the estimate
-- `1 - C(N - c, k) / C(N, k)` has mean `1 - (1 - q)^k` with `q = ∑_{z ∈ C} π z`, for `k ≤ N`.
-- It is the base module's unbiasedness for a binomial count, through `sum_prod_mul_successCount`.
theorem sum_prod_mul_passAtKEstimator [Fintype Y] [DecidableEq Y] (π : Y → ℝ) (hπ0 : ∀ z, 0 ≤ π z)
    (hπ : ∑ z, π z = 1) (C : Finset Y) {N k : ℕ} (hk : k ≤ N) :
    ∑ y : Fin N → Y, (∏ i, π (y i)) * passAtKEstimator N k (successCount C y) =
      passAtK k (∑ z, π z * if z ∈ C then 1 else 0) := by
  set q := ∑ z, π z * if z ∈ C then 1 else 0 with hq
  have hq0 : 0 ≤ q := sum_nonneg fun z _ => mul_nonneg (hπ0 z) (by split_ifs <;> norm_num)
  have hq1 : q ≤ 1 := by
    rw [← hπ]
    exact sum_le_sum fun z _ => by
      split_ifs <;> simp [hπ0 z]
  rw [sum_prod_mul_successCount π hπ C N, ← hq]
  have h := integral_passAtKEstimator hk ⟨q, hq0, hq1⟩
  rw [integral_binomial, ← Nat.range_succ_eq_Iic] at h
  simpa only [smul_eq_mul] using h

end Count

/-! ### The gradient of pass@k -/

section Gradient

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Success probability of a policy.** Let $Y$ be a finite set of responses, $C \subseteq Y$ the
set of correct responses, and $\theta \mapsto \pi_\theta$ a family of probability mass functions
on $Y$. The success probability of $\pi_\theta$ is

$$p(\theta) = \sum_{y \in C} \pi_\theta(y).$$

Source: introduced here. -/
noncomputable def successProb [Fintype Y] [DecidableEq Y] (p : E → PMF Y) (C : Finset Y) (θ : E) :
    ℝ :=
  ∑ y, (p θ y).toReal * if y ∈ C then 1 else 0

-- A real function of a function with a gradient has a gradient.
private theorem hasGradientAt_comp {g : ℝ → ℝ} {d : ℝ} {f : E → ℝ} {f' : E} {θ : E}
    (hg : HasDerivAt g d (f θ)) (hf : HasGradientAt f f' θ) :
    HasGradientAt (fun θ' => g (f θ')) (d • f') θ := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢
  rw [map_smulₛₗ, conj_trivial]
  exact hg.comp_hasFDerivAt θ hf

private theorem hasDerivAt_passAtK (k : ℕ) (x : ℝ) :
    HasDerivAt (passAtK k) (k * (1 - x) ^ (k - 1)) x := by
  have h1 := HasDerivAt.const_sub (1 : ℝ) (hasDerivAt_id x)
  have h2 := HasDerivAt.const_sub (1 : ℝ) (h1.pow k)
  convert h2 using 1
  · funext y
    simp [passAtK]
  · simp

/-- **The gradient of pass@k.** Let $Y$ be a finite set of responses, $C \subseteq Y$ the set of
correct responses, $E$ a real Hilbert space and $\theta \mapsto \pi_\theta$ a family of probability
mass functions on $Y$ indexed by $E$, and let $k \ge 0$ be an integer. At a point $\theta$ where
$\pi_\theta(y) > 0$ and $\theta' \mapsto \pi_{\theta'}(y)$ is differentiable for every $y \in Y$,
the pass@k $J_k(\theta) = 1 - (1 - p(\theta))^k$ of the success probability
$p(\theta) = \sum_{y \in C} \pi_\theta(y)$ has the gradient

$$\nabla_\theta J_k(\theta) = k\, (1 - p(\theta))^{k-1}\, \nabla_\theta p(\theta)
  = k\, (1 - p(\theta))^{k-1} \sum_{y \in C} \pi_\theta(y)\, \nabla_\theta \log \pi_\theta(y),$$

where $\log$ is the natural logarithm and the factor is $0$ for $k = 0$.

Source: derived here. Background for the pass@k policy gradient: [Y. Tang, K. Zheng,
G. Synnaeve and R. Munos, *Optimizing language models for inference time objectives using
reinforcement learning*][tang2025optimizing] (not read; unverified); [C. Walder and D. Karkhanis,
*Pass@K policy optimization: solving harder reinforcement learning problems*][walder2025passk]
(not read; unverified). -/
theorem gradient_passAtK_successProb [Fintype Y] [DecidableEq Y] (p : E → PMF Y) (C : Finset Y)
    (k : ℕ) {θ : E} (hpos : ∀ y, 0 < p θ y)
    (hdiff : ∀ y, DifferentiableAt ℝ (fun θ' => (p θ' y).toReal) θ) :
    ∇ (fun θ' => passAtK k (successProb p C θ')) θ =
        ((k : ℝ) * (1 - successProb p C θ) ^ (k - 1)) • ∇ (successProb p C) θ ∧
      ∇ (successProb p C) θ =
        ∑ y, ((p θ y).toReal * if y ∈ C then 1 else 0) •
          ∇ (fun θ' => Real.log (p θ' y).toReal) θ := by
  have hp : HasGradientAt (successProb p C)
      (∑ y, ((p θ y).toReal * if y ∈ C then 1 else 0) •
        ∇ (fun θ' => Real.log (p θ' y).toReal) θ) θ :=
    PMF.hasGradientAt_sum_toReal_mul p (fun y => if y ∈ C then 1 else 0) hpos hdiff
  refine ⟨?_, hp.gradient⟩
  rw [hp.gradient]
  exact (hasGradientAt_comp (hasDerivAt_passAtK k _) hp).gradient

/-! ### The unbiased gradient estimate -/

/-- **Weights of the pass@k gradient estimate.** Let $n, k, c \ge 0$ be integers, $c$ standing for
the number of correct responses among $n$ responses. The weight of a correct response is $k/n$,
and the weight of an incorrect one is

$$\frac{k}{n} \Bigl(1 - \binom{n-c-1}{k-1} \Big/ \binom{n-1}{k-1}\Bigr),$$

that is, $k/n$ times the pass@(k−1) estimate from the other $n - 1$ responses, $c$ of which are
correct. Here $\binom{m}{j} = 0$ for $j > m$, a natural-number difference below $0$ is $0$, and a
division by $0$ is $0$.

Source: introduced here. Background for the pass@k policy gradient: [Y. Tang, K. Zheng,
G. Synnaeve and R. Munos, *Optimizing language models for inference time objectives using
reinforcement learning*][tang2025optimizing] (not read; unverified); [C. Walder and D. Karkhanis,
*Pass@K policy optimization: solving harder reinforcement learning problems*][walder2025passk]
(not read; unverified). -/
noncomputable def passAtKWeight (n k c : ℕ) (correct : Prop) [Decidable correct] : ℝ :=
  if correct then (k : ℝ) / n else (k : ℝ) / n * passAtKEstimator (n - 1) (k - 1) c

/-- **The pass@k gradient estimate.** Let $Y$ be a finite set of responses, $C \subseteq Y$ the set
of correct responses, $E$ a real Hilbert space, $\theta \mapsto \pi_\theta$ a family of probability
mass functions on $Y$ indexed by $E$, and $k \ge 0$ an integer. For responses
$y_1, \dots, y_n$, $c$ of them correct, the pass@k gradient estimate at $\theta$ is

$$\sum_{i=1}^{n} w_i\, \nabla_\theta \log \pi_\theta(y_i),$$

where $w_i = k/n$ if $y_i$ is correct and
$w_i = \frac{k}{n} \bigl(1 - \binom{n-c-1}{k-1} / \binom{n-1}{k-1}\bigr)$ otherwise, $\log$ is the
natural logarithm, and the gradient is taken to be $0$ at a point where the function is not
differentiable.

Source: introduced here. Background for the pass@k policy gradient: [Y. Tang, K. Zheng,
G. Synnaeve and R. Munos, *Optimizing language models for inference time objectives using
reinforcement learning*][tang2025optimizing] (not read; unverified); [C. Walder and D. Karkhanis,
*Pass@K policy optimization: solving harder reinforcement learning problems*][walder2025passk]
(not read; unverified). -/
noncomputable def passAtKGradientEstimate [DecidableEq Y] (p : E → PMF Y) (C : Finset Y) (k : ℕ)
    {n : ℕ} (y : Fin n → Y) (θ : E) : E :=
  ∑ i, passAtKWeight n k (successCount C y) (y i ∈ C) •
    ∇ (fun θ' => Real.log (p θ' (y i)).toReal) θ

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
-- A sum over `Y^(N + 1)`, split into the draw `i` and the others.
private theorem sum_fun_insertNth [Fintype Y] {M : Type*} [AddCommMonoid M] {N : ℕ}
    (i : Fin (N + 1)) (F : (Fin (N + 1) → Y) → M) :
    ∑ y, F y = ∑ z, ∑ y' : Fin N → Y, F (Fin.insertNth (α := fun _ => Y) i z y') := by
  rw [← (Fin.insertNthEquiv (fun _ => Y) i).sum_comp, Fintype.sum_prod_type]
  rfl

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private theorem prod_insertNth (π : Y → ℝ) {N : ℕ} (i : Fin (N + 1)) (z : Y) (y' : Fin N → Y) :
    ∏ j, π (Fin.insertNth (α := fun _ => Y) i z y' j) = π z * ∏ j, π (y' j) := by
  rw [Fin.prod_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private theorem successCount_insertNth [DecidableEq Y] (C : Finset Y) {N : ℕ} (i : Fin (N + 1))
    (z : Y) (y' : Fin N → Y) :
    successCount C (Fin.insertNth (α := fun _ => Y) i z y') =
      (if z ∈ C then 1 else 0) + successCount C y' := by
  simp only [successCount]
  rw [Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

-- Main's public `FiniteProbability.sum_toReal_eq_one` lives in a much larger module that this
-- file does not otherwise import.
omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private theorem sum_toReal_eq_one [Fintype Y] (q : PMF Y) : ∑ y, (q y).toReal = 1 := by
  have h := q.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum fun y _ => q.apply_ne_top y, h, ENNReal.toReal_one]

-- The expectation of one term of the estimate: `(k / n) (1 - p)^(k - 1) ∇p`.
private theorem sum_prod_smul_weight_smul [Fintype Y] [DecidableEq Y] (p : E → PMF Y) (C : Finset Y)
    {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N + 1) {θ : E} (hpos : ∀ y, 0 < p θ y)
    (hdiff : ∀ y, DifferentiableAt ℝ (fun θ' => (p θ' y).toReal) θ) (i : Fin (N + 1)) :
    ∑ y : Fin (N + 1) → Y, (∏ j, (p θ (y j)).toReal) •
        (passAtKWeight (N + 1) k (successCount C y) (y i ∈ C) •
          ∇ (fun θ' => Real.log (p θ' (y i)).toReal) θ) =
      ((k : ℝ) / (N + 1 : ℕ) * (1 - successProb p C θ) ^ (k - 1)) • ∇ (successProb p C) θ := by
  set π : Y → ℝ := fun z => (p θ z).toReal with hπdef
  set s : Y → E := fun z => ∇ (fun θ' => Real.log (p θ' z).toReal) θ with hs
  have hπ : ∑ z, π z = 1 := sum_toReal_eq_one (p θ)
  have hπ0 : ∀ z, 0 ≤ π z := fun z => ENNReal.toReal_nonneg
  have hscore : ∑ z, π z • s z = 0 := PMF.sum_toReal_smul_gradient_log_eq_zero p hpos hdiff
  have hgrad := (gradient_passAtK_successProb p C k hpos hdiff).2
  set G := ∇ (successProb p C) θ with hG
  -- The inner expectation over the other draws, for a fixed draw `z`.
  have hinner : ∀ z, ∑ y' : Fin N → Y, (∏ j, π (y' j)) *
      passAtKWeight (N + 1) k ((if z ∈ C then 1 else 0) + successCount C y') (z ∈ C) =
      (k : ℝ) / (N + 1 : ℕ) * ((if z ∈ C then 1 else 0) +
        (1 - if z ∈ C then 1 else 0) * passAtK (k - 1) (successProb p C θ)) := by
    intro z
    by_cases hz : z ∈ C
    · simp only [passAtKWeight, hz, ↓reduceIte]
      rw [← sum_mul, sum_prod_eq_one π hπ N]
      ring
    · simp only [passAtKWeight, hz, ↓reduceIte, zero_add, Nat.add_sub_cancel]
      rw [show (∑ y' : Fin N → Y, (∏ j, π (y' j)) *
          ((k : ℝ) / (N + 1 : ℕ) * passAtKEstimator N (k - 1) (successCount C y'))) =
          (k : ℝ) / (N + 1 : ℕ) * ∑ y' : Fin N → Y, (∏ j, π (y' j)) *
            passAtKEstimator N (k - 1) (successCount C y') by
        rw [mul_sum]
        exact sum_congr rfl fun y' _ => by ring,
        sum_prod_mul_passAtKEstimator π hπ0 hπ C (by omega)]
      simp [successProb, hπdef]
  rw [sum_fun_insertNth i]
  have hz : ∀ z, ∑ y' : Fin N → Y, (∏ j, π (Fin.insertNth (α := fun _ => Y) i z y' j)) •
      (passAtKWeight (N + 1) k (successCount C (Fin.insertNth (α := fun _ => Y) i z y'))
        (Fin.insertNth (α := fun _ => Y) i z y' i ∈ C) •
        s (Fin.insertNth (α := fun _ => Y) i z y' i)) =
      (π z * ((k : ℝ) / (N + 1 : ℕ) * ((if z ∈ C then 1 else 0) +
        (1 - if z ∈ C then 1 else 0) * passAtK (k - 1) (successProb p C θ)))) • s z := by
    intro z
    simp only [prod_insertNth, successCount_insertNth, Fin.insertNth_apply_same]
    rw [← hinner z, mul_sum, sum_smul]
    exact sum_congr rfl fun y' _ => by rw [smul_smul]; congr 1; ring
  change ∑ z, ∑ y' : Fin N → Y, (∏ j, π (Fin.insertNth (α := fun _ => Y) i z y' j)) •
      (passAtKWeight (N + 1) k (successCount C (Fin.insertNth (α := fun _ => Y) i z y'))
        (Fin.insertNth (α := fun _ => Y) i z y' i ∈ C) •
        s (Fin.insertNth (α := fun _ => Y) i z y' i)) = _
  rw [sum_congr rfl fun z _ => hz z]
  -- Split the indicator and use the score identities.
  have hsplit : ∀ z, (π z * ((k : ℝ) / (N + 1 : ℕ) * ((if z ∈ C then 1 else 0) +
      (1 - if z ∈ C then 1 else 0) * passAtK (k - 1) (successProb p C θ)))) • s z =
      ((k : ℝ) / (N + 1 : ℕ) * (1 - passAtK (k - 1) (successProb p C θ))) •
          ((π z * if z ∈ C then 1 else 0) • s z) +
        ((k : ℝ) / (N + 1 : ℕ) * passAtK (k - 1) (successProb p C θ)) • (π z • s z) := by
    intro z
    rw [smul_smul, smul_smul, ← add_smul]
    congr 1
    ring
  rw [sum_congr rfl fun z _ => hsplit z, sum_add_distrib, ← smul_sum, ← smul_sum, hscore,
    smul_zero, add_zero, ← hgrad]
  congr 1
  simp only [passAtK]
  ring

/-- **The pass@k gradient estimate is unbiased.** Let $Y$ be a finite set of responses,
$C \subseteq Y$ the set of correct responses, $E$ a real Hilbert space and
$\theta \mapsto \pi_\theta$ a family of probability mass functions on $Y$ indexed by $E$, and let
$1 \le k \le n$ be integers. At a point $\theta$ where $\pi_\theta(y) > 0$ and
$\theta' \mapsto \pi_{\theta'}(y)$ is differentiable for every $y \in Y$, let
$y_1, \dots, y_n$ be drawn independently from $\pi_\theta$, $c$ of them correct, and let
$w_i = k/n$ if $y_i$ is correct and
$w_i = \frac{k}{n} \bigl(1 - \binom{n-c-1}{k-1} / \binom{n-1}{k-1}\bigr)$ otherwise. Then

$$\mathbb{E}\Bigl[\sum_{i=1}^{n} w_i\, \nabla_\theta \log \pi_\theta(y_i)\Bigr]
  = \nabla_\theta J_k(\theta),$$

where $p(\theta) = \sum_{y \in C} \pi_\theta(y)$ is the success probability,
$J_k(\theta) = 1 - (1 - p(\theta))^k$ is the pass@k, and $\log$ is the natural logarithm.

Source: derived here. Background for the pass@k policy gradient: [Y. Tang, K. Zheng,
G. Synnaeve and R. Munos, *Optimizing language models for inference time objectives using
reinforcement learning*][tang2025optimizing] (not read; unverified); [C. Walder and D. Karkhanis,
*Pass@K policy optimization: solving harder reinforcement learning problems*][walder2025passk]
(not read; unverified). -/
theorem sum_prod_smul_passAtKGradientEstimate [Fintype Y] [DecidableEq Y] (p : E → PMF Y)
    (C : Finset Y) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {θ : E} (hpos : ∀ y, 0 < p θ y)
    (hdiff : ∀ y, DifferentiableAt ℝ (fun θ' => (p θ' y).toReal) θ) :
    ∑ y : Fin n → Y, (∏ i, (p θ (y i)).toReal) • passAtKGradientEstimate p C k y θ =
      ∇ (fun θ' => passAtK k (successProb p C θ')) θ := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  rw [(gradient_passAtK_successProb p C k hpos hdiff).1]
  unfold passAtKGradientEstimate
  simp_rw [smul_sum]
  rw [sum_comm, sum_congr rfl fun i _ =>
    sum_prod_smul_weight_smul p C hk1 hkn hpos hdiff i, sum_const, card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1
  have : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

/-- **A baseline from the other responses keeps the pass@k gradient estimate unbiased.** Let $Y$
be a finite set of responses, $C \subseteq Y$ the set of correct responses, $E$ a real Hilbert space
and $\theta \mapsto \pi_\theta$ a family of probability mass functions on $Y$ indexed by $E$, and
let $1 \le k \le N + 1$ be integers. At a point $\theta$ where $\pi_\theta(y) > 0$ and
$\theta' \mapsto \pi_{\theta'}(y)$ is differentiable for every $y \in Y$, let
$y_1, \dots, y_{N+1}$ be drawn independently from $\pi_\theta$ and $w_i$ be the weights of the
pass@k gradient estimate. For every family of functions $b_i : Y^N \to \mathbb{R}$, let
$y_{-i} \in Y^N$ be the responses other than $y_i$, in their order. Then

$$\mathbb{E}\Bigl[\sum_{i=1}^{N+1} \bigl(w_i - b_i(y_{-i})\bigr)\,
  \nabla_\theta \log \pi_\theta(y_i)\Bigr] = \nabla_\theta J_k(\theta),$$

where $J_k(\theta) = 1 - (1 - p(\theta))^k$ is the pass@k of the success probability
$p(\theta) = \sum_{y \in C} \pi_\theta(y)$ and $\log$ is the natural logarithm.

Source: derived here. Background for the pass@k policy gradient: [Y. Tang, K. Zheng,
G. Synnaeve and R. Munos, *Optimizing language models for inference time objectives using
reinforcement learning*][tang2025optimizing] (not read; unverified); [C. Walder and D. Karkhanis,
*Pass@K policy optimization: solving harder reinforcement learning problems*][walder2025passk]
(not read; unverified). -/
theorem sum_prod_smul_passAtKGradientEstimate_sub_baseline [Fintype Y] [DecidableEq Y]
    (p : E → PMF Y) (C : Finset Y)
    {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N + 1) (b : Fin (N + 1) → (Fin N → Y) → ℝ) {θ : E}
    (hpos : ∀ y, 0 < p θ y) (hdiff : ∀ y, DifferentiableAt ℝ (fun θ' => (p θ' y).toReal) θ) :
    ∑ y : Fin (N + 1) → Y, (∏ i, (p θ (y i)).toReal) •
        ∑ i, (passAtKWeight (N + 1) k (successCount C y) (y i ∈ C) - b i (Fin.removeNth i y)) •
          ∇ (fun θ' => Real.log (p θ' (y i)).toReal) θ =
      ∇ (fun θ' => passAtK k (successProb p C θ')) θ := by
  set π : Y → ℝ := fun z => (p θ z).toReal with hπdef
  set s : Y → E := fun z => ∇ (fun θ' => Real.log (p θ' z).toReal) θ with hs
  have hscore : ∑ z, π z • s z = 0 := PMF.sum_toReal_smul_gradient_log_eq_zero p hpos hdiff
  -- Each baseline term has expectation zero.
  have hb : ∀ i : Fin (N + 1), ∑ y : Fin (N + 1) → Y, (∏ j, π (y j)) •
      (b i (Fin.removeNth i y) • s (y i)) = 0 := by
    intro i
    rw [sum_fun_insertNth i]
    simp only [prod_insertNth, Fin.removeNth_insertNth, Fin.insertNth_apply_same]
    have : ∀ z, ∑ y' : Fin N → Y, (π z * ∏ j, π (y' j)) • (b i y' • s z) =
        (∑ y' : Fin N → Y, (∏ j, π (y' j)) * b i y') • (π z • s z) := by
      intro z
      rw [sum_smul]
      exact sum_congr rfl fun y' _ => by simp only [smul_smul]; congr 1; ring
    rw [sum_congr rfl fun z _ => this z, ← smul_sum, hscore, smul_zero]
  have hsplit : ∀ y : Fin (N + 1) → Y, (∏ i, π (y i)) •
      ∑ i, (passAtKWeight (N + 1) k (successCount C y) (y i ∈ C) - b i (Fin.removeNth i y)) •
        s (y i) =
      (∏ i, π (y i)) • passAtKGradientEstimate p C k y θ -
        ∑ i, (∏ j, π (y j)) • (b i (Fin.removeNth i y) • s (y i)) := by
    intro y
    simp only [passAtKGradientEstimate, sub_smul, sum_sub_distrib, smul_sub, smul_sum]
    rfl
  change ∑ y : Fin (N + 1) → Y, (∏ i, π (y i)) •
      ∑ i, (passAtKWeight (N + 1) k (successCount C y) (y i ∈ C) - b i (Fin.removeNth i y)) •
        s (y i) = _
  rw [sum_congr rfl fun y _ => hsplit y, sum_sub_distrib,
    sum_prod_smul_passAtKGradientEstimate p C hk1 hkN hpos hdiff, sum_comm,
    sum_congr rfl fun i _ => hb i, sum_const_zero, sub_zero]

end Gradient

end Cslib.MachineLearning.VerifiableRewards
