/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Concentration.McDiarmidPi
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Variance

/-!
# The norm of a sum of independent bounded centred vectors

Let `E` be a complete, second-countable real inner product space with its Borel σ-algebra, let
`b i ≥ 0` for `i : Fin n`, and let `μ i` be probability measures on the closed balls of radius
`b i` centred at `0`, with mean `0`. Under the product measure `Measure.pi μ`, the coordinates
`X i` are independent random vectors with `‖X i‖ ≤ b i` and mean `0`. With `S = ∑ i, X i` and
`B = ∑ i, b i ^ 2` (`norm_sum_concentration`):

* `E ‖S‖² ≤ B`;
* for `t ≥ 0`, `P(‖S‖ ≥ √B + t) ≤ exp (-t² / (2 B))`.

The bounds do not depend on the dimension of `E`.

## Implementation notes

* The cross terms `E ⟪X i, X j⟫`, `i ≠ j`, vanish by independence (`IndepFun.integral_bilin`
  with the inner product), which gives `E ‖S‖² = ∑ i, E ‖X i‖²`.
* The map `x ↦ ‖∑ i, x i‖` changes by at most `2 b i` when the `i`-th coordinate changes, so
  McDiarmid's inequality for product measures
  (`ProbabilityTheory.measureReal_sub_integral_ge_le_of_bounded_differences`) bounds its
  deviations above its mean by `exp (-t² / (2 B))`; the mean is at most `√B` by the first bound.
* The vectors are the coordinates of the product of measures on the closed balls, so the bound
  `‖X i‖ ≤ b i` holds at every point, as the bounded-differences hypothesis requires.

## References

* C. McDiarmid, *On the method of bounded differences*, Surveys in Combinatorics 1989,
  London Mathematical Society Lecture Note Series 141, Cambridge University Press, 1989,
  148–188 (not read; unverified).
* I. Pinelis, *Optimum Bounds for the Distributions of Martingales in Banach Spaces*, The Annals
  of Probability, 1994 (not read; unverified).
-/

@[expose] public section

open MeasureTheory Real Finset
open scoped NNReal RealInnerProductSpace

namespace ProbabilityTheory.BoundedVectors

variable {E : Type*} [NormedAddCommGroup E] {n : ℕ} {b : Fin n → ℝ≥0}

-- Each coordinate has norm at most its radius.
theorem norm_coe_le (x : ∀ i, Metric.closedBall (0 : E) (b i)) (i : Fin n) :
    ‖(x i : E)‖ ≤ b i :=
  mem_closedBall_zero_iff.1 (x i).2

-- The norm of the sum is at most the sum of the radii.
theorem norm_sum_coe_le (x : ∀ i, Metric.closedBall (0 : E) (b i)) :
    ‖∑ i, (x i : E)‖ ≤ ∑ i, (b i : ℝ) :=
  (_root_.norm_sum_le _ _).trans (sum_le_sum fun i _ => norm_coe_le x i)

-- Changing one coordinate changes the norm of the sum by at most twice its radius.
theorem abs_norm_sum_update_le (x : ∀ i, Metric.closedBall (0 : E) (b i)) (i : Fin n)
    (y : Metric.closedBall (0 : E) (b i)) :
    |‖∑ j, (Function.update x i y j : E)‖ - ‖∑ j, (x j : E)‖| ≤ ((2 * b i : ℝ≥0) : ℝ) := by
  have hupd : ∀ j, (Function.update x i y j : E) =
      Function.update (fun j => (x j : E)) i (y : E) j := fun j =>
    Function.apply_update (fun j (z : Metric.closedBall (0 : E) (b j)) => (z : E)) x i y j
  have hdiff : ∑ j, (Function.update x i y j : E) - ∑ j, (x j : E) = (y : E) - (x i : E) := by
    simp_rw [hupd]
    rw [sum_update_of_mem (mem_univ i), sum_eq_add_sum_sdiff_singleton_of_mem (mem_univ i)]
    abel
  calc |‖∑ j, (Function.update x i y j : E)‖ - ‖∑ j, (x j : E)‖|
      ≤ ‖∑ j, (Function.update x i y j : E) - ∑ j, (x j : E)‖ := abs_norm_sub_norm_le _ _
    _ = ‖(y : E) - (x i : E)‖ := by rw [hdiff]
    _ ≤ ‖(y : E)‖ + ‖(x i : E)‖ := norm_sub_le _ _
    _ ≤ b i + b i := add_le_add (mem_closedBall_zero_iff.1 y.2) (norm_coe_le x i)
    _ = ((2 * b i : ℝ≥0) : ℝ) := by push_cast; ring

variable [MeasurableSpace E]

-- The coordinates are measurable.
theorem measurable_coe (i : Fin n) :
    Measurable fun x : ∀ i, Metric.closedBall (0 : E) (b i) => (x i : E) :=
  measurable_subtype_coe.comp (measurable_pi_apply i)

variable [BorelSpace E] [SecondCountableTopology E]

-- The norm of the sum is measurable.
theorem measurable_norm_sum :
    Measurable fun x : ∀ i, Metric.closedBall (0 : E) (b i) => ‖∑ i, (x i : E)‖ :=
  (Finset.measurable_sum univ fun i _ => measurable_coe i).norm

variable {μ : ∀ i, Measure (Metric.closedBall (0 : E) (b i))} [∀ i, IsProbabilityMeasure (μ i)]

-- The coordinates are integrable.
theorem integrable_coe (i : Fin n) :
    Integrable (fun x : ∀ i, Metric.closedBall (0 : E) (b i) => (x i : E)) (Measure.pi μ) :=
  Integrable.of_bound (measurable_coe i).aestronglyMeasurable (b i)
    (ae_of_all _ fun x => norm_coe_le x i)

variable [InnerProductSpace ℝ E]

-- The inner products of two coordinates are integrable.
theorem integrable_inner (i j : Fin n) :
    Integrable (fun x : ∀ i, Metric.closedBall (0 : E) (b i) => ⟪(x i : E), (x j : E)⟫)
      (Measure.pi μ) :=
  Integrable.of_bound (Measurable.inner (measurable_coe i) (measurable_coe j)).aestronglyMeasurable
    (b i * b j) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (norm_coe_le x i) (norm_coe_le x j) (norm_nonneg _) (b i).2))

variable [CompleteSpace E]

-- Two different centred coordinates have uncorrelated inner product.
theorem integral_inner_eq_zero (hmean : ∀ i, ∫ z, (z : E) ∂μ i = 0) {i j : Fin n} (hij : i ≠ j) :
    ∫ x, ⟪(x i : E), (x j : E)⟫ ∂Measure.pi μ = 0 := by
  have hind : iIndepFun (fun i (x : ∀ i, Metric.closedBall (0 : E) (b i)) => (x i : E))
      (Measure.pi μ) :=
    iIndepFun_pi (X := fun i (z : Metric.closedBall (0 : E) (b i)) => (z : E))
      fun i => measurable_subtype_coe.aemeasurable
  have h := (hind.indepFun hij).integral_bilin (integrable_coe i) (integrable_coe j)
    (innerSL ℝ (E := E))
  have hm : ∀ k, ∫ x, (x k : E) ∂Measure.pi μ = 0 := fun k => by
    rw [integral_comp_eval (μ := μ) (i := k) (f := fun z => (z : E))
      measurable_subtype_coe.aestronglyMeasurable]
    exact hmean k
  have h' : ∫ x, ⟪(x i : E), (x j : E)⟫ ∂Measure.pi μ =
      ∫ x, innerSL ℝ (x i : E) (x j : E) ∂Measure.pi μ := rfl
  rw [h', h, hm i, hm j, map_zero]

-- The second moment of the norm of the sum is at most the sum of the squared radii.
theorem integral_norm_sum_sq_le (hmean : ∀ i, ∫ z, (z : E) ∂μ i = 0) :
    ∫ x, ‖∑ i, (x i : E)‖ ^ 2 ∂Measure.pi μ ≤ ∑ i, (b i : ℝ) ^ 2 := by
  have hexp : ∀ x : ∀ i, Metric.closedBall (0 : E) (b i),
      ‖∑ i, (x i : E)‖ ^ 2 = ∑ i, ∑ j, ⟪(x i : E), (x j : E)⟫ := fun x => by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum]
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => integrable_inner i j]
  refine sum_le_sum fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => integrable_inner i j,
    sum_eq_single_of_mem i (mem_univ i) fun j _ hji => integral_inner_eq_zero hmean hji.symm]
  calc ∫ x, ⟪(x i : E), (x i : E)⟫ ∂Measure.pi μ
      ≤ ∫ _x, ((b i : ℝ) ^ 2) ∂Measure.pi μ :=
        integral_mono (integrable_inner i i) (integrable_const _) fun x => by
          rw [real_inner_self_eq_norm_sq]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_coe_le x i) 2
    _ = (b i : ℝ) ^ 2 := by simp

-- The mean of the norm of the sum is at most the square root of the sum of the squared radii.
theorem integral_norm_sum_le (hmean : ∀ i, ∫ z, (z : E) ∂μ i = 0) :
    ∫ x, ‖∑ i, (x i : E)‖ ∂Measure.pi μ ≤ √(∑ i, (b i : ℝ) ^ 2) := by
  set f := fun x : ∀ i, Metric.closedBall (0 : E) (b i) => ‖∑ i, (x i : E)‖
  have hf2 : MemLp f 2 (Measure.pi μ) :=
    MemLp.of_bound measurable_norm_sum.aestronglyMeasurable (∑ i, (b i : ℝ))
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_norm]
        exact norm_sum_coe_le x)
  have hvar := variance_nonneg f (Measure.pi μ)
  rw [variance_eq_sub hf2] at hvar
  have hsq : (∫ x, f x ∂Measure.pi μ) ^ 2 ≤ ∑ i, (b i : ℝ) ^ 2 := by
    have h2 : ∫ x, (f ^ 2) x ∂Measure.pi μ = ∫ x, ‖∑ i, (x i : E)‖ ^ 2 ∂Measure.pi μ := rfl
    have := integral_norm_sum_sq_le (μ := μ) hmean
    linarith
  exact (le_abs_self _).trans (abs_le_sqrt hsq)

/-- **Norm of a sum of independent bounded centred vectors.** Let $E$ be a complete,
second-countable real inner product space with its Borel σ-algebra, let $n$ be a natural number
and $b_0, \dots, b_{n-1} \ge 0$, and for each $i < n$ let $\mu_i$ be a probability measure on the
closed ball $\{z \in E : \lVert z \rVert \le b_i\}$ with mean $\int z \, d\mu_i(z) = 0$. Under the
product measure $\mu$ of the $\mu_i$, the coordinates $X_0, \dots, X_{n-1}$ are independent random
vectors with $\lVert X_i \rVert \le b_i$ and mean $0$. Let $S = \sum_{i<n} X_i$ and
$B = \sum_{i<n} b_i^2$. Then:

1. $\mathbb{E}_\mu \lVert S \rVert^2 \le B$;
2. for every real $t \ge 0$,
   $\mu\bigl(\{\lVert S \rVert \ge \sqrt{B} + t\}\bigr) \le \exp\bigl(-t^2 / (2B)\bigr)$, where
   the right-hand side is read as $1$ when $B = 0$, as division by zero gives $0$.

Source: derived here. The concentration step applies McDiarmid's inequality: C. McDiarmid,
*On the method of bounded differences*, Surveys in Combinatorics 1989, London Mathematical Society
Lecture Note Series 141, Cambridge University Press, 1989, 148–188 (not read; unverified).
Background: I. Pinelis, *Optimum Bounds for the Distributions of Martingales in Banach Spaces*,
The Annals of Probability, 1994 (not read; unverified). -/
theorem norm_sum_concentration (hmean : ∀ i, ∫ z, (z : E) ∂μ i = 0) :
    ∫ x, ‖∑ i, (x i : E)‖ ^ 2 ∂Measure.pi μ ≤ ∑ i, (b i : ℝ) ^ 2 ∧
    ∀ t : ℝ, 0 ≤ t →
      (Measure.pi μ).real {x | √(∑ i, (b i : ℝ) ^ 2) + t ≤ ‖∑ i, (x i : E)‖} ≤
        exp (-t ^ 2 / (2 * ∑ i, (b i : ℝ) ^ 2)) := by
  refine ⟨integral_norm_sum_sq_le hmean, fun t ht => ?_⟩
  have hmc := measureReal_sub_integral_ge_le_of_bounded_differences (μ := μ)
    (f := fun x => ‖∑ i, (x i : E)‖) (c := fun i => 2 * b i) measurable_norm_sum
    (fun x i y => abs_norm_sum_update_le x i y) ht
  have hmean' := integral_norm_sum_le (μ := μ) hmean
  have hsub : {x : ∀ i, Metric.closedBall (0 : E) (b i) |
      √(∑ i, (b i : ℝ) ^ 2) + t ≤ ‖∑ i, (x i : E)‖} ⊆
      {x | t ≤ ‖∑ i, (x i : E)‖ - ∫ y, ‖∑ i, (y i : E)‖ ∂Measure.pi μ} := fun x hx => by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    linarith
  refine (measureReal_mono hsub).trans (hmc.trans_eq ?_)
  congr 1
  push_cast
  simp_rw [mul_pow]
  rw [← mul_sum]
  ring

end ProbabilityTheory.BoundedVectors
