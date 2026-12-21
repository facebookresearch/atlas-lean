/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PolynomialWeights

/-!
# A second-order regret bound for polynomial weights

Prediction with expert advice on a finite set `K` of `n` experts, with the multiplicative weights
algorithm in its polynomial (Prod) form of `CSLibExt.MachineLearning.PolynomialWeights`: every
weight starts at `1`, the weight of expert `i` is multiplied by `1 - η ℓₜ(i)` after round `t`,
and the algorithm plays the normalized weights `pₜ`.

For `0 < η ≤ 1/2` and losses in `[-1, 1]`, in particular for losses in `[0, 1]`, the total
expected loss is at most `∑ₜ ℓₜ(i) + η ∑ₜ ℓₜ(i)² + log n / η` for every expert `i`. The bound
replaces the first-order term `η ∑ₜ |ℓₜ(i)|` of `polynomialWeights_regret` by the second-order
term `η ∑ₜ ℓₜ(i)²`, which is never larger for losses in `[-1, 1]`.

## Main results

* `polynomialWeights_regret_sq`: the second-order bound.

## Implementation notes

The proof divides by `η` the potential bound `log_bounds_sq` of `PolynomialWeights`, which
compares the logarithm of the weight of expert `i`, at least `-η ∑ₜ ℓₜ(i) - η² ∑ₜ ℓₜ(i)²`, with
the logarithm of the total weight, at most `log n - η ∑ₜ ⟨pₜ, ℓₜ⟩`.

## References

* N. Cesa-Bianchi, Y. Mansour and G. Stoltz, *Improved second-order bounds for prediction with
  expert advice*, Machine Learning (2007) (not read; unverified)
-/

@[expose] public section

namespace Cslib.MachineLearning.PolynomialWeights

open Finset

variable {K : Type*} [Fintype K]

/-- **Second-order regret bound of polynomial weights.** Let $K$ be a finite set of $n$ experts
and let $\ell_0, \ell_1, \dots$ be loss vectors on $K$. The polynomial weights (Prod) algorithm
with rate $\eta$ starts every weight at $w_0(i) = 1$, updates
$w_{t+1}(i) = w_t(i)\,(1 - \eta\,\ell_t(i))$, and plays $p_t(i) = w_t(i) / \sum_j w_t(j)$. If
$0 < \eta \le 1/2$ and every loss of the first $T$ rounds lies in $[-1, 1]$, in particular if
every such loss lies in $[0, 1]$, then for every expert $i$,
$$\sum_{t < T} \sum_{j \in K} p_t(j)\, \ell_t(j) \le \sum_{t < T} \ell_t(i)
+ \eta \sum_{t < T} \ell_t(i)^2 + \frac{\log n}{\eta},$$
where $\log$ is the natural logarithm.

Source: derived here. Background: N. Cesa-Bianchi, Y. Mansour and G. Stoltz, *Improved second-order
bounds for prediction with expert advice*, Machine Learning, 2007 (not read; unverified). -/
theorem polynomialWeights_regret_sq {η : ℝ} (hη : 0 < η) (hη2 : η ≤ 1 / 2) {ℓ : ℕ → K → ℝ}
    {T : ℕ} (hℓ : ∀ t < T, ∀ j, ℓ t j ∈ Set.Icc (-1 : ℝ) 1) (i : K) :
    ∑ t ∈ range T, ∑ j, polynomialWeights η ℓ t j * ℓ t j ≤
      ∑ t ∈ range T, ℓ t i + η * ∑ t ∈ range T, ℓ t i ^ 2 +
        Real.log (Fintype.card K) / η := by
  have h := log_bounds_sq hη hη2 hℓ i
  -- divide by `η`
  have key : η * ∑ t ∈ range T, ∑ j, polynomialWeights η ℓ t j * ℓ t j ≤
      η * (∑ t ∈ range T, ℓ t i + η * ∑ t ∈ range T, ℓ t i ^ 2 +
        Real.log (Fintype.card K) / η) := by
    rw [mul_add, mul_add, mul_div_cancel₀ _ hη.ne']
    nlinarith
  exact le_of_mul_le_mul_left key hη

end Cslib.MachineLearning.PolynomialWeights
