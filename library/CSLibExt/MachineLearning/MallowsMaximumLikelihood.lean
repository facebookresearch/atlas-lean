/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.RankDistances
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic

/-!
# The most likely centre of the Mallows model of rankings is a Kemeny ranking

A ranking of $n$ items is a permutation $\sigma$ of $\{0, \dots, n - 1\}$, where $\sigma(a)$ is the
rank of item $a$ and rank $0$ is the top, as in `RankDistances`. The Kendall distance
$d(\sigma, \tau)$ (`kendallTau σ τ`) is the number of pairs of items that $\sigma$ and $\tau$ put in
opposite orders. The Mallows model with parameter $\varphi > 0$ and centre $\tau$ gives each ranking
$\sigma$ the weight $\varphi^{d(\sigma, \tau)}$ and draws it with probability
$\varphi^{d(\sigma, \tau)}/Z(\tau)$, where $Z(\tau)$ is the sum of all the weights. A sample of $m$
rankings drawn independently has the likelihood $\prod_k \varphi^{d(\sigma_k, \tau)}/Z(\tau)$. A
Kemeny ranking of the sample is a ranking with the least sum of Kendall distances to the rankings of
the sample.

The normalizer $Z(\tau)$ does not depend on the centre. So for $0 < \varphi < 1$ a centre maximizes
the likelihood of a sample of $m$ rankings exactly when it is a Kemeny ranking of the sample; for
$\varphi > 1$ exactly when it maximizes the sum of the Kendall distances; and for $\varphi = 1$
every centre gives the likelihood $1/(n!)^m$. For $0 < \varphi < 1$ the centre is the only most
likely ranking.

* `sum_pow_kendallTau_eq`: the normalizer does not depend on the centre.
* `isMaxLikelihood_iff`: for $0 < \varphi < 1$, the most likely centres are the Kemeny rankings.
* `isMaxLikelihood_iff_of_one_lt`, `likelihood_one`: the cases $\varphi > 1$ and $\varphi = 1$.
* `lt_weight_centre`: for $0 < \varphi < 1$, the centre is the only most likely ranking.

**Reading.** For the three rankings of three items given by the identity twice and by the exchange
of items $0$ and $1$ once, the identity maximizes the likelihood at $\varphi = 1/2$ and the exchange
does not.
-/

@[expose] public section

namespace Cslib.MachineLearning.MallowsMaximumLikelihood

open Finset MetaMathlibExt

variable {n m : ℕ} {φ : ℝ}

/-- **For every real $\varphi$ and every ranking $\tau$ of $n$ items, the sum of
$\varphi^{d(\sigma, \tau)}$ over all rankings $\sigma$ does not depend on $\tau$.** Here $d$ is the
Kendall distance, and the sum equals the sum of $\varphi^{d(\sigma, 1)}$ over all rankings $\sigma$,
with $1$ the identity.

Source: in substance, C. L. Mallows, Biometrika 44 (1957). -/
theorem sum_pow_kendallTau_eq (φ : ℝ) (τ : Equiv.Perm (Fin n)) :
    ∑ σ : Equiv.Perm (Fin n), φ ^ kendallTau σ τ =
      ∑ σ : Equiv.Perm (Fin n), φ ^ kendallTau σ 1 := by
  simp only [kendallTau_relabel _ τ]
  exact Fintype.sum_equiv (Equiv.mulRight τ.symm) _ _ fun σ => rfl

-- The likelihood of a sample is `φ` to the total distance over the normalizer to the power `m`.
private theorem likelihood_eq (φ : ℝ) (s : Fin m → Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin n)) :
    ∏ k, φ ^ kendallTau (s k) τ / ∑ σ, φ ^ kendallTau σ τ =
      φ ^ (∑ k, kendallTau (s k) τ) / (∑ σ : Equiv.Perm (Fin n), φ ^ kendallTau σ 1) ^ m := by
  rw [prod_div_distrib, prod_pow_eq_pow_sum, prod_const, card_univ, Fintype.card_fin,
    sum_pow_kendallTau_eq]

-- For `φ > 0` the normalizer is positive.
private theorem sum_pos_of_pos (hφ : 0 < φ) :
    0 < ∑ σ : Equiv.Perm (Fin n), φ ^ kendallTau σ 1 :=
  sum_pos (fun _ _ => pow_pos hφ _) univ_nonempty

/-- **For $0 < \varphi < 1$ and a sample of $m$ rankings, a centre maximizes the likelihood of the
Mallows model exactly when it is a Kemeny ranking of the sample, a ranking with the least sum of
Kendall distances to the rankings of the sample.** A sample $\sigma_1, \dots, \sigma_m$ of rankings
of $n$ items has, for the centre $\tau$, the likelihood
$\prod_k \varphi^{d(\sigma_k, \tau)}/Z(\tau)$, where $d$ is the Kendall distance and $Z(\tau)$ is
the sum of $\varphi^{d(\sigma, \tau)}$ over all rankings $\sigma$. For every $m$, including $m = 0$,
the centre $\tau$ gives the largest likelihood exactly when
$\sum_k d(\sigma_k, \tau) \le \sum_k d(\sigma_k, \tau')$ for every ranking $\tau'$.

Source: in substance, H. P. Young, American Political Science Review 82 (1988). -/
theorem isMaxLikelihood_iff (hφ0 : 0 < φ) (hφ1 : φ < 1) (s : Fin m → Equiv.Perm (Fin n))
    (τ : Equiv.Perm (Fin n)) :
    (∀ τ' : Equiv.Perm (Fin n),
        ∏ k, φ ^ kendallTau (s k) τ' / ∑ σ, φ ^ kendallTau σ τ' ≤
          ∏ k, φ ^ kendallTau (s k) τ / ∑ σ, φ ^ kendallTau σ τ) ↔
      ∀ τ' : Equiv.Perm (Fin n), ∑ k, kendallTau (s k) τ ≤ ∑ k, kendallTau (s k) τ' := by
  have hZ := pow_pos (sum_pos_of_pos (n := n) hφ0) m
  simp only [likelihood_eq, div_le_div_iff_of_pos_right hZ,
    pow_le_pow_iff_right_of_lt_one₀ hφ0 hφ1]

/-- **For $\varphi > 1$ and a sample of $m$ rankings, a centre maximizes the likelihood of the
Mallows model exactly when it maximizes the sum of the Kendall distances to the rankings of the
sample.** A sample $\sigma_1, \dots, \sigma_m$ of rankings of $n$ items has, for the centre $\tau$,
the likelihood $\prod_k \varphi^{d(\sigma_k, \tau)}/Z(\tau)$, where $d$ is the Kendall distance and
$Z(\tau)$ is the sum of $\varphi^{d(\sigma, \tau)}$ over all rankings $\sigma$. The centre $\tau$
gives the largest likelihood exactly when $\sum_k d(\sigma_k, \tau') \le \sum_k d(\sigma_k, \tau)$
for every ranking $\tau'$.

Source: derived here. -/
theorem isMaxLikelihood_iff_of_one_lt (hφ : 1 < φ) (s : Fin m → Equiv.Perm (Fin n))
    (τ : Equiv.Perm (Fin n)) :
    (∀ τ' : Equiv.Perm (Fin n),
        ∏ k, φ ^ kendallTau (s k) τ' / ∑ σ, φ ^ kendallTau σ τ' ≤
          ∏ k, φ ^ kendallTau (s k) τ / ∑ σ, φ ^ kendallTau σ τ) ↔
      ∀ τ' : Equiv.Perm (Fin n), ∑ k, kendallTau (s k) τ' ≤ ∑ k, kendallTau (s k) τ := by
  have hZ := pow_pos (sum_pos_of_pos (n := n) (zero_lt_one.trans hφ)) m
  simp only [likelihood_eq, div_le_div_iff_of_pos_right hZ, pow_le_pow_iff_right₀ hφ]

/-- **For $\varphi = 1$ and a sample of $m$ rankings of $n$ items, every centre gives the likelihood
$1/(n!)^m$.** With $\varphi = 1$ every ranking has weight $1$, so the model is the uniform law on
the $n!$ rankings, whatever the centre.

Source: derived here. -/
theorem likelihood_one (s : Fin m → Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin n)) :
    ∏ k, (1 : ℝ) ^ kendallTau (s k) τ / ∑ σ, (1 : ℝ) ^ kendallTau σ τ =
      1 / (n.factorial : ℝ) ^ m := by
  simp [prod_const, Fintype.card_perm]

/-- **For $0 < \varphi < 1$, the centre of the Mallows model is the only most likely ranking.** For
rankings $\sigma \ne \tau$ of $n$ items, the probability $\varphi^{d(\sigma, \tau)}/Z(\tau)$ of
$\sigma$ under the centre $\tau$, with $d$ the Kendall distance and $Z(\tau)$ the sum of all the
weights, is less than the probability $\varphi^{d(\tau, \tau)}/Z(\tau) = 1/Z(\tau)$ of $\tau$.

Source: in substance, C. L. Mallows, Biometrika 44 (1957). -/
theorem lt_weight_centre (hφ0 : 0 < φ) (hφ1 : φ < 1) {σ τ : Equiv.Perm (Fin n)} (h : σ ≠ τ) :
    φ ^ kendallTau σ τ / ∑ ρ, φ ^ kendallTau ρ τ <
      φ ^ kendallTau τ τ / ∑ ρ, φ ^ kendallTau ρ τ := by
  rw [sum_pow_kendallTau_eq, kendallTau_self, pow_zero]
  refine div_lt_div_of_pos_right (pow_lt_one₀ hφ0.le hφ1 ?_) (sum_pos_of_pos hφ0)
  exact fun h0 => h (kendallTau_eq_zero_iff.1 h0)

end Cslib.MachineLearning.MallowsMaximumLikelihood
