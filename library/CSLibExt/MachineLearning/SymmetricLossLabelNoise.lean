/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Discriminative.LogisticRegression
import MathlibExt.Analysis.SpecialFunctions.SoftmaxLimits
import Mathlib.Tactic

/-!
# Below a threshold, uniform label noise keeps the minimizers of losses with a constant label sum

For $K \ge 2$ labels and a loss whose sum over the labels is the same constant $C$ for every
prediction, uniform label noise of rate $\eta \in [0, 1]$, under which the label stays with
probability $1 - \eta$ and moves to each other label with probability $\eta/(K - 1)$, makes the
noisy weighted risk of every predictor $1 - K\eta/(K - 1)$ times its weighted risk plus
$\eta C W/(K - 1)$, $W$ being the total weight of the data. So for $\eta < (K - 1)/K$ the two risks
order the predictors in the same way and have the same minimizers over every set of predictors;
above $(K - 1)/K$ the order is reversed. The absolute error between a probability vector and the
label is such a loss, with $C = 2(K - 1)$. The cross-entropy is not: its sum over the labels is at
least $K \log K$, with equality exactly at constant scores.

* `risk`, `noisyRisk`: the weighted risk of a predictor, and its weighted risk under uniform label
  noise of rate $\eta$.
* `noisyRisk_eq`: the noisy risk is an affine function of the clean risk.
* `noisyRisk_le_iff`: the order of the risks below, above and at the rate $(K - 1)/K$.
* `isMinOn_noisyRisk_iff`: below that rate the minimizers over any set of predictors coincide.
* `sum_absError`, `le_sum_crossEntropy`: the absolute error has a constant sum, the cross-entropy
  has not.

**Reading.** With $K = 3$ labels and the absolute error, $C = 4$; at the rate $\eta = 1/2$ the noisy
risk is $R/4 + W$, so the predictors are ranked as without noise, while at the rate $2/3$ every
predictor has the noisy risk $4W/3$. With $K = 2$ and the rate $3/4$ the order is reversed. The sum
of the cross-entropy over three labels is $3 \log 3$ at the scores $0, 0, 0$ and larger at the
scores $1, 0, 0$ (tests).

## References

* A. Ghosh, H. Kumar and P. S. Sastry, *Robust loss functions under label noise for deep neural
  networks*, Proceedings of the AAAI Conference on Artificial Intelligence 31 (2017).
* N. Manwani and P. S. Sastry, *Noise tolerance under risk minimization*, IEEE Transactions on
  Cybernetics 43 (2013), 1146–1151, for two labels and the 0–1 loss.
-/

@[expose] public section

namespace Cslib.MachineLearning.SymmetricLossLabelNoise

open Finset Real
open Cslib.MachineLearning.LogisticRegression

variable {X Y : Type*} [Fintype X] {K : ℕ}

/-- **Weighted risk of a predictor.** For $K$ labels, a finite set of inputs with real weights
$w(x, k)$ on the pairs of an input $x$ and its clean label $k$, a loss $L(\hat y, k)$ of a
prediction $\hat y$ for the label $k$ and a predictor $f$, the sum
$R(f) = \sum_{x, k} w(x, k) L(f(x), k)$. For weights $w \ge 0$ of total $1$ it is the expected loss,
the risk.

Source: in substance, the risk of A. Ghosh, H. Kumar and P. S. Sastry, *Robust loss functions under
label noise for deep neural networks*, Proceedings of the AAAI Conference on Artificial Intelligence
31 (2017). -/
def risk (L : Y → Fin K → ℝ) (w : X → Fin K → ℝ) (f : X → Y) : ℝ :=
  ∑ x, ∑ k, w x k * L (f x) k

/-- **Weighted risk of a predictor under uniform label noise.** For $K$ labels, a finite set of
inputs with real weights $w(x, k)$ on the pairs of an input $x$ and its clean label $k$, a loss
$L(\hat y, k)$ of a prediction $\hat y$ for the label $k$ and a predictor $f$, and a real number
$\eta$, the algebraic formula, for every $K$, $\eta$ and $w$,

$$R_\eta(f) = \sum_{x, k} w(x, k) [(1 - \eta) \ell_k + \tfrac{\eta}{K - 1} \sum_{j \ne k} \ell_j],$$

where $\ell_j = L(f(x), j)$ in the term of the input $x$. For $K \ge 2$ and $0 \le \eta \le 1$ it is
the weighted risk under uniform label noise of rate $\eta$: the label stays with probability
$1 - \eta$ and moves to each other label with probability $\eta/(K - 1)$.

Source: in substance, the noisy risk of A. Ghosh, H. Kumar and P. S. Sastry, *Robust loss functions
under label noise for deep neural networks*, Proceedings of the AAAI Conference on Artificial
Intelligence 31 (2017). -/
noncomputable def noisyRisk (η : ℝ) (L : Y → Fin K → ℝ) (w : X → Fin K → ℝ) (f : X → Y) : ℝ :=
  ∑ x, ∑ k, w x k * ((1 - η) * L (f x) k + η / (K - 1) * ∑ k' ∈ univ.erase k, L (f x) k')

/-- **For $K \ge 2$ labels and a loss whose sum over the labels is the same constant $C$, the noisy
risk formula is an affine function of the clean risk.** For $K \ge 2$ labels and a loss $L$ whose
sum over the labels is the same constant $C$ for every prediction, every real $\eta$, every finite
set of inputs with real weights $w(x, k)$ of total $W$ and every predictor $f$, the weighted risk
$R(f)$ and the noisy risk formula $R_\eta(f)$, which is the weighted risk under uniform label noise
of rate $\eta$ when $0 \le \eta \le 1$, satisfy

$$R_\eta(f) = \Big(1 - \frac{K \eta}{K - 1}\Big) R(f) + \frac{\eta C W}{K - 1}.$$

Source: in substance, the proof of Theorem 1 of A. Ghosh, H. Kumar and P. S. Sastry, *Robust loss
functions under label noise for deep neural networks*, Proceedings of the AAAI Conference on
Artificial Intelligence 31 (2017). -/
theorem noisyRisk_eq (hK : 2 ≤ K) {L : Y → Fin K → ℝ} {C : ℝ} (hL : ∀ y, ∑ k, L y k = C)
    (η : ℝ) (w : X → Fin K → ℝ) (f : X → Y) :
    noisyRisk η L w f =
      (1 - K * η / (K - 1)) * risk L w f + η * C * (∑ x, ∑ k, w x k) / (K - 1) := by
  have hK1 : (K : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hterm : ∀ x k, w x k * ((1 - η) * L (f x) k + η / (K - 1) *
      ∑ k' ∈ univ.erase k, L (f x) k') =
      (1 - K * η / (K - 1)) * (w x k * L (f x) k) + η * C * w x k / (K - 1) := by
    intro x k
    have hs : ∑ k' ∈ univ.erase k, L (f x) k' = C - L (f x) k := by
      rw [← hL (f x), ← Finset.add_sum_erase univ _ (Finset.mem_univ k)]
      ring
    rw [hs]
    field_simp
    ring
  simp only [noisyRisk, risk, hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]

/-- **For $K \ge 2$ labels and a loss whose sum over the labels is the same constant $C$, the
noisy risk formula keeps the order of the risks for $\eta < (K - 1)/K$, reverses it for $\eta > (K -
1)/K$ and is constant for $\eta = (K - 1)/K$.** For $K \ge 2$ labels and a loss $L$ whose sum over
the labels is the same constant $C$ for every prediction, every finite set of inputs with real
weights $w(x, k)$ of total $W$ and all predictors $f$ and $g$: if $\eta < (K - 1)/K$, then
$R_\eta(f) \le R_\eta(g)$ exactly when $R(f) \le R(g)$; if $\eta > (K - 1)/K$, then $R_\eta(f) \le
R_\eta(g)$ exactly when $R(g) \le R(f)$; and $R_{(K - 1)/K}(f) = C W/K$. Here $R$ is the weighted
risk and $R_\eta$ the noisy risk formula for a real $\eta$, which is the weighted risk under uniform
label noise of rate $\eta$ when $0 \le \eta \le 1$.

Source: in substance, Theorem 1 of A. Ghosh, H. Kumar and P. S. Sastry, *Robust loss functions under
label noise for deep neural networks*, Proceedings of the AAAI Conference on Artificial Intelligence
31 (2017). -/
theorem noisyRisk_le_iff (hK : 2 ≤ K) {L : Y → Fin K → ℝ} {C : ℝ} (hL : ∀ y, ∑ k, L y k = C)
    (w : X → Fin K → ℝ) (f g : X → Y) :
    (∀ η : ℝ, η < (K - 1) / K →
      (noisyRisk η L w f ≤ noisyRisk η L w g ↔ risk L w f ≤ risk L w g)) ∧
    (∀ η : ℝ, (K - 1) / K < η →
      (noisyRisk η L w f ≤ noisyRisk η L w g ↔ risk L w g ≤ risk L w f)) ∧
    noisyRisk ((K - 1) / K) L w f = C * (∑ x, ∑ k, w x k) / K := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  have hK1 : (0 : ℝ) < K - 1 := by linarith
  refine ⟨fun η hη => ?_, fun η hη => ?_, ?_⟩
  · have ha : 0 < 1 - K * η / (K - 1) := by
      rw [lt_div_iff₀ hK0] at hη
      rw [sub_pos, div_lt_one hK1]
      linarith
    rw [noisyRisk_eq hK hL, noisyRisk_eq hK hL, add_le_add_iff_right,
      mul_le_mul_iff_of_pos_left ha]
  · have ha : 1 - K * η / (K - 1) < 0 := by
      rw [div_lt_iff₀ hK0] at hη
      rw [sub_neg, one_lt_div hK1]
      linarith
    rw [noisyRisk_eq hK hL, noisyRisk_eq hK hL, add_le_add_iff_right,
      mul_le_mul_left_of_neg ha]
  · rw [noisyRisk_eq hK hL]
    field_simp
    ring

/-- **For $K \ge 2$ labels and a loss whose sum over the labels is the same constant $C$, the
noisy risk formula with $\eta < (K - 1)/K$ keeps the minimizers over every set of predictors.** For
$K \ge 2$ labels and a loss $L$ whose sum over the labels is the same constant $C$ for every
prediction, every real $\eta < (K - 1)/K$, every finite set of inputs with real weights and every
set $F$ of predictors, of any kind, a predictor $f$ has a noisy risk formula at most that of every
member of $F$ exactly when its weighted risk is at most that of every member of $F$. For $0 \le \eta
\le 1$ the formula is the weighted risk under uniform label noise of rate $\eta$. Membership of $f$
in $F$ is not required.

Source: in substance, Theorem 1 of A. Ghosh, H. Kumar and P. S. Sastry, *Robust loss functions under
label noise for deep neural networks*, Proceedings of the AAAI Conference on Artificial Intelligence
31 (2017). -/
theorem isMinOn_noisyRisk_iff (hK : 2 ≤ K) {L : Y → Fin K → ℝ} {C : ℝ}
    (hL : ∀ y, ∑ k, L y k = C) {η : ℝ} (hη : η < (K - 1) / K) (w : X → Fin K → ℝ)
    (F : Set (X → Y)) (f : X → Y) :
    IsMinOn (noisyRisk η L w) F f ↔ IsMinOn (risk L w) F f := by
  simp only [isMinOn_iff]
  exact forall₂_congr fun g _ => ((noisyRisk_le_iff hK hL w f g).1 η hη)

/-- **The absolute error between a probability vector and the label has the sum $2(K - 1)$ over the
labels.** For every natural number $K$ and every probability vector $p$ on $K$ labels, a point of
the standard simplex, $\sum_k \sum_j |p_j - [j = k]| = 2(K - 1)$, where $[j = k]$ is $1$ when
$j = k$ and $0$ otherwise.

Source: in substance, the mean absolute error of A. Ghosh, H. Kumar and P. S. Sastry, *Robust loss
functions under label noise for deep neural networks*, Proceedings of the AAAI Conference on
Artificial Intelligence 31 (2017). -/
theorem sum_absError (p : Convexity.StdSimplex ℝ (Fin K)) :
    ∑ k, ∑ j, |p.weights j - if j = k then 1 else 0| = 2 * (K - 1) := by
  have hsum : ∑ j, p.weights j = 1 := by
    have := p.total
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  have hnn : ∀ j, 0 ≤ p.weights j := fun j => p.nonneg j
  have hle : ∀ j, p.weights j ≤ 1 := fun j => hsum ▸
    Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ j)
  have hk : ∀ k, ∑ j, |p.weights j - if j = k then 1 else 0| = 2 * (1 - p.weights k) := by
    intro k
    rw [← Finset.add_sum_erase univ _ (Finset.mem_univ k)]
    have hrest : ∑ j ∈ univ.erase k, |p.weights j - if j = k then 1 else 0| =
        ∑ j ∈ univ.erase k, p.weights j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [ite_eq_right_iff.2 (fun h => absurd h (Finset.ne_of_mem_erase hj)), sub_zero,
        abs_of_nonneg (hnn j)]
    have hrest' : ∑ j ∈ univ.erase k, p.weights j = 1 - p.weights k := by
      rw [← hsum, ← Finset.add_sum_erase univ _ (Finset.mem_univ k)]
      ring
    rw [hrest, hrest']
    simp only [↓reduceIte]
    rw [abs_of_nonpos (by linarith [hle k])]
    ring
  simp only [hk, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- **The sum of the cross-entropy over the labels is at least $K \log K$, with equality exactly at
constant scores.** For every natural number $K$ and every vector of real scores $z$ on $K$ labels,
the sum over the labels $y$ of the cross-entropy $\log \sum_{y'} e^{z_{y'}} - z_y$ is at least
$K \log K$, with equality exactly when all scores are equal.

Source: in substance, the cross-entropy of A. Ghosh, H. Kumar and P. S. Sastry, *Robust loss
functions under label noise for deep neural networks*, Proceedings of the AAAI Conference on
Artificial Intelligence 31 (2017). -/
theorem le_sum_crossEntropy (z : Fin K → ℝ) :
    K * log K ≤ ∑ y, crossEntropy y z ∧
      (∑ y, crossEntropy y z = K * log K ↔ ∀ y y', z y = z y') := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  -- Gibbs' inequality for the uniform law against the softmax of the scores
  obtain ⟨hG, hGeq⟩ := Real.sum_mul_log_div_nonneg_eq_zero_iff (fun _ : Fin K => 1 / (K : ℝ))
    (softmax z) (fun _ => by positivity) (fun y => (softmax_pos z y).le)
    (fun y h => absurd h (softmax_pos z y).ne') (by simp [sum_softmax, hK0.ne'])
  have hsum : ∑ y, crossEntropy y z =
      K * (∑ y, 1 / (K : ℝ) * log (1 / K / softmax z y)) + K * log K := by
    simp only [crossEntropy_eq_neg_log_softmax]
    have : ∀ y, 1 / (K : ℝ) * log (1 / K / softmax z y) =
        1 / K * (-log K - log (softmax z y)) := fun y => by
      rw [log_div (by positivity) (softmax_pos z y).ne', one_div, log_inv]
    simp only [this, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_neg_distrib]
    field_simp
    ring
  rw [hsum]
  refine ⟨by nlinarith, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h0 : ∑ y, 1 / (K : ℝ) * log (1 / K / softmax z y) = 0 := by
      have : (K : ℝ) * ∑ y, 1 / (K : ℝ) * log (1 / K / softmax z y) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hK0.ne'
    have hq := hGeq.1 h0
    intro y y'
    have h2 : softmax z y = softmax z y' := (hq y).symm.trans (hq y')
    simp only [softmax] at h2
    have hS : (∑ j, exp (z j)) ≠ 0 :=
      (Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty).ne'
    exact exp_injective ((div_left_inj' hS).1 h2)
  · have hq : ∀ y, 1 / (K : ℝ) = softmax z y := by
      intro y
      simp only [softmax]
      rw [Finset.sum_congr rfl fun y' _ => by rw [h y' y], Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [hGeq.2 hq, mul_zero, zero_add]

end Cslib.MachineLearning.SymmetricLossLabelNoise
