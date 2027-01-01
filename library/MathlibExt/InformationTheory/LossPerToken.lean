/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteDist
public import MathlibExt.Analysis.SpecialFunctions.LogSumExp
import Mathlib.Analysis.MeanInequalities
import MathlibExt.Analysis.SpecialFunctions.SoftmaxEntropy
import MathlibExt.InformationTheory.InformationMeasures
import MathlibExt.InformationTheory.FiniteEntropy

/-!
# The loss averaged over the tokens of each answer

A model is trained on answers of different lengths. For each answer one can add up the losses of
its tokens, or take their mean over the tokens of the answer, so that long answers do not count
more. Is the second only another scale, or does the model learn another law?

**Setting.** $Y$ is a finite set of answers, $p$ a law on $Y$ (the data), $\ell(y) > 0$ the length
of the answer $y$, and the model is any law $q$ on $Y$ with $q(y) > 0$ wherever $p(y) > 0$; for any
other law the loss is $+\infty$. The loss of the answer $y$ is $-\log q(y)$, the sum of the losses
of its tokens. With the sums the mean loss is $\sum_y p(y) (-\log q(y))$; with the mean over the
tokens of each answer it is $\sum_y p(y) (-\log q(y)) / \ell(y)$. Both are cases of the weighted
loss $\sum_y p(y) w(y) (-\log q(y))$ with weights $w(y) > 0$.

* `weightedLogLoss`: the weighted loss $\sum_y p(y) w(y) (-\log q(y))$.
* `tilt`: the function $p_w(y) = p(y) w(y)/\sum_{y'} p(y') w(y')$, read as $0$ when the sum is $0$;
  a law when $p \ge 0$, $\sum_y p(y) > 0$ and $w > 0$.
* `weightedLogLoss_spec`: for weights $w > 0$ and model laws $q$ with $q(y) > 0$ wherever
  $p(y) > 0$, the weighted loss has exactly one minimizer, $p_w$, and the excess loss of $q$ is
  $(\sum_y p(y) w(y)) \, \mathrm{KL}(p_w \Vert q)$.
* `divergence_tilt`: with $w = 1/\ell$, the learned law $\hat p$ satisfies
  $\mathrm{KL}(p \Vert \hat p) = \log S + \sum_y p(y) \log \ell(y) = \log (G / H) \ge 0$, with
  $S = \sum_y p(y)/\ell(y)$, $G$ the geometric and $H = 1/S$ the harmonic mean of the lengths, and
  $\hat p = p$ exactly when the lengths are constant on the answers with $p(y) > 0$.
* `tilt_inv_length`: $\hat p(y) = (p(y)/\ell(y))/S$; for two answers with the same data
  probability, twice the length gives half of the probability.
* `mean_length_tilt`: the mean length under $\hat p$ is the harmonic mean $H$, at most the
  arithmetic mean $\sum_y p(y) \ell(y)$, with equality exactly when the lengths are constant on the
  answers with $p(y) > 0$.
* `scoreUpdate`: the expected score-function update $\sum_y q(y) B(y) ([y = z] - q(z))$ in the
  logit $z$, for fixed numbers $B(y)$.
* `scoreUpdate_spec`: for a softmax policy, it is the derivative of $\sum_y q(y) B(y)$ in the logit
  $z$, equal to $q(z)(B(z) - \sum_y q(y) B(y))$, and positive exactly when $B(z)$ exceeds that mean.
* `empiricalLaw`: the empirical law $\#\{i : y_i = y\}/n$ for $n>0$, and the zero function for the
  empty batch.
* `batch_losses`: for a fixed batch with $n \ge 1$ answers and model laws $q$ with $q(y_i) > 0$ for
  every $i$, the summed loss divided by the number $N$ of tokens of the batch is $n/N$ times the
  loss on the empirical law, whose only minimizer is the empirical law, while the mean of the losses
  divided by the lengths is the weighted loss on the empirical law with $w = 1/\ell$.

**Reading.** Over laws $q$ positive on the support of $p$, dividing each answer's loss by its
positive length targets the law proportional to $p(y)/\ell(y)$. This changes the target exactly when
lengths vary on that support. Its mean length is the harmonic mean under $p$. The price in log-loss
is $\log (G/H)$, the logarithm of the ratio of the geometric to the harmonic mean of the lengths;
for two answers of data probability $1/2$ and lengths $1$ and $9$ the learned law is $(9/10, 1/10)$,
the mean length $9/5$ instead of $5$, and the price $\log (5/3)$. For a softmax policy with
probabilities $(2/5, 3/10, 3/10)$ and the fixed numbers $B = (3/5, -2/5, -2/5)$, for instance the
advantages of a right answer and two wrong ones, the expected update of the logits of both wrong
answers is $-3/25$, while with these numbers divided by the lengths $(5, 1, 10)$ that of the long
wrong answer is $+33/2500$.

**Not claimed:** models that cannot represent every law, what happens after a few steps only, and
that short answers are worse.

## References

* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University
  Press, 2025, Theorem 2.3 (information inequality) and Corollary 2.4 (not read; unverified).
* K. P. Murphy, *Probabilistic Machine Learning: An Introduction*, MIT Press, 2022, §5.1.6.1, eqs.
  (5.37)-(5.41) (not read; unverified).
* A. Agarwal, S. M. Kakade, J. D. Lee and G. Mahajan, *On the Theory of Policy Gradient Methods:
  Optimality, Approximation, and Distribution Shift*, Journal of Machine Learning Research 22(98),
  2021, equation (10) and Lemma 40 (equation (10) and Lemma C.1 in the arXiv version) (not read;
  unverified).
* G. Cui et al., *The Entropy Mechanism of Reinforcement Learning for Reasoning Language Models*,
  arXiv preprint, 2025, Appendix E.3, proof of Proposition 1 (not read; unverified).
* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, Cambridge University Press, 1934 (not
  read; unverified).
-/

@[expose] public section

namespace MathlibExt.InformationTheory.LossPerToken

open Finset Real MathlibExt.Probability.FiniteDist

variable {Y : Type*} [Fintype Y]

/-- **Weighted log-loss.** For a finite set $Y$ of answers and real functions $p$, $w$ and $q$ on
$Y$, the number $\sum_{y \in Y} p(y) w(y) (-\log q(y))$, with $\log 0 = 0$ and $\log x = \log |x|$
for $x < 0$. For a data law $p$, strictly positive weights $w$ and a model law $q$ positive wherever
$p$ is positive, this is the expected weighted log-loss. Otherwise the real formula need not
represent that loss.

Source: For unit weights and probability laws $p,q$ with $q$ positive on the support of $p$, this is
cross-entropy in nats; for the empirical law see K. P. Murphy, *Probabilistic Machine Learning: An
Introduction*, MIT Press, 2022, §5.1.6.1, eqs. (5.37)-(5.41) (not read; unverified). Introduced
here: notation for the weighted sum with real arguments. -/
noncomputable def weightedLogLoss (p w q : Y → ℝ) : ℝ :=
  ∑ y, p y * w y * -log (q y)

/-- **Normalization of the products $p(y)w(y)$.** For a finite set $Y$ and real functions $p$ and
$w$ on $Y$, the function $y \mapsto p(y) w(y) / \sum_{y'} p(y') w(y')$, taken to be $0$ when the sum
is $0$.

Source: introduced here. -/
noncomputable def tilt (p w : Y → ℝ) (y : Y) : ℝ :=
  p y * w y / ∑ y', p y' * w y'

-- A law with real masses as a probability mass function.
private noncomputable def toPMF {r : Y → ℝ} (hr : IsDist r) : PMF Y :=
  PMF.ofFintype (fun y => ENNReal.ofReal (r y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => hr.1 y, hr.2, ENNReal.ofReal_one])

-- The masses of the probability mass function of a law.
private theorem toReal_toPMF {r : Y → ℝ} (hr : IsDist r) (y : Y) : (toPMF hr y).toReal = r y := by
  simp [toPMF, ENNReal.toReal_ofReal (hr.1 y)]

-- The information inequality for laws with real masses, from the one for probability mass
-- functions.
private theorem divergence_nonneg_and_eq_zero_iff {r q : Y → ℝ} (hr : IsDist r) (hq : IsDist q)
    (hsupp : ∀ y, 0 < r y → 0 < q y) :
    0 ≤ ∑ y, r y * log (r y / q y) ∧ (∑ y, r y * log (r y / q y) = 0 ↔ r = q) := by
  let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass Y := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hpq : ∀ y, toPMF hq y = 0 → toPMF hr y = 0 := by
    intro y hy
    have h0 : q y ≤ 0 := by simpa [toPMF] using hy
    have hr0 : r y ≤ 0 := by
      by_contra h
      exact absurd (hsupp y (lt_of_not_ge h)) (not_lt.2 h0)
    simp [toPMF, ENNReal.ofReal_eq_zero.2 hr0]
  have hsum : ∑ y, (toPMF hr y).toReal * log ((toPMF hr y).toReal / (toPMF hq y).toReal) =
      ∑ y, r y * log (r y / q y) := by
    simp only [toReal_toPMF]
  have hreal := _root_.InformationTheory.toReal_klDiv_toMeasure hpq
  have hofReal := _root_.InformationTheory.klDiv_toMeasure_eq_ofReal_sum hpq
  rw [hsum] at hreal hofReal
  have hnn : 0 ≤ ∑ y, r y * log (r y / q y) := by rw [← hreal]; exact ENNReal.toReal_nonneg
  refine ⟨hnn, ?_⟩
  constructor
  · intro h0
    have hkl : _root_.InformationTheory.klDiv (toPMF hr).toMeasure (toPMF hq).toMeasure = 0 := by
      rw [hofReal, h0, ENNReal.ofReal_zero]
    have heq := (_root_.InformationTheory.klDiv_toMeasure_eq_zero_iff).1 hkl
    funext y
    rw [← toReal_toPMF hr y, ← toReal_toPMF hq y, heq]
  · rintro rfl
    simp

/-- **For a data law $p$ and weights $w > 0$, the weighted log-loss $\sum_y p(y) w(y) (-\log q(y))$
over the model laws $q$ with $q(y) > 0$ wherever $p(y) > 0$ has a unique minimizer, the law $p_w$
proportional to $p(y) w(y)$, and the excess loss of $q$ is $(\sum_y p(y) w(y)) \, \mathrm{KL}(p_w
\Vert q)$.** Let $Y$ be a finite set of answers, let $p \ge 0$ on $Y$ with $\sum_y p(y) > 0$, let
$w(y) > 0$ for every $y$, write $Z = \sum_y p(y) w(y)$, $p_w(y) = p(y) w(y) / Z$ and $L(q) = \sum_y
p(y) w(y) (-\log q(y))$, and consider laws $q$ on $Y$ (nonnegative, summing to $1$) with $q(y) > 0$
wherever $p(y) > 0$; for any other law the loss is $+\infty$. Then

1. $p_w$ is a law, and $p_w(y) > 0$ exactly when $p(y) > 0$;
2. for every such $q$, $L(q) - L(p_w) = Z \sum_y p_w(y) \log (p_w(y) / q(y))$;
3. $\sum_y p_w(y) \log (p_w(y) / q(y)) \ge 0$;
4. $L(q) = L(p_w)$ if and only if $q = p_w$.

Source: items 2 and 4 are, multiplied by $Z$, the identity $E_P[\log (1/Q)] - H(P) = D(P \Vert Q)$
with the unique minimizer $Q = P$ of Corollary 2.4 of Y. Polyanskiy and Y. Wu, *Information Theory:
From Coding to Learning*, Cambridge University Press, 2025 (not read; unverified), for the law
$p_w$; for empirical cross-entropy see also K. P. Murphy, *Probabilistic Machine Learning: An
Introduction*, MIT Press, 2022, §5.1.6.1, eqs. (5.37)-(5.41) (not read; unverified). Item 3 is the
information inequality: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*,
Cambridge University Press, 2025, Theorem 2.3 (not read; unverified). Derived here: item 1, and the
normalization for positive weights and nonnegative data of positive total mass, with their
proofs. -/
theorem weightedLogLoss_spec {p w : Y → ℝ} (hp : ∀ y, 0 ≤ p y) (hpos : 0 < ∑ y, p y)
    (hw : ∀ y, 0 < w y) :
    IsDist (tilt p w) ∧ (∀ y, 0 < tilt p w y ↔ 0 < p y) ∧
    ∀ q : Y → ℝ, IsDist q → (∀ y, 0 < p y → 0 < q y) →
      weightedLogLoss p w q - weightedLogLoss p w (tilt p w) =
        (∑ y, p y * w y) * ∑ y, tilt p w y * log (tilt p w y / q y) ∧
      0 ≤ ∑ y, tilt p w y * log (tilt p w y / q y) ∧
      (weightedLogLoss p w q = weightedLogLoss p w (tilt p w) ↔ q = tilt p w) := by
  obtain ⟨y₀, hy₀⟩ : ∃ y, 0 < p y := by
    by_contra h
    push Not at h
    exact absurd hpos (not_lt.2 (sum_nonpos fun y _ => h y))
  have hZ : 0 < ∑ y, p y * w y :=
    sum_pos' (fun y _ => mul_nonneg (hp y) (hw y).le) ⟨y₀, mem_univ _, mul_pos hy₀ (hw y₀)⟩
  have htpos : ∀ y, 0 < tilt p w y ↔ 0 < p y := fun y => by
    rw [tilt, div_pos_iff_of_pos_right hZ, mul_pos_iff_of_pos_right (hw y)]
  have hdist : IsDist (tilt p w) := by
    refine ⟨fun y => div_nonneg (mul_nonneg (hp y) (hw y).le) hZ.le, ?_⟩
    simp only [tilt, ← Finset.sum_div]
    exact div_self hZ.ne'
  refine ⟨hdist, htpos, fun q hq hsupp => ?_⟩
  have hsupp' : ∀ y, 0 < tilt p w y → 0 < q y := fun y h => hsupp y ((htpos y).1 h)
  obtain ⟨hnn, hiff⟩ := divergence_nonneg_and_eq_zero_iff hdist hq hsupp'
  have hexcess : weightedLogLoss p w q - weightedLogLoss p w (tilt p w) =
      (∑ y, p y * w y) * ∑ y, tilt p w y * log (tilt p w y / q y) := by
    rw [weightedLogLoss, weightedLogLoss, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rcases (hp y).eq_or_lt with h0 | hpy
    · simp [tilt, ← h0]
    · have ht := (htpos y).2 hpy
      have hqy := hsupp y hpy
      rw [log_div ht.ne' hqy.ne']
      have hmul : (∑ y, p y * w y) * tilt p w y = p y * w y := by
        rw [tilt]; field_simp
      calc p y * w y * -log (q y) - p y * w y * -log (tilt p w y)
          = p y * w y * (log (tilt p w y) - log (q y)) := by ring
        _ = (∑ y, p y * w y) * (tilt p w y * (log (tilt p w y) - log (q y))) := by
          rw [← mul_assoc, hmul]
  refine ⟨hexcess, hnn, ?_⟩
  constructor
  · intro h
    have h0 : (∑ y, p y * w y) * ∑ y, tilt p w y * log (tilt p w y / q y) = 0 := by
      rw [← hexcess, h, sub_self]
    exact (hiff.1 ((mul_eq_zero.1 h0).resolve_left hZ.ne')).symm
  · rintro rfl
    rfl

/-- **For real weights $p$ and positive lengths $\ell$, normalizing $p(y)/\ell(y)$ with division by
zero read as zero gives half the weight at twice the length for equal initial weights.** Let $Y$ be
a finite set of answers, let $p$ be a real function on $Y$, let $\ell(y) > 0$ for every $y$, and let
$\hat p(y) = p(y) \ell(y)^{-1} / \sum_{y'} p(y') \ell(y')^{-1}$, read as $0$ when the sum is $0$.
Then

1. $\hat p(y) = (p(y) / \ell(y)) / \sum_{y'} p(y') / \ell(y')$ for every $y$;
2. $\hat p(y) \ell(y) p(y') = \hat p(y') \ell(y') p(y)$ for all $y, y'$;
3. if $p(y') = p(y)$ and $\ell(y') = 2 \ell(y)$, then $\hat p(y') = \hat p(y) / 2$.

Source: derived here. -/
theorem tilt_inv_length {p ℓ : Y → ℝ} (hℓ : ∀ y, 0 < ℓ y) :
    (∀ y, tilt p (fun y => (ℓ y)⁻¹) y = p y / ℓ y / ∑ y', p y' / ℓ y') ∧
    (∀ y y', tilt p (fun y => (ℓ y)⁻¹) y * ℓ y * p y' =
      tilt p (fun y => (ℓ y)⁻¹) y' * ℓ y' * p y) ∧
    ∀ y y', p y' = p y → ℓ y' = 2 * ℓ y →
      tilt p (fun y => (ℓ y)⁻¹) y' = tilt p (fun y => (ℓ y)⁻¹) y / 2 := by
  have hform : ∀ y, tilt p (fun y => (ℓ y)⁻¹) y = p y / ℓ y / ∑ y', p y' / ℓ y' := fun y => by
    simp only [tilt, div_eq_mul_inv]
  refine ⟨hform, fun y y' => ?_, fun y y' hp hl => ?_⟩
  · rw [hform, hform]
    have h1 := (hℓ y).ne'
    have h2 := (hℓ y').ne'
    by_cases hS : ∑ y', p y' / ℓ y' = 0
    · simp [hS]
    · field_simp
  · rw [hform, hform, hp, hl]
    have h1 := (hℓ y).ne'
    by_cases hS : ∑ y', p y' / ℓ y' = 0
    · simp [hS]
    · field_simp

-- A law has an outcome of positive mass.
private theorem exists_pos_of_isDist {p : Y → ℝ} (hp : IsDist p) : ∃ y, 0 < p y := by
  by_contra h
  push Not at h
  have := sum_nonpos fun y (_ : y ∈ univ) => h y
  rw [hp.2] at this
  exact absurd this (by norm_num)

-- The normalizing sum of the data law divided by the lengths is positive.
private theorem sum_div_length_pos {p ℓ : Y → ℝ} (hp : IsDist p) (hℓ : ∀ y, 0 < ℓ y) :
    0 < ∑ y, p y / ℓ y := by
  obtain ⟨y₀, hy₀⟩ := exists_pos_of_isDist hp
  exact sum_pos' (fun y _ => div_nonneg (hp.1 y) (hℓ y).le) ⟨y₀, mem_univ _, div_pos hy₀ (hℓ y₀)⟩

-- The logarithm of the weighted geometric mean of the lengths.
private theorem log_prod_rpow {p ℓ : Y → ℝ} (hℓ : ∀ y, 0 < ℓ y) :
    log (∏ y, ℓ y ^ p y) = ∑ y, p y * log (ℓ y) := by
  rw [log_prod fun y _ => (rpow_pos_of_pos (hℓ y) _).ne']
  exact sum_congr rfl fun y _ => log_rpow (hℓ y) _

/-- **For a data law $p$ on a finite set of answers and lengths $\ell(y) > 0$, the law $\hat p$
proportional to $p(y) / \ell(y)$, which the mean over the tokens of each answer teaches, differs
from $p$ by the divergence $\mathrm{KL}(p \Vert \hat p) = \log (G / H) \ge 0$, the logarithm of the
ratio of the geometric to the harmonic mean of the lengths, which is $0$ if and only if the lengths
are constant on the data.** Let $Y$ be a finite set of answers, let $p$ be a law on $Y$ (the data),
let $\ell(y) > 0$ be the lengths, and let $\hat p$ be the law proportional to $p(y) / \ell(y)$, the
minimizer of the loss $\sum_y p(y) (-\log q(y)) / \ell(y)$ over the laws $q$ with $q(y) > 0$
wherever $p(y) > 0$. Write $S = \sum_y p(y) / \ell(y)$, so that $H = 1/S$ is the harmonic mean of
the lengths under $p$, $G = \prod_y \ell(y)^{p(y)}$ their geometric mean and $A = \sum_y p(y)
\ell(y)$ their arithmetic mean, and say that the lengths are constant on the data when $\ell(y) =
\ell(y')$ for all $y, y'$ with $p(y) > 0$ and $p(y') > 0$. Then

1. $\mathrm{KL}(p \Vert \hat p) = \sum_y p(y) \log (p(y) / \hat p(y)) = \log S +
   \sum_y p(y) \log \ell(y)$;
2. $\mathrm{KL}(p \Vert \hat p) = \log (G / H)$;
3. $\mathrm{KL}(p \Vert \hat p) \ge 0$;
4. $\mathrm{KL}(p \Vert \hat p) = 0$ if and only if the lengths are constant on the data;
5. $\hat p = p$ if and only if the lengths are constant on the data.

Source: derived here, except that item 3 is the information inequality for the laws $p$ and
$\hat p$, and the equivalence of $\mathrm{KL}(p \Vert \hat p) = 0$ with $p = \hat p$, used in items
4 and 5, its equality case: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*,
Cambridge University Press, 2025, Theorem 2.3 (information inequality) (not read; unverified). -/
theorem divergence_tilt {p ℓ : Y → ℝ} (hp : IsDist p) (hℓ : ∀ y, 0 < ℓ y) :
    ∑ y, p y * log (p y / tilt p (fun y => (ℓ y)⁻¹) y) =
      log (∑ y, p y / ℓ y) + ∑ y, p y * log (ℓ y) ∧
    ∑ y, p y * log (p y / tilt p (fun y => (ℓ y)⁻¹) y) =
      log ((∏ y, ℓ y ^ p y) / (∑ y, p y / ℓ y)⁻¹) ∧
    0 ≤ ∑ y, p y * log (p y / tilt p (fun y => (ℓ y)⁻¹) y) ∧
    (∑ y, p y * log (p y / tilt p (fun y => (ℓ y)⁻¹) y) = 0 ↔
      ∀ y y', 0 < p y → 0 < p y' → ℓ y = ℓ y') ∧
    (tilt p (fun y => (ℓ y)⁻¹) = p ↔ ∀ y y', 0 < p y → 0 < p y' → ℓ y = ℓ y') := by
  have hS := sum_div_length_pos hp hℓ
  have hform := (tilt_inv_length (p := p) hℓ).1
  obtain ⟨y₀, hy₀⟩ := exists_pos_of_isDist hp
  have hKL : ∑ y, p y * log (p y / tilt p (fun y => (ℓ y)⁻¹) y) =
      log (∑ y, p y / ℓ y) + ∑ y, p y * log (ℓ y) := by
    have hterm : ∀ y, p y * log (p y / tilt p (fun y => (ℓ y)⁻¹) y) =
        p y * log (ℓ y) + p y * log (∑ y, p y / ℓ y) := fun y => by
      rcases (hp.1 y).eq_or_lt with h0 | hpy
      · simp [← h0]
      · rw [hform]
        have h1 := (hℓ y).ne'
        have hratio : p y / (p y / ℓ y / ∑ y', p y' / ℓ y') = ℓ y * ∑ y', p y' / ℓ y' := by
          field_simp
        rw [hratio, log_mul h1 hS.ne', mul_add]
    simp only [hterm, sum_add_distrib, ← sum_mul, hp.2, one_mul]
    ring
  have hG := log_prod_rpow (p := p) hℓ
  have hdist := weightedLogLoss_spec hp.1 (by rw [hp.2]; exact one_pos)
    (fun y => inv_pos.2 (hℓ y))
  obtain ⟨hnn, hiff⟩ := divergence_nonneg_and_eq_zero_iff hp hdist.1
    fun y hy => (hdist.2.1 y).2 hy
  have hconst : tilt p (fun y => (ℓ y)⁻¹) = p ↔ ∀ y y', 0 < p y → 0 < p y' → ℓ y = ℓ y' := by
    constructor
    · intro h
      have hone : ∀ y, 0 < p y → ℓ y * ∑ y', p y' / ℓ y' = 1 := fun y hy => by
        have e := congrFun h y
        rw [hform] at e
        have h1 := (hℓ y).ne'
        field_simp at e
        nlinarith [e]
      intro y y' hy hy'
      have a := hone y hy
      have b := hone y' hy'
      have hab : ℓ y * ∑ y', p y' / ℓ y' = ℓ y' * ∑ y', p y' / ℓ y' := by rw [a, b]
      exact mul_right_cancel₀ hS.ne' hab
    · intro h
      have hSc : ∑ y, p y / ℓ y = (ℓ y₀)⁻¹ := by
        have : ∀ y, p y / ℓ y = p y / ℓ y₀ := fun y => by
          rcases (hp.1 y).eq_or_lt with h0 | hpy
          · simp [← h0]
          · rw [h y y₀ hpy hy₀]
        simp only [this, ← Finset.sum_div, hp.2, one_div]
      funext y
      rw [hform, hSc]
      rcases (hp.1 y).eq_or_lt with h0 | hpy
      · simp [← h0]
      · rw [h y y₀ hpy hy₀]
        have := (hℓ y₀).ne'
        field_simp
  refine ⟨hKL, ?_, hnn, ?_, hconst⟩
  · rw [log_div (prod_pos fun y _ => rpow_pos_of_pos (hℓ y) _).ne' (inv_pos.2 hS).ne', hG,
      log_inv, hKL]
    ring
  · rw [hiff, eq_comm, hconst]

/-- **For a data law $p$ on a finite set of answers and lengths $\ell(y) > 0$, the mean length under
the law proportional to $p(y) / \ell(y)$, which the mean over the tokens of each answer teaches, is
the harmonic mean $(\sum_y p(y) / \ell(y))^{-1}$ of the lengths under $p$, which is at most their
arithmetic mean $\sum_y p(y) \ell(y)$, with equality if and only if the lengths are constant on the
data.** Let $Y$ be a finite set of answers, let $p$ be a law on $Y$ (the data), let $\ell(y) > 0$ be
the lengths, and let $\hat p$ be the law proportional to $p(y) / \ell(y)$, the minimizer of the loss
$\sum_y p(y) (-\log q(y)) / \ell(y)$ over the laws $q$ with $q(y) > 0$ wherever $p(y) > 0$. Write
$S = \sum_y p(y) / \ell(y)$, so that $H = 1/S$ is the harmonic mean of the lengths under $p$, $G =
\prod_y \ell(y)^{p(y)}$ their geometric mean and $A = \sum_y p(y) \ell(y)$ their arithmetic mean,
and say that the lengths are constant on the data when $\ell(y) = \ell(y')$ for all $y, y'$ with
$p(y) > 0$ and $p(y') > 0$. Then

1. $\sum_y \hat p(y) \ell(y) = H$;
2. $H \le A$;
3. $H = A$ if and only if the lengths are constant on the data.

Source: items 2 and 3 are the weighted inequality of the harmonic and the arithmetic means and its
equality case: G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, Cambridge University
Press, 1934 (not read; unverified). Derived here: item 1 and the application of that inequality,
with their proofs. -/
theorem mean_length_tilt {p ℓ : Y → ℝ} (hp : IsDist p) (hℓ : ∀ y, 0 < ℓ y) :
    ∑ y, tilt p (fun y => (ℓ y)⁻¹) y * ℓ y = (∑ y, p y / ℓ y)⁻¹ ∧
    (∑ y, p y / ℓ y)⁻¹ ≤ ∑ y, p y * ℓ y ∧
    ((∑ y, p y / ℓ y)⁻¹ = ∑ y, p y * ℓ y ↔ ∀ y y', 0 < p y → 0 < p y' → ℓ y = ℓ y') := by
  have hS := sum_div_length_pos hp hℓ
  obtain ⟨hKL, -, hnn, -, hconst⟩ := divergence_tilt hp hℓ
  have hmean : ∑ y, tilt p (fun y => (ℓ y)⁻¹) y * ℓ y = (∑ y, p y / ℓ y)⁻¹ := by
    have h := fun y => ((tilt_inv_length (p := p) hℓ).1 y)
    simp only [h]
    have : ∀ y, p y / ℓ y / (∑ y', p y' / ℓ y') * ℓ y = p y / ∑ y', p y' / ℓ y' := fun y => by
      have := (hℓ y).ne'
      field_simp
    simp only [this, ← Finset.sum_div, hp.2, one_div]
  have hG := log_prod_rpow (p := p) hℓ
  have hGpos : 0 < ∏ y, ℓ y ^ p y := prod_pos fun y _ => rpow_pos_of_pos (hℓ y) _
  have hHG : (∑ y, p y / ℓ y)⁻¹ ≤ ∏ y, ℓ y ^ p y := by
    rw [← log_le_log_iff (inv_pos.2 hS) hGpos, log_inv, hG]
    linarith
  have hGA : ∏ y, ℓ y ^ p y ≤ ∑ y, p y * ℓ y :=
    geom_mean_le_arith_mean_weighted univ p ℓ (fun y _ => hp.1 y) hp.2 fun y _ => (hℓ y).le
  refine ⟨hmean, hHG.trans hGA, ⟨fun h y y' hy hy' => ?_, fun h => ?_⟩⟩
  · have hGeq : ∏ y, ℓ y ^ p y = ∑ y, p y * ℓ y := le_antisymm hGA (h ▸ hHG)
    exact (geom_mean_eq_arith_mean_weighted_iff_of_nonneg univ p ℓ (fun y _ => hp.1 y) hp.2
      fun y _ => (hℓ y).le).1 hGeq y (mem_univ _) hy.ne' y' (mem_univ _) hy'.ne'
  · rw [← hmean, hconst.2 h]

/-- **Expected score-function update in one logit.** For a finite set $Y$, real functions $q,B$ on
$Y$ and $z\in Y$, the number $\sum_y q(y)B(y)([y=z]-q(z))$, where $[y=z]$ is the equality indicator.
For a softmax law $q$ with logits $\theta$ this is coordinate $z$ of $\sum_y
q(y)B(y)\nabla_\theta\log q(y)$.

Source: for a softmax law and the reward $B$, this sum is written in G. Cui et al., *The Entropy
Mechanism of Reinforcement Learning for Reasoning Language Models*, arXiv preprint, 2025, Appendix
E.3, proof of Proposition 1 (not read; unverified); for one state and discount $0$ it is the score
form of the policy gradient of A. Agarwal, S. M. Kakade, J. D. Lee and G. Mahajan, *On the Theory of
Policy Gradient Methods: Optimality, Approximation, and Distribution Shift*, Journal of Machine
Learning Research 22(98), 2021, equation (10) and Lemma 40 (equation (10) and Lemma C.1 in the arXiv
version) (not read; unverified). Defined here for arbitrary real arguments. -/
noncomputable def scoreUpdate [DecidableEq Y] (q B : Y → ℝ) (z : Y) : ℝ :=
  ∑ y, q y * B y * ((if y = z then 1 else 0) - q z)

/-- **For a softmax law $q$ and fixed scores $B(y)$, the derivative of $\sum_y q(y)B(y)$ in logit
$z$ is $q(z)(B(z)-\sum_y q(y)B(y))$, positive exactly when $B(z)$ exceeds the mean.** Let $Y$ be a
nonempty finite set of answers, let $\theta \in \mathbb{R}^Y$ be logits and $q(y) = e^{\theta(y)} /
\sum_{y'} e^{\theta(y')}$ the softmax law, let $B(y)$ be fixed real numbers (for instance the
advantages $A(y)$ of the current policy, held fixed, or $A(y)/\ell(y)$ with lengths $\ell(y)$), let
$z \in Y$, and let $g(z) = \sum_y q(y) B(y) ([y = z] - q(z))$, where $[y = z]$ is $1$ when $y = z$
and $0$ otherwise. Then

1. $g(z)$ is the derivative at $t = 0$ of $t \mapsto \sum_y q_{\theta + t e_z}(y) B(y)$, where
   $e_z$ is the indicator of $z$ and $q_{\theta'}$ the softmax law of the logits $\theta'$;
2. $g(z) = q(z) (B(z) - \sum_y q(y) B(y))$;
3. $g(z) > 0$ if and only if $\sum_y q(y) B(y) < B(z)$.

Source: items 1 and 2, the coordinate $z$ of the gradient $q(y)(B(y) - \sum_{y'} q(y') B(y'))$ of
the expected reward of a softmax policy, are written in G. Cui et al., *The Entropy Mechanism of
Reinforcement Learning for Reasoning Language Models*, arXiv preprint, 2025, Appendix E.3, proof of
Proposition 1 (not read; unverified); the proof of item 1 here applies the theorem
`hasFDerivAt_dotProduct_softmax` for this gradient, which `entropy_softmax_policyGradient` states as
well. For one state and discount $0$, items 1 and 2 are also the policy gradient theorem for softmax
policies: A. Agarwal, S. M. Kakade, J. D. Lee and G. Mahajan, *On the Theory of Policy Gradient
Methods: Optimality, Approximation, and Distribution Shift*, Journal of Machine Learning Research
22(98), 2021, equation (10) and Lemma 40 (equation (10) and Lemma C.1 in the arXiv version) (not
read; unverified). Derived here: item 3, with its proof. -/
theorem scoreUpdate_spec [DecidableEq Y] [Nonempty Y] (θ B : Y → ℝ) (z : Y) :
    HasDerivAt (fun t : ℝ => ∑ y, softmax (θ + t • Pi.single z 1) y * B y)
      (scoreUpdate (softmax θ) B z) 0 ∧
    scoreUpdate (softmax θ) B z = softmax θ z * (B z - ∑ y, softmax θ y * B y) ∧
    (0 < scoreUpdate (softmax θ) B z ↔ ∑ y, softmax θ y * B y < B z) := by
  have hform : scoreUpdate (softmax θ) B z = softmax θ z * (B z - ∑ y, softmax θ y * B y) := by
    simp only [scoreUpdate, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq',
      mem_univ, ite_true, ← sum_mul]
    ring
  refine ⟨?_, hform, ?_⟩
  · have hl : HasDerivAt (fun t : ℝ => θ + t • Pi.single z (1 : ℝ)) (Pi.single z 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single z (1 : ℝ))).const_add θ
    have h := hasFDerivAt_dotProduct_softmax B (θ + (0 : ℝ) • Pi.single z (1 : ℝ))
    have h2 := h.comp_hasDerivAt (0 : ℝ) hl
    simp only [zero_smul, add_zero, dotL_apply, single_dotProduct, one_mul] at h2
    rw [hform]
    convert h2 using 1
    · funext t
      simp only [Function.comp, dotProduct, mul_comm]
    · simp only [dotProduct, mul_comm]
  · rw [hform, mul_pos_iff_of_pos_left (softmax_pos θ z), sub_pos]

/-- **Empirical frequencies of a batch, zero for an empty batch.** For a finite set $Y$ of answers
and a batch $y_1, \dots, y_n \in Y$, the function $y \mapsto \#\{i : y_i = y\} / n$, taken to be $0$
when $n = 0$.

Source: for a nonempty sample, the empirical law of K. P. Murphy, *Probabilistic Machine Learning:
An Introduction*, MIT Press, 2022, §5.1.6.1, eqs. (5.37)-(5.41) (not read; unverified), and the same
law as the probability mass function `empiricalPMF` of the module on empirical cross-entropy. The
zero function for the empty sample is a convention here. -/
noncomputable def empiricalLaw [DecidableEq Y] {n : ℕ} (s : Fin n → Y) (y : Y) : ℝ :=
  ((univ.filter fun i => s i = y).card : ℝ) / n

/-- **For a nonempty fixed batch of answers of positive lengths $\ell(y)$, dividing the summed
log-loss by total length preserves the unique minimizer over laws positive on every sampled answer:
the empirical law. Averaging individual length-normalized losses instead gives empirical weights
$1/\ell(y)$.** Let $Y$ be a finite set of answers, let $\ell(y) > 0$ be the lengths, let $y_1,
\dots, y_n \in Y$ be a fixed batch with $n \ge 1$, let $\hat p(y) = \#\{i : y_i = y\} / n$ be its
empirical law, write $N = \sum_i \ell(y_i)$ for its number of tokens and $L_w(q) = \sum_y \hat p(y)
w(y) (-\log q(y))$, and consider laws $q$ on $Y$ with $q(y_i) > 0$ for every $i$; for any other law
the loss is $+\infty$. Then

1. $\hat p$ is a law;
2. for every $q$, $\frac1N \sum_i (-\log q(y_i)) = \frac nN L_1(q)$, with $w \equiv 1$;
3. for every $q$, $\frac1n \sum_i (-\log q(y_i)) / \ell(y_i) = L_{1/\ell}(q)$;
4. for every such law $q$, $\frac1N \sum_i (-\log \hat p(y_i)) \le
   \frac1N \sum_i (-\log q(y_i))$, with equality if and only if $q = \hat p$.

Source: item 2 is, up to the factor $n/N$ and the base of the logarithm, the identity of the
cross-entropy of the empirical law with the average surprisal: K. P. Murphy, *Probabilistic Machine
Learning: An Introduction*, MIT Press, 2022, §5.1.6.1, eqs. (5.37)-(5.41) (not read; unverified);
item 4 is, for the empirical law, the identity and the unique minimizer of Corollary 2.4 of Y.
Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press,
2025 (not read; unverified). Derived here: items 1 and 3, with their proofs. -/
theorem batch_losses [DecidableEq Y] {n : ℕ} (hn : n ≠ 0) (s : Fin n → Y) {ℓ : Y → ℝ}
    (hℓ : ∀ y, 0 < ℓ y) :
    IsDist (empiricalLaw s) ∧
    (∀ q : Y → ℝ, (∑ i, -log (q (s i))) / ∑ i, ℓ (s i) =
      n / (∑ i, ℓ (s i)) * weightedLogLoss (empiricalLaw s) (fun _ => 1) q) ∧
    (∀ q : Y → ℝ, (∑ i, -log (q (s i)) / ℓ (s i)) / n =
      weightedLogLoss (empiricalLaw s) (fun y => (ℓ y)⁻¹) q) ∧
    ∀ q : Y → ℝ, IsDist q → (∀ i, 0 < q (s i)) →
      (∑ i, -log (empiricalLaw s (s i))) / ∑ i, ℓ (s i) ≤ (∑ i, -log (q (s i))) / ∑ i, ℓ (s i) ∧
      ((∑ i, -log (q (s i))) / ∑ i, ℓ (s i) = (∑ i, -log (empiricalLaw s (s i))) / ∑ i, ℓ (s i) ↔
        q = empiricalLaw s) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hfib : ∀ f : Y → ℝ, ∑ i, f (s i) = n * ∑ y, empiricalLaw s y * f y := fun f => by
    rw [← sum_fiberwise' univ s f, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_const, nsmul_eq_mul, empiricalLaw]
    field_simp
  have hone : ∑ y, empiricalLaw s y = 1 := by
    have h := hfib fun _ => 1
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    field_simp at h
    linarith
  have hdist : IsDist (empiricalLaw s) :=
    ⟨fun y => div_nonneg (Nat.cast_nonneg _) hn'.le, hone⟩
  have hN : 0 < ∑ i, ℓ (s i) := by
    have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    exact sum_pos (fun i _ => hℓ (s i)) univ_nonempty
  have hsum : ∀ q : Y → ℝ, (∑ i, -log (q (s i))) / ∑ i, ℓ (s i) =
      n / (∑ i, ℓ (s i)) * weightedLogLoss (empiricalLaw s) (fun _ => 1) q := fun q => by
    rw [hfib fun y => -log (q y), weightedLogLoss]
    simp only [mul_one]
    ring
  refine ⟨hdist, hsum, fun q => ?_, fun q hq hpos => ?_⟩
  · rw [hfib fun y => -log (q y) / ℓ y, weightedLogLoss]
    field_simp
  · have hsupp : ∀ y, 0 < empiricalLaw s y → 0 < q y := fun y hy => by
      have hc : 0 < (univ.filter fun i => s i = y).card := by
        by_contra h
        simp only [not_lt, Nat.le_zero, card_eq_zero] at h
        simp [empiricalLaw, h] at hy
      obtain ⟨i, hi⟩ := card_pos.1 hc
      rw [← (mem_filter.1 hi).2]
      exact hpos i
    obtain ⟨-, -, h⟩ := weightedLogLoss_spec hdist.1 (by rw [hone]; exact one_pos)
      (fun _ => one_pos)
    have htilt : tilt (empiricalLaw s) (fun _ => 1) = empiricalLaw s := funext fun y => by
      simp [tilt, hone]
    obtain ⟨hex, hnn, hiff⟩ := h q hq hsupp
    rw [htilt] at hex hiff
    have hfac : 0 < (n : ℝ) / ∑ i, ℓ (s i) := div_pos hn' hN
    rw [hsum q, hsum (empiricalLaw s)]
    refine ⟨?_, ?_⟩
    · have hZ : 0 ≤ (∑ y, empiricalLaw s y * 1) * ∑ y, tilt (empiricalLaw s) (fun _ => 1) y *
          log (tilt (empiricalLaw s) (fun _ => 1) y / q y) :=
        mul_nonneg (by simp [hone]) hnn
      rw [htilt] at hZ
      exact mul_le_mul_of_nonneg_left (by linarith) hfac.le
    · rw [mul_right_inj' hfac.ne']
      exact hiff

end MathlibExt.InformationTheory.LossPerToken
