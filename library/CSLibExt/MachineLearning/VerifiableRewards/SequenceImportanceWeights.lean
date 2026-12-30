/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.TokenLevelKL
public import CSLibExt.Privacy.RenyiDifferentialPrivacy
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import CSLibExt.MachineLearning.GraphicalModels.BayesianNetwork
import MathlibExt.Probability.FiniteProbability
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Second moment of a sequence importance weight, and the mass cut by truncating a ratio

An inference engine samples answers of $H$ tokens from an autoregressive law $\mu$, and the trainer
computes the probabilities of the same answers under an autoregressive law $\pi$: after every prefix
$h$ of $t$ tokens they give next-token laws $\mu_t(\cdot \mid h)$ and $\pi_t(\cdot \mid h)$ on a
finite set of tokens, and the trainer gives positive probability only to tokens to which the engine
gives positive probability. The sequence weight of an answer $y$ is $W(y) = \pi(y) / \mu(y)$, with
$x/0 = 0$. The token second moment after a prefix $h$ of $t$ tokens is the Rényi moment of order $2$
of the two next-token laws, $m_t(h) = \sum_v \pi_t(v \mid h)^2 / \mu_t(v \mid h)$, with $x/0 = 0$.

* `seqWeight`: the sequence weight, with $x/0 = 0$; the token second moment is the Rényi moment
  `renyiMomentReal` of order $2$ of the two next-token laws.
* `sum_mul_seqWeight`: when the trainer gives positive probability only to tokens to which the
  engine gives positive probability, $\mathbb{E}_\mu[W] = 1$ for answers of every length $H$.
* `sum_mul_seqWeight_sq_bounds`: under the same condition on the probabilities, for a nonempty
  token set and reals $0 \le a$ and $b$ with $a \le m_t(h) \le b$ for every position $t < H$ and
  every prefix $h$ of $t$ tokens, $a^H \le \mathbb{E}_\mu[W^2] \le b^H$.
* `sum_mul_seqWeight_sq_eq`: under the same condition on the probabilities, for a nonempty token set
  and a real $c \ge 0$ with $m_t(h) = 1 + c$ for every position $t < H$ and every prefix $h$ of $t$
  tokens, $\mathbb{E}_\mu[W^2] = (1 + c)^H$.
* `integral_excess_le`: for every square-integrable real function $r$ of mean $1$ under a
  probability law and every $C > 1$, truncating $r$ at $C$ removes the mean
  $\mathbb{E}[\max(r - C, 0)] \le (\mathbb{E}[r^2] - 1)/(4(C - 1))$.

**Reading.** When the engine and the trainer disagree by the same small amount after every prefix,
$m_t(h) = 1 + c$, the mean square of the sequence weight grows as $(1 + c)^H$: for $c = 10^{-3}$ and
$H = 4000$ tokens it lies between $54$ and $55$, while the weight has mean $1$. Truncating a token
weight of mean $1$ at $C = 2$ removes a mean of at most a quarter of the excess of its mean square
over $1$.

## References

* E. L. Ionides, *Truncated Importance Sampling*, Journal of Computational and Graphical Statistics,
  2008.
* F. Yao et al., blog post on the off-policy training caused by the mismatch between the inference
  engine and the trainer, 2025.
* I. Mironov, *Rényi Differential Privacy*, IEEE Computer Security Foundations Symposium (CSF),
  2017.
-/

@[expose] public section

open MeasureTheory Finset
open Cslib.MachineLearning.TokenLevelKL (seqLaw seqLaw_succ_snoc seqLaw_eq_zero_of_eq_zero)
open CSLibExt.Privacy.RenyiDifferentialPrivacy (renyiMomentReal)

namespace Cslib.MachineLearning.VerifiableRewards

variable {V : Type*}

/-- **The sequence importance weight.** For autoregressive laws $\pi$ and $\mu$, giving next-token
laws after every prefix, and an answer $y$ of $H$ tokens, the weight is $W(y) = \pi(y) / \mu(y)$,
the quotient of the probabilities of $y$ under the two laws, with Lean's convention $x/0 = 0$.

Source: in substance E. L. Ionides, *Truncated Importance Sampling*, Journal of Computational and
Graphical Statistics, 2008, for importance weights; the sequence weight of an engine and a trainer
in F. Yao et al., blog post on the off-policy training caused by the mismatch between the inference
engine and the trainer, 2025. -/
noncomputable def seqWeight (π μ : (t : ℕ) → (Fin t → V) → PMF V) (H : ℕ) (y : Fin H → V) : ℝ :=
  (seqLaw π H y).toReal / (seqLaw μ H y).toReal

-- The Rényi moment of order `2` of two laws on a finite set is `∑ v, P(v)² / Q(v)`.
private theorem renyiMomentReal_two [Fintype V] (P Q : PMF V) :
    renyiMomentReal P Q 2 = ∑ v, (P v).toReal ^ 2 / (Q v).toReal := by
  unfold renyiMomentReal
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]

-- Where the sampler gives mass `0` the trainer does too, so `μ W = π` and `μ W² = π² / μ`.
private theorem mul_seqWeight {π μ : (t : ℕ) → (Fin t → V) → PMF V}
    (hsupp : ∀ t h v, μ t h v = 0 → π t h v = 0) (H : ℕ) (y : Fin H → V) :
    (seqLaw μ H y).toReal * seqWeight π μ H y = (seqLaw π H y).toReal ∧
      (seqLaw μ H y).toReal * seqWeight π μ H y ^ 2 =
        (seqLaw π H y).toReal ^ 2 / (seqLaw μ H y).toReal := by
  by_cases h0 : seqLaw μ H y = 0
  · have hπ := seqLaw_eq_zero_of_eq_zero hsupp H y h0
    simp [seqWeight, h0, hπ]
  · have hpos : (seqLaw μ H y).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.2 ⟨h0, PMF.apply_ne_top _ _⟩
    unfold seqWeight
    constructor
    · field_simp
    · field_simp

/-- **When the trainer gives positive probability only to tokens to which the engine gives positive
probability, the sequence weight has mean $1$ under the engine.** For autoregressive laws $\pi$ and
$\mu$ on a finite set of tokens such that $\mu_t(v \mid h) = 0$ implies $\pi_t(v \mid h) = 0$ for
every position, prefix and token, and every $H$, $\sum_y \mu(y) W(y) = 1$, the sum running over the
answers of $H$ tokens.

Source: in substance a property of importance weights, as in E. L. Ionides, *Truncated Importance
Sampling*, Journal of Computational and Graphical Statistics, 2008; derived here for the sequence
weight. -/
theorem sum_mul_seqWeight [Fintype V] {π μ : (t : ℕ) → (Fin t → V) → PMF V}
    (hsupp : ∀ t h v, μ t h v = 0 → π t h v = 0) (H : ℕ) :
    ∑ y, (seqLaw μ H y).toReal * seqWeight π μ H y = 1 := by
  rw [Finset.sum_congr rfl fun y _ => (mul_seqWeight hsupp H y).1]
  exact MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one _

-- The second moment of the weight of `H + 1` tokens, as a sum over the first `H` tokens.
private theorem sum_sq_succ [Fintype V] (π μ : (t : ℕ) → (Fin t → V) → PMF V) (H : ℕ) :
    ∑ y, (seqLaw π (H + 1) y).toReal ^ 2 / (seqLaw μ (H + 1) y).toReal =
      ∑ h, (seqLaw π H h).toReal ^ 2 / (seqLaw μ H h).toReal *
        renyiMomentReal (π H h) (μ H h) 2 := by
  rw [GraphicalModels.sum_snoc]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [renyiMomentReal_two, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [seqLaw_succ_snoc, seqLaw_succ_snoc, ENNReal.toReal_mul, ENNReal.toReal_mul, mul_pow,
    div_mul_div_comm]

/-- **When the trainer gives positive probability only to tokens to which the engine gives positive
probability, the token set is nonempty and every token second moment at the positions $t < H$ lies
in $[a, b]$ with $a \ge 0$, the second moment of the sequence weight of $H$ tokens lies in
$[a^H, b^H]$.** Write $m_t(h) = \sum_v \pi_t(v \mid h)^2 / \mu_t(v \mid h)$, with $x/0 = 0$, the
Rényi moment of order $2$. For autoregressive laws $\pi$ and $\mu$ on a nonempty finite set of
tokens such that $\mu_t(v \mid h) = 0$ implies $\pi_t(v \mid h) = 0$ for every position, prefix and
token, reals $0 \le a$ and $b$, and $H$ such that $a \le m_t(h) \le b$ for every $t < H$ and every
prefix $h$ of $t$ tokens, $a^H \le \sum_y \mu(y) W(y)^2 \le b^H$.

Source: in substance, the upper bound $b^H$ is the adaptive composition of Rényi divergences at
order $2$, I. Mironov, *Rényi Differential Privacy*, IEEE Computer Security Foundations Symposium
(CSF), 2017, Proposition 1. Derived here: the lower bound $a^H$ and the statement for the sequence
weight. -/
theorem sum_mul_seqWeight_sq_bounds [Fintype V] [Nonempty V] {π μ : (t : ℕ) → (Fin t → V) → PMF V}
    (hsupp : ∀ t h v, μ t h v = 0 → π t h v = 0) {a b : ℝ} (ha : 0 ≤ a) (H : ℕ)
    (hlo : ∀ t < H, ∀ h, a ≤ renyiMomentReal (π t h) (μ t h) 2)
    (hhi : ∀ t < H, ∀ h, renyiMomentReal (π t h) (μ t h) 2 ≤ b) :
    a ^ H ≤ ∑ y, (seqLaw μ H y).toReal * seqWeight π μ H y ^ 2 ∧
      ∑ y, (seqLaw μ H y).toReal * seqWeight π μ H y ^ 2 ≤ b ^ H := by
  rw [Finset.sum_congr rfl fun y _ => (mul_seqWeight hsupp H y).2]
  induction H with
  | zero =>
    have h0 : ∀ (p : (t : ℕ) → (Fin t → V) → PMF V) (y : Fin 0 → V), seqLaw p 0 y = 1 :=
      fun p y => by rw [seqLaw, PMF.pure_apply, ite_eq_left (Subsingleton.elim _ _)]
    simp [h0]
  | succ H ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun t ht h => hlo t (by omega) h) (fun t ht h => hhi t (by omega) h)
    have hq : ∀ h : Fin H → V, 0 ≤ (seqLaw π H h).toReal ^ 2 / (seqLaw μ H h).toReal :=
      fun h => by positivity
    rw [sum_sq_succ]
    constructor
    · calc a ^ (H + 1) = a * a ^ H := by ring
        _ ≤ a * ∑ h, (seqLaw π H h).toReal ^ 2 / (seqLaw μ H h).toReal :=
          mul_le_mul_of_nonneg_left ih1 ha
        _ = ∑ h, (seqLaw π H h).toReal ^ 2 / (seqLaw μ H h).toReal * a := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun h _ => by ring
        _ ≤ _ := Finset.sum_le_sum fun h _ =>
          mul_le_mul_of_nonneg_left (hlo H (by omega) h) (hq h)
    · have hb : 0 ≤ b := by
        have hm := hhi H (by omega) fun _ => (inferInstance : Nonempty V).some
        rw [renyiMomentReal_two] at hm
        exact le_trans (Finset.sum_nonneg fun v _ => by positivity) hm
      calc _ ≤ ∑ h, (seqLaw π H h).toReal ^ 2 / (seqLaw μ H h).toReal * b :=
            Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hhi H (by omega) h) (hq h)
        _ = b * ∑ h, (seqLaw π H h).toReal ^ 2 / (seqLaw μ H h).toReal := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun h _ => by ring
        _ ≤ b * b ^ H := mul_le_mul_of_nonneg_left ih2 hb
        _ = b ^ (H + 1) := by ring

/-- **When the trainer gives positive probability only to tokens to which the engine gives positive
probability, the token set is nonempty and every token second moment at the positions $t < H$ is
$1 + c$ with $c \ge 0$, the second moment of the sequence weight of $H$ tokens is $(1 + c)^H$.**
Write $m_t(h) = \sum_v \pi_t(v \mid h)^2 / \mu_t(v \mid h)$, with $x/0 = 0$. For autoregressive laws
$\pi$ and $\mu$ on a nonempty finite set of tokens such that $\mu_t(v \mid h) = 0$ implies
$\pi_t(v \mid h) = 0$ for every position, prefix and token, a real $c \ge 0$, and $H$ such that
$m_t(h) = 1 + c$ for every $t < H$ and every prefix $h$ of $t$ tokens,
$\sum_y \mu(y) W(y)^2 = (1 + c)^H$.

Source: derived here, with its proof. -/
theorem sum_mul_seqWeight_sq_eq [Fintype V] [Nonempty V] {π μ : (t : ℕ) → (Fin t → V) → PMF V}
    (hsupp : ∀ t h v, μ t h v = 0 → π t h v = 0) {c : ℝ} (hc : 0 ≤ c) (H : ℕ)
    (hm : ∀ t < H, ∀ h, renyiMomentReal (π t h) (μ t h) 2 = 1 + c) :
    ∑ y, (seqLaw μ H y).toReal * seqWeight π μ H y ^ 2 = (1 + c) ^ H := by
  obtain ⟨h1, h2⟩ := sum_mul_seqWeight_sq_bounds hsupp (by linarith) H
    (fun t ht h => (hm t ht h).ge) (fun t ht h => (hm t ht h).le)
  exact le_antisymm h2 h1

/-- **For a square-integrable real function $r$ of mean $1$ under a probability law and $C > 1$,
truncating $r$ at $C$ removes a mean of at most $(\mathbb{E}[r^2] - 1)/(4(C - 1))$.** For a
probability law $P$, a real function $r$ with $\mathbb{E}_P[r^2] < \infty$ and
$\mathbb{E}_P[r] = 1$, and $C > 1$,
$\mathbb{E}_P[\max(r - C, 0)] \le (\mathbb{E}_P[r^2] - 1)/(4(C - 1))$. The function need not be
nonnegative.

Source: derived here, with its proof. Truncation of importance weights is the subject of E. L.
Ionides, *Truncated Importance Sampling*, Journal of Computational and Graphical Statistics, 2008;
truncation of the token weights of an engine and a trainer is proposed in F. Yao et al., blog post
on the off-policy training caused by the mismatch between the inference engine and the trainer,
2025. -/
theorem integral_excess_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r : Ω → ℝ} {C : ℝ} (hC : 1 < C) (hr : MemLp r 2 P)
    (hmean : ∫ ω, r ω ∂P = 1) :
    ∫ ω, max (r ω - C) 0 ∂P ≤ (∫ ω, r ω ^ 2 ∂P - 1) / (4 * (C - 1)) := by
  have hC' : 0 < 4 * (C - 1) := by linarith
  have hi1 : Integrable r P := hr.integrable one_le_two
  have hi2 : Integrable (fun ω => r ω ^ 2) P := hr.integrable_sq
  have hpt : ∀ ω, max (r ω - C) 0 ≤ (r ω - 1) ^ 2 / (4 * (C - 1)) := by
    intro ω
    rw [le_div_iff₀ hC']
    rcases le_total (r ω - C) 0 with h | h
    · rw [max_eq_right h, zero_mul]; positivity
    · rw [max_eq_left h]
      calc (r ω - C) * (4 * (C - 1)) = 4 * (r ω - C) * (C - 1) := by ring
        _ ≤ (r ω - C + (C - 1)) ^ 2 := four_mul_le_sq_add _ _
        _ = (r ω - 1) ^ 2 := by ring
  have hiL : Integrable (fun ω => max (r ω - C) 0) P :=
    (hi1.sub (integrable_const C)).sup (integrable_const 0)
  have hiR : Integrable (fun ω => (r ω - 1) ^ 2 / (4 * (C - 1))) P := by
    have : (fun ω => (r ω - 1) ^ 2 / (4 * (C - 1))) =
        fun ω => (r ω ^ 2 - 2 * r ω + 1) / (4 * (C - 1)) := funext fun ω => by ring
    rw [this]
    exact ((hi2.sub (hi1.const_mul 2)).add (integrable_const 1)).div_const _
  calc ∫ ω, max (r ω - C) 0 ∂P ≤ ∫ ω, (r ω - 1) ^ 2 / (4 * (C - 1)) ∂P :=
        integral_mono hiL hiR hpt
    _ = (∫ ω, r ω ^ 2 ∂P - 1) / (4 * (C - 1)) := by
      rw [integral_div]
      congr 1
      have : (fun ω => (r ω - 1) ^ 2) = fun ω => r ω ^ 2 - 2 * r ω + 1 := funext fun ω => by ring
      have i3 : Integrable (fun ω => r ω ^ 2 - 2 * r ω) P := hi2.sub (hi1.const_mul 2)
      have i4 : Integrable (fun ω => 2 * r ω) P := hi1.const_mul 2
      rw [this, integral_add i3 (integrable_const (1 : ℝ)), integral_sub hi2 i4,
        integral_const_mul, hmean]
      simp
      ring

end Cslib.MachineLearning.VerifiableRewards
