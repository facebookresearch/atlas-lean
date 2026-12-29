/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.ObliviousAdversarialLossForm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import MathlibExt.Probability.EXP3
import CSLibExt.MachineLearning.Bandit.Exp3
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Small losses of the best arm give a small regret

In an adversarial bandit with $k \ge 2$ arms, the regret bound $\sqrt{2 T k \log k}$ of Exp3
after $T$ rounds (`regret_exp3Hedge_le`) does not depend on the losses, even when the best arm
hardly loses anything. Can the regret be small when the best arm has a small total loss?

**Setting.** A loss table $y_t(i) \in [0, 1]$, for the rounds $t < T$ and $k \ge 1$ arms, is fixed
in advance. Follow the regularized leader with the logarithmic barrier and a rate $\eta > 0$ plays
in round $t$ the law $p_t(i) = 1 / (\eta (\hat L_t(i) + \lambda_t))$, where $\hat L_t = \sum_{s < t}
\hat\ell_s$ sums the importance-weighted estimates $\hat\ell_s$ of the losses and $\lambda_t$ is the
unique number with $\hat L_t(i) + \lambda_t > 0$ for every arm and $\sum_i p_t(i) = 1$. The policy
sees only the loss of the arm that it plays and, for a given $\eta$, does not use $T$.

* `IsNormalizer`, `normalizer`: the normalizer $\lambda$.
* `barrierProb`: the law $p$ of the arms.
* `objective`: $\langle q, \hat L \rangle - \frac{1}{\eta} \sum_i \log q_i$.
* `barrierEst`: the importance-weighted estimates of the losses.
* `logBarrier`: the bandit policy.
* `barrierProb_spec`: for $k \ge 1$, $\eta > 0$ and all real estimates, the normalizer exists and
  is unique, and $p$ is the only minimizer of the objective over the positive points of the
  simplex.
* `expect_logBarrier`: the expectation of a function of the next arm under the policy.
* `expect_loss_le`: for $k \ge 1$, $\eta > 0$ and losses in $[0, 1]$, the regret against every
  arm is at most $(k - 1) \log T / \eta + 1 + (\eta / 2)\, \mathbb{E}[\sum_t y_t(A_t)]$.
* `lossRegret_le`: for $0 < \eta \le 1$, the regret is at most
  $\eta L^* + 2 (k - 1) \log T / \eta + 2$, with $L^*$ the least total loss of an arm; with
  $k \ge 2$, $T \ge 2$ and a bound $B \ge L^*$, $B > 0$, the rate
  $\min(1, \sqrt{2 (k - 1) \log T / B})$ gives at most
  $2 \sqrt{2 (k - 1) \log T \cdot B} + 4 (k - 1) \log T + 2$.

**Reading.** The regret against every arm is at most $(k - 1) \log T / \eta + 1$ plus
$\eta / 2$ times the expected loss of the learner, for every $\eta > 0$: a small loss of the
learner gives a small regret. With a known bound $B$ on the loss of the best arm, the regret is
at most of order $\sqrt{k B \log T}$ when $B$ is at least of order $k \log T$. Losses chosen after
seeing the arms played (adaptive adversaries) are not treated here.

## References

* D. J. Foster, Z. Li, T. Lykouris, K. Sridharan and É. Tardos, *Learning in games: robustness of
  fast convergence*, Advances in Neural Information Processing Systems 29 (NeurIPS 2016).
* C. Allenberg, P. Auer, L. Györfi and G. Ottucsák, *Hannan consistency in on-line learning in
  case of unbounded losses under partial monitoring*, Algorithmic Learning Theory (ALT 2006).
* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020),
  Chapter 28.
* P. Auer, N. Cesa-Bianchi, Y. Freund and R. E. Schapire, *The nonstochastic multiarmed bandit
  problem*, SIAM Journal on Computing 32 (2002).
* S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press (2004).
-/

@[expose] public section

open Finset
open Real (log)

namespace Cslib.MachineLearning.Bandit.Adversarial.LogBarrier

variable {k : ℕ}

/-- **The normalizer of the logarithmic barrier.** For a real rate $\eta$ and real estimates
$\hat L \in \mathbb{R}^k$, a real $\mu$ is a normalizer when $\hat L_i + \mu > 0$ for every arm $i$
and $\sum_i 1 / (\eta (\hat L_i + \mu)) = 1$.

Source: the normalization of the follow-the-regularized-leader step with the logarithmic barrier of
D. J. Foster, Z. Li, T. Lykouris, K. Sridharan and É. Tardos, *Learning in games: robustness of fast
convergence*, Advances in Neural Information Processing Systems 29 (NeurIPS 2016); written here as a
condition on a real number. -/
def IsNormalizer (η : ℝ) (L : Fin k → ℝ) (μ : ℝ) : Prop :=
  (∀ i, 0 < L i + μ) ∧ ∑ i, 1 / (η * (L i + μ)) = 1

open Classical in
/-- **The normalizer of the logarithmic barrier, chosen.** For a real rate $\eta$ and real
estimates $\hat L$, a normalizer $\mu$ (with $\hat L_i + \mu > 0$ and
$\sum_i 1 / (\eta (\hat L_i + \mu)) = 1$) when there is one, and $0$ otherwise.

Source: the normalization of the follow-the-regularized-leader step with the logarithmic barrier of
D. J. Foster, Z. Li, T. Lykouris, K. Sridharan and É. Tardos, *Learning in games: robustness of fast
convergence*, Advances in Neural Information Processing Systems 29 (NeurIPS 2016); written here with
a choice. -/
noncomputable def normalizer (η : ℝ) (L : Fin k → ℝ) : ℝ :=
  if h : ∃ μ, IsNormalizer η L μ then h.choose else 0

/-- **The law of the arms for the logarithmic barrier.** For a real rate $\eta$ and real estimates
$\hat L$, the arm $i$ has the weight $1 / (\eta (\hat L_i + \lambda))$, where $\lambda$ is the
chosen normalizer, with $1/0 = 0$.

Source: the law of follow the regularized leader with the logarithmic barrier of D. J. Foster,
Z. Li, T. Lykouris, K. Sridharan and É. Tardos, *Learning in games: robustness of fast convergence*,
Advances in Neural Information Processing Systems 29 (NeurIPS 2016); written here through its
normalizer. -/
noncomputable def barrierProb (η : ℝ) (L : Fin k → ℝ) (i : Fin k) : ℝ :=
  1 / (η * (L i + normalizer η L))

/-- **The objective of follow the regularized leader with the logarithmic barrier.** For a real rate
$\eta$, real estimates $\hat L$ and a point $q \in \mathbb{R}^k$, $$\langle q, \hat L \rangle -
\frac{1}{\eta} \sum_i \log q_i,$$ with $\log 0 = 0$ and $\log x = \log |x|$ for $x < 0$.

Source: the objective of follow the regularized leader, T. Lattimore and Cs. Szepesvári, *Bandit
Algorithms*, Cambridge University Press (2020), Chapter 28, with the logarithmic barrier of D. J.
Foster, Z. Li, T. Lykouris, K. Sridharan and É. Tardos, *Learning in games: robustness of fast
convergence*, Advances in Neural Information Processing Systems 29 (NeurIPS 2016); written here on
all of $\mathbb{R}^k$. -/
noncomputable def objective (η : ℝ) (L q : Fin k → ℝ) : ℝ :=
  ∑ i, q i * L i - (1 / η) * ∑ i, log (q i)

-- The dual value `k / η - μ + (1 / η) ∑ log (η (L i + μ))`.
private noncomputable def dual (η : ℝ) (L : Fin k → ℝ) (μ : ℝ) : ℝ :=
  k / η - μ + (1 / η) * ∑ i, log (η * (L i + μ))

-- The objective at a positive point of the simplex is the dual value plus a nonnegative gap.
private theorem objective_eq_dual {η : ℝ} (hη : 0 < η) (L : Fin k → ℝ) {μ : ℝ}
    (hμ : ∀ i, 0 < L i + μ) {q : Fin k → ℝ} (hq : ∀ i, 0 < q i) (hs : ∑ i, q i = 1) :
    objective η L q = dual η L μ +
      (1 / η) * ∑ i, (η * q i * (L i + μ) - 1 - log (η * q i * (L i + μ))) := by
  have hlog : ∀ i, log (η * q i * (L i + μ)) = log (q i) + log (η * (L i + μ)) := by
    intro i
    rw [show η * q i * (L i + μ) = q i * (η * (L i + μ)) by ring,
      Real.log_mul (hq i).ne' (mul_pos hη (hμ i)).ne']
  have e1 : ∑ i, η * q i * (L i + μ) = η * ∑ i, q i * L i + η * μ := by
    have : ∀ i, η * q i * (L i + μ) = η * (q i * L i) + η * μ * q i := fun i => by ring
    rw [sum_congr rfl fun i _ => this i, sum_add_distrib, ← mul_sum, ← mul_sum, hs, mul_one]
  have h2 : ∑ i, (η * q i * (L i + μ) - 1 - log (η * q i * (L i + μ))) =
      η * ∑ i, q i * L i + η * μ - k - ∑ i, log (q i) - ∑ i, log (η * (L i + μ)) := by
    simp only [hlog, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    rw [e1]
    ring
  rw [objective, dual, h2]
  field_simp
  ring

-- `x - 1 - log x ≥ 0`, with equality only at `1`.
private theorem log_gap_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ x - 1 - log x := by
  linarith [Real.log_le_sub_one_of_pos hx]

-- Weak duality: the dual value at any admissible point is at most the objective.
private theorem dual_le_objective {η : ℝ} (hη : 0 < η) (L : Fin k → ℝ) {μ : ℝ}
    (hμ : ∀ i, 0 < L i + μ) {q : Fin k → ℝ} (hq : ∀ i, 0 < q i) (hs : ∑ i, q i = 1) :
    dual η L μ ≤ objective η L q := by
  rw [objective_eq_dual hη L hμ hq hs]
  have : 0 ≤ ∑ i, (η * q i * (L i + μ) - 1 - log (η * q i * (L i + μ))) :=
    sum_nonneg fun i _ => log_gap_nonneg (mul_pos (mul_pos hη (hq i)) (hμ i))
  have : 0 ≤ (1 / η) * ∑ i, (η * q i * (L i + μ) - 1 - log (η * q i * (L i + μ))) := by positivity
  linarith

-- The sum `∑ 1 / (η (L i + μ))` is strictly decreasing on the admissible points.
private theorem sum_inv_lt_sum_inv [NeZero k] {η : ℝ} (hη : 0 < η) (L : Fin k → ℝ) {μ ν : ℝ}
    (hμ : ∀ i, 0 < L i + μ) (hμν : μ < ν) :
    ∑ i, 1 / (η * (L i + ν)) < ∑ i, 1 / (η * (L i + μ)) := by
  refine sum_lt_sum_of_nonempty univ_nonempty fun i _ => ?_
  exact one_div_lt_one_div_of_lt (mul_pos hη (hμ i)) (by nlinarith)

-- Existence of the normalizer, by the intermediate value theorem.
private theorem exists_isNormalizer [NeZero k] {η : ℝ} (hη : 0 < η) (L : Fin k → ℝ) :
    ∃ μ, IsNormalizer η L μ := by
  set m := univ.inf' univ_nonempty L
  obtain ⟨i₀, -, hi₀⟩ := exists_mem_eq_inf' (univ_nonempty (α := Fin k)) L
  have hm : ∀ i, m ≤ L i := fun i => inf'_le _ (mem_univ i)
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne k)
  set a := -m + 1 / η
  set b := -m + k / η
  have hpos : ∀ μ, a ≤ μ → ∀ i, 0 < L i + μ := by
    intro μ hμ i
    have := hm i
    have : 0 < 1 / η := by positivity
    linarith
  have hab : a ≤ b := by
    simp only [a, b]
    have : 1 / η ≤ k / η := div_le_div_of_nonneg_right hk hη.le
    linarith
  have hcont : ContinuousOn (fun μ => ∑ i, 1 / (η * (L i + μ))) (Set.Icc a b) := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    exact continuousOn_const.div (by fun_prop) fun μ hμ => (mul_pos hη (hpos μ hμ.1 i)).ne'
  have hfa : 1 ≤ ∑ i, 1 / (η * (L i + a)) := by
    have h0 : 1 / (η * (L i₀ + a)) = 1 := by
      rw [← hi₀]
      simp only [a]
      field_simp
      ring
    calc (1 : ℝ) = 1 / (η * (L i₀ + a)) := h0.symm
      _ ≤ ∑ i, 1 / (η * (L i + a)) :=
        single_le_sum (f := fun i => 1 / (η * (L i + a)))
          (fun i _ => (one_div_pos.2 (mul_pos hη (hpos a le_rfl i))).le) (mem_univ i₀)
  have hfb : ∑ i, 1 / (η * (L i + b)) ≤ 1 := by
    calc ∑ i, 1 / (η * (L i + b)) ≤ ∑ _i : Fin k, 1 / (k : ℝ) := by
          refine sum_le_sum fun i _ => ?_
          have h1 : (k : ℝ) ≤ η * (L i + b) := by
            have := hm i
            simp only [b]
            have : η * (L i - m) ≥ 0 := mul_nonneg hη.le (by linarith)
            have : η * (L i + (-m + k / η)) = η * (L i - m) + k := by field_simp; ring
            linarith
          exact one_div_le_one_div_of_le (by linarith) h1
      _ = 1 := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  obtain ⟨μ, hμ, hμ1⟩ := intermediate_value_Icc' hab hcont ⟨hfb, hfa⟩
  exact ⟨μ, hpos μ hμ.1, hμ1⟩

-- The normalizer is admissible.
private theorem isNormalizer_normalizer [NeZero k] {η : ℝ} (hη : 0 < η) (L : Fin k → ℝ) :
    IsNormalizer η L (normalizer η L) := by
  have h := exists_isNormalizer hη L
  rw [normalizer, dite_eq_left h]
  exact h.choose_spec

-- The objective at the barrier probabilities is the dual value at the normalizer.
private theorem objective_barrierProb [NeZero k] {η : ℝ} (hη : 0 < η) (L : Fin k → ℝ) :
    objective η L (barrierProb η L) = dual η L (normalizer η L) := by
  obtain ⟨hμ, hs⟩ := isNormalizer_normalizer hη L
  have hp : ∀ i, 0 < barrierProb η L i := fun i => one_div_pos.2 (mul_pos hη (hμ i))
  rw [objective_eq_dual hη L hμ hp hs]
  have : ∀ i, η * barrierProb η L i * (L i + normalizer η L) = 1 := by
    intro i
    simp only [barrierProb]
    have := (mul_pos hη (hμ i)).ne'
    have := (hμ i).ne'
    field_simp
  simp [this]

/-- **For at least one arm, a rate $\eta > 0$ and all real estimates, the normalizer exists and is
unique, the law of the arms is a positive probability law, and it is the only minimizer of the
objective over the positive points of the simplex.**

Let $k \ge 1$ arms, a real rate $\eta > 0$ and real estimates $\hat L \in \mathbb{R}^k$ be given.
The normalizer is the $\lambda$ with $\hat L_i + \lambda > 0$ for every arm $i$ and
$\sum_i 1 / (\eta (\hat L_i + \lambda)) = 1$, and the law of the arms is
$p_i = 1 / (\eta (\hat L_i + \lambda))$.

Let $k \ge 1$ and $\eta > 0$. Then for every $\hat L \in \mathbb{R}^k$:

1. exactly one normalizer exists, and the chosen normalizer is one;
2. $p_i > 0$ for every arm and $\sum_i p_i = 1$;
3. for every $q$ with $q_i > 0$ and $\sum_i q_i = 1$,
   $\langle p, \hat L \rangle - \frac{1}{\eta} \sum_i \log p_i \le
   \langle q, \hat L \rangle - \frac{1}{\eta} \sum_i \log q_i$, with equality if and only if
   $q = p$.

Source: the step of follow the regularized leader with the logarithmic barrier of D. J. Foster,
Z. Li, T. Lykouris, K. Sridharan and É. Tardos, *Learning in games: robustness of fast convergence*,
Advances in Neural Information Processing Systems 29 (NeurIPS 2016); the minimization is a case of
Lagrange duality, S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press
(2004). Derived here: the statement for all real estimates, with its proof. -/
theorem barrierProb_spec [NeZero k] {η : ℝ} (hη : 0 < η) (L : Fin k → ℝ) :
    (∃! μ, IsNormalizer η L μ) ∧ IsNormalizer η L (normalizer η L) ∧
    (∀ i, 0 < barrierProb η L i) ∧ ∑ i, barrierProb η L i = 1 ∧
    ∀ q : Fin k → ℝ, (∀ i, 0 < q i) → ∑ i, q i = 1 →
      objective η L (barrierProb η L) ≤ objective η L q ∧
      (objective η L q = objective η L (barrierProb η L) ↔ q = barrierProb η L) := by
  obtain ⟨hμ, hs⟩ := isNormalizer_normalizer hη L
  have hp : ∀ i, 0 < barrierProb η L i := fun i => one_div_pos.2 (mul_pos hη (hμ i))
  refine ⟨⟨normalizer η L, ⟨hμ, hs⟩, fun ν hν => ?_⟩, ⟨hμ, hs⟩, hp, hs, fun q hq hqs => ?_⟩
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := sum_inv_lt_sum_inv hη L hν.1 hlt
      rw [hν.2, hs] at this
      exact lt_irrefl _ this
    · have := sum_inv_lt_sum_inv hη L hμ hlt
      rw [hν.2, hs] at this
      exact lt_irrefl _ this
  have hobj := objective_eq_dual hη L hμ hq hqs
  rw [objective_barrierProb hη L]
  have hterm : ∀ i, 0 ≤ η * q i * (L i + normalizer η L) - 1 -
      log (η * q i * (L i + normalizer η L)) := fun i =>
    log_gap_nonneg (mul_pos (mul_pos hη (hq i)) (hμ i))
  have hsum := sum_nonneg fun i (_ : i ∈ univ) => hterm i
  have hη' : 0 < 1 / η := by positivity
  refine ⟨by nlinarith, ⟨fun heq => ?_, fun heq => by rw [heq, objective_barrierProb hη L]⟩⟩
  have hzero : ∑ i, (η * q i * (L i + normalizer η L) - 1 -
      log (η * q i * (L i + normalizer η L))) = 0 := by
    have : 1 / η * ∑ i, (η * q i * (L i + normalizer η L) - 1 -
        log (η * q i * (L i + normalizer η L))) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hη'.ne'
    · exact h
  funext i
  have hi := (sum_eq_zero_iff_of_nonneg fun i (_ : i ∈ univ) => hterm i).1 hzero i (mem_univ i)
  have hx : η * q i * (L i + normalizer η L) = 1 := by
    by_contra hne
    have := Real.log_lt_sub_one_of_pos (mul_pos (mul_pos hη (hq i)) (hμ i)) hne
    linarith
  simp only [barrierProb]
  have hne := (mul_pos hη (hμ i)).ne'
  rw [eq_div_iff hne]
  linarith

/-- **The importance-weighted estimates of the losses.** For a real rate $\eta$ and a history $(a_0,
\ell_0), \dots, (a_{t-1}, \ell_{t-1})$ of the arms played and the losses seen, the estimate starts
at $0$ and adds, after each round $s$, the loss $\ell_s / p_s(a_s)$ to the arm $a_s$, where $p_s$ is
the law of the logarithmic barrier for the estimates of the rounds before $s$, with $1/0 = 0$.

Source: the importance-weighted estimate of the losses of P. Auer, N. Cesa-Bianchi, Y. Freund and
R. E. Schapire, *The nonstochastic multiarmed bandit problem*, SIAM Journal on Computing 32 (2002);
written here for the law of the logarithmic barrier. -/
noncomputable def barrierEst (η : ℝ) : (t : ℕ) → (Fin t → Fin k × ℝ) → Fin k → ℝ
  | 0, _ => 0
  | t + 1, h => fun j ↦ barrierEst η t (Fin.init h) j +
      if j = (h (Fin.last t)).1 then
        (h (Fin.last t)).2 / barrierProb η (barrierEst η t (Fin.init h)) j
      else 0

/-- **The bandit policy of follow the regularized leader with the logarithmic barrier.** For
$k \ge 1$ arms and a real rate $\eta > 0$, at a history of $t$ rounds the policy draws the arm $i$
with the probability $1 / (\eta (\hat L_t(i) + \lambda_t))$, where $\hat L_t$ is the
importance-weighted estimate of the losses and $\lambda_t$ its normalizer. For $\eta \le 0$ it
plays the arm $0$.

Source: the bandit algorithm with the logarithmic barrier of D. J. Foster, Z. Li, T. Lykouris,
K. Sridharan and É. Tardos, *Learning in games: robustness of fast convergence*, Advances in Neural
Information Processing Systems 29 (NeurIPS 2016); written here as a policy in the sense of `Policy`.
-/
noncomputable def logBarrier [NeZero k] (η : ℝ) : Policy k := fun t h ↦
  if hη : 0 < η then
    PMF.ofFintype (fun j ↦ ENNReal.ofReal (barrierProb η (barrierEst η t h) j)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ ((barrierProb_spec hη _).2.2.1 j).le,
        (barrierProb_spec hη _).2.2.2.1, ENNReal.ofReal_one])
  else PMF.pure 0

/-! ### The potential along the rounds -/

-- The potential: the dual value at the normalizer.
private noncomputable def potential (η : ℝ) (L : Fin k → ℝ) : ℝ := dual η L (normalizer η L)

-- The dual value at an admissible point is at most the potential.
private theorem dual_le_potential [NeZero k] {η : ℝ} (hη : 0 < η) (L : Fin k → ℝ) {μ : ℝ}
    (hμ : ∀ i, 0 < L i + μ) : dual η L μ ≤ potential η L := by
  obtain ⟨_, hs⟩ := isNormalizer_normalizer hη L
  have hp : ∀ i, 0 < barrierProb η L i :=
    fun i => one_div_pos.2 (mul_pos hη ((isNormalizer_normalizer hη L).1 i))
  rw [potential, ← objective_barrierProb hη L]
  exact dual_le_objective hη L hμ hp hs

-- The potential at a positive point of the simplex is at most the objective.
private theorem potential_le_objective [NeZero k] {η : ℝ} (hη : 0 < η) (L : Fin k → ℝ)
    {q : Fin k → ℝ} (hq : ∀ i, 0 < q i) (hs : ∑ i, q i = 1) :
    potential η L ≤ objective η L q :=
  dual_le_objective hη L (isNormalizer_normalizer hη L).1 hq hs

-- The potential at `0` is at least `k log k / η`.
private theorem potential_zero_ge [NeZero k] {η : ℝ} (hη : 0 < η) :
    k * log k / η ≤ potential η (0 : Fin k → ℝ) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have h := dual_le_potential hη (0 : Fin k → ℝ) (μ := k / η) fun i => by
    simp only [Pi.zero_apply, zero_add]; positivity
  have e : dual η (0 : Fin k → ℝ) (k / η) = k * log k / η := by
    simp only [dual, Pi.zero_apply, zero_add, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hη.ne']
    ring
  linarith

-- One round: a nonnegative loss `ℓ` of the arm `a`, divided by its probability, raises the
-- potential by at least `ℓ - η ℓ² / 2`.
private theorem potential_step [NeZero k] {η : ℝ} (hη : 0 < η) (L : Fin k → ℝ) (a : Fin k)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    potential η L + (ℓ - η * ℓ ^ 2 / 2) ≤
      potential η (fun j => L j + if j = a then ℓ / barrierProb η L j else 0) := by
  obtain ⟨hμ, -⟩ := isNormalizer_normalizer hη L
  set μ := normalizer η L
  set L' : Fin k → ℝ := fun j => L j + if j = a then ℓ / barrierProb η L j else 0
  have hp : ∀ i, 0 < barrierProb η L i := fun i => one_div_pos.2 (mul_pos hη (hμ i))
  have hμ' : ∀ i, 0 < L' i + μ := by
    intro i
    have : 0 ≤ if i = a then ℓ / barrierProb η L i else 0 := by
      split_ifs
      · exact div_nonneg hℓ (hp i).le
      · exact le_rfl
    simp only [L']
    linarith [hμ i]
  have hlog : ∀ i, log (η * (L' i + μ)) =
      log (η * (L i + μ)) + if i = a then log (1 + η * ℓ) else 0 := by
    intro i
    simp only [L']
    split_ifs with h
    · have e : η * (L i + ℓ / barrierProb η L i + μ) = η * (L i + μ) * (1 + η * ℓ) := by
        simp only [barrierProb, μ]
        have := (mul_pos hη (hμ i)).ne'
        field_simp
        ring
      rw [e, Real.log_mul (mul_pos hη (hμ i)).ne' (by positivity)]
    · simp
  have hstep : dual η L' μ = potential η L + (1 / η) * log (1 + η * ℓ) := by
    simp only [dual, potential, hlog, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
    ring
  have h1 := dual_le_potential hη L' hμ'
  have h2 : η * ℓ - (η * ℓ) ^ 2 / 2 ≤ log (1 + η * ℓ) := by
    have hx := mul_nonneg hη.le hℓ
    refine le_trans ?_ (Real.le_log_one_add_of_nonneg hx)
    rw [le_div_iff₀ (by positivity)]
    nlinarith [pow_nonneg hx 3]
  have h3 : ℓ - η * ℓ ^ 2 / 2 ≤ (1 / η) * log (1 + η * ℓ) := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hη]
    nlinarith
  linarith

-- The estimates after one more round.
private theorem barrierEst_snoc (η : ℝ) {t : ℕ} (h : Fin t → Fin k × ℝ) (q : Fin k × ℝ) :
    barrierEst η (t + 1) (Fin.snoc h q) = fun j => barrierEst η t h j +
      if j = q.1 then q.2 / barrierProb η (barrierEst η t h) j else 0 := by
  simp only [barrierEst, Fin.init_snoc, Fin.snoc_last]

-- Along every arm sequence, the potential grows by at least the losses minus `η / 2` times their
-- squares.
private theorem potential_path_ge [NeZero k] {η : ℝ} (hη : 0 < η) :
    ∀ {n : ℕ} (y : Fin n → Fin k → ℝ), (∀ t i, 0 ≤ y t i) → ∀ a : Fin n → Fin k,
      k * log k / η + ∑ t, (y t (a t) - η * y t (a t) ^ 2 / 2) ≤
        potential η (barrierEst η n (history y a))
  | 0, y, _, a => by
    simp only [univ_eq_empty, sum_empty, add_zero]
    exact potential_zero_ge hη
  | n + 1, y, hy, a => by
    obtain ⟨b, i, rfl⟩ : ∃ b i, a = (Fin.snoc b i : Fin (n + 1) → Fin k) :=
      ⟨Fin.init a, a (Fin.last n), (Fin.snoc_init_self a).symm⟩
    rw [history_snoc, barrierEst_snoc, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have ih := potential_path_ge hη (Fin.init y) (fun t j => hy _ _) b
    have hst := potential_step hη (barrierEst η n (history (Fin.init y) b)) i (hy (Fin.last n) i)
    have e : ∀ t : Fin n, y (Fin.castSucc t) (b t) = Fin.init y t (b t) := fun t => rfl
    simp only [e]
    linarith

/-! ### Expectations -/

/-- **For a rate $\eta > 0$, the expectation of a function of the next arm under the policy is
its average with the law of the logarithmic barrier.**

For $k \ge 1$ arms, $\eta > 0$, a history $h$ of $t$ rounds and $f : \{0, \dots, k - 1\} \to
\mathbb{R}$, the expectation of $f$ under the law of the policy at $h$ is
$\sum_i p_i f(i)$, where $p$ is the law of the logarithmic barrier for the estimates of $h$.

Source: derived here, from the definition of the policy. -/
theorem expect_logBarrier [NeZero k] {η : ℝ} (hη : 0 < η) (t : ℕ) (h : Fin t → Fin k × ℝ)
    (f : Fin k → ℝ) :
    (logBarrier η t h).expect f = ∑ j, barrierProb η (barrierEst η t h) j * f j := by
  rw [PMF.expect_eq_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  have hp := (barrierProb_spec hη (barrierEst η t h)).2.2.1 j
  simp only [logBarrier, dite_eq_left hη]
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal hp.le]

-- Unbiasedness: the estimate of an arm has expectation its total loss.
private theorem expect_barrierEst [NeZero k] {η : ℝ} (hη : 0 < η) :
    ∀ {n : ℕ} (y : Fin n → Fin k → ℝ) (j : Fin k),
      (actionLaw (logBarrier η) y).expect (fun a ↦ barrierEst η n (history y a) j) =
        ∑ t, y t j
  | 0, y, j => by simp [barrierEst, PMF.expect_const]
  | n + 1, y, j => by
    rw [expect_actionLaw_succ]
    have inner : ∀ b : Fin n → Fin k,
        (logBarrier η n (history (Fin.init y) b)).expect
            (fun i ↦ barrierEst η (n + 1) (history y (Fin.snoc b i)) j) =
          barrierEst η n (history (Fin.init y) b) j + y (Fin.last n) j := by
      intro b
      rw [expect_logBarrier hη]
      simp only [history_snoc, barrierEst_snoc]
      have hp := (barrierProb_spec hη (barrierEst η n (history (Fin.init y) b))).2.2
      have e : ∀ i, (if j = (i, y (Fin.last n) i).1 then (i, y (Fin.last n) i).2 /
          barrierProb η (barrierEst η n (history (Fin.init y) b)) j else 0) =
          MathlibExt.Probability.EXP3.lossEst
            (barrierProb η (barrierEst η n (history (Fin.init y) b))) (y (Fin.last n)) i j := by
        intro i
        simp only [MathlibExt.Probability.EXP3.lossEst]
        by_cases h : j = i
        · subst h; simp
        · simp [h, Ne.symm h]
      simp only [e, mul_add, sum_add_distrib, ← sum_mul, hp.2.1, one_mul]
      rw [MathlibExt.Probability.EXP3.lossEst_expectation _ _ j (hp.1 j).ne']
    simp_rw [inner]
    rw [show (fun b : Fin n → Fin k => barrierEst η n (history (Fin.init y) b) j +
        y (Fin.last n) j) = (fun b => barrierEst η n (history (Fin.init y) b) j) +
          fun _ => y (Fin.last n) j from rfl, PMF.expect_add, PMF.expect_const,
      expect_barrierEst hη (Fin.init y) j, Fin.sum_univ_castSucc]
    rfl

-- The comparator `(1 - 1/T) e_j + 1/(k T)` costs at most `(k - 1) log T` in the barrier.
private theorem comparator_spec [NeZero k] {T : ℕ} (hT : 1 ≤ T) (j : Fin k) :
    let u : Fin k → ℝ := fun i => (if i = j then 1 - 1 / (T : ℝ) else 0) + 1 / (k * T)
    (∀ i, 0 < u i) ∧ ∑ i, u i = 1 ∧ -(∑ i, log (u i)) - k * log k ≤ (k - 1) * log T ∧
      ∀ L : Fin k → ℝ, (∀ i, 0 ≤ L i ∧ L i ≤ T) → ∑ i, u i * L i ≤ L j + 1 := by
  intro u
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne k)
  have hkT : 0 < (k : ℝ) * T := by positivity
  have h1T : 0 ≤ 1 - 1 / (T : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    exact hT1
  have hu : ∀ i, 0 < u i := by
    intro i
    simp only [u]
    have : 0 ≤ if i = j then 1 - 1 / (T : ℝ) else 0 := by split_ifs <;> linarith
    have : 0 < 1 / ((k : ℝ) * T) := by positivity
    linarith
  have hus : ∑ i, u i = 1 := by
    simp only [u, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  refine ⟨hu, hus, ?_, ?_⟩
  · -- the barrier of the comparator
    have hlog : ∀ i, log (u i) = log (k * u i) - log k := by
      intro i
      rw [Real.log_mul (by positivity) (hu i).ne']
      ring
    have hj : 0 ≤ log (k * u j) := by
      apply Real.log_nonneg
      simp only [u, ↓reduceIte]
      have e : (k : ℝ) * (1 - 1 / T + 1 / (k * T)) = 1 + (k - 1) * (1 - 1 / T) := by
        field_simp
        ring
      rw [e]
      nlinarith
    have hi : ∀ i ∈ univ.erase j, log (k * u i) = -log T := by
      intro i hi
      have hij : i ≠ j := ne_of_mem_erase hi
      simp only [u, hij, ↓reduceIte, zero_add]
      rw [show (k : ℝ) * (1 / (k * T)) = (T : ℝ)⁻¹ by field_simp, Real.log_inv]
    have hsum : ∑ i, log (k * u i) = log (k * u j) - (k - 1) * log T := by
      rw [← add_sum_erase _ _ (mem_univ j), sum_congr rfl hi, sum_const, card_erase_of_mem
        (mem_univ j), card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (NeZero.ne k))]
      push_cast
      ring
    simp only [hlog, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hsum]
    linarith
  · -- the losses of the comparator
    intro L hL
    have e : ∑ i, u i * L i = (1 - 1 / T) * L j + 1 / (k * T) * ∑ i, L i := by
      simp only [u, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ,
        ↓reduceIte, ← mul_sum]
    have hsumL : ∑ i, L i ≤ k * T := by
      calc ∑ i, L i ≤ ∑ _i : Fin k, (T : ℝ) := sum_le_sum fun i _ => (hL i).2
        _ = k * T := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : 1 / (k * T) * ∑ i, L i ≤ 1 := by
      rw [one_div_mul_eq_div, div_le_one hkT]
      exact hsumL
    have h2 : (1 - 1 / (T : ℝ)) * L j ≤ L j := by
      have := (hL j).1
      have : 0 ≤ 1 / (T : ℝ) * L j := by positivity
      nlinarith
    rw [e]
    linarith

/-- **For at least one arm, a rate $\eta > 0$ and losses in $[0, 1]$ fixed in advance, the regret
of the logarithmic barrier against every arm is at most $(k - 1) \log T / \eta + 1$ plus $\eta / 2$
times the expected loss of the learner.**

A loss table $y_t(i)$, for the rounds $t < T$ and the arms $i$ of a set of $k \ge 1$ arms, is
fixed in advance. In round $t$ the policy draws an arm $A_t$ with the law
$p_t(i) = 1 / (\eta (\hat L_t(i) + \lambda_t))$, where $\lambda_t$ is the normalizer of the
estimates $\hat L_t = \sum_{s < t} \hat\ell_s$, and it sees only the loss $y_t(A_t)$; the estimate
$\hat\ell_t(i)$ is $y_t(A_t) / p_t(A_t)$ for $i = A_t$ and $0$ otherwise. For a given
$\eta$ the policy does not use $T$.

Let $k \ge 1$, $\eta > 0$ and $0 \le y_t(i) \le 1$ for every round and arm. Then for every arm $j$,
$$\mathbb{E}\Bigl[\sum_{t < T} y_t(A_t)\Bigr] - \sum_{t < T} y_t(j) \le
\frac{(k - 1) \log T}{\eta} + 1 + \frac{\eta}{2}\, \mathbb{E}\Bigl[\sum_{t < T} y_t(A_t)^2\Bigr],$$
and the same holds with $\mathbb{E}[\sum_t y_t(A_t)]$ in place of
$\mathbb{E}[\sum_t y_t(A_t)^2]$. For $T = 0$ and $T = 1$, $\log T = 0$.

Source: in substance, bounds of this kind are in D. J. Foster, Z. Li, T. Lykouris, K. Sridharan and
É. Tardos, *Learning in games: robustness of fast convergence*, Advances in Neural Information
Processing Systems 29 (NeurIPS 2016), after the bounds in terms of the loss of the best arm of
C. Allenberg, P. Auer, L. Györfi and G. Ottucsák, *Hannan consistency in on-line learning in case of
unbounded losses under partial monitoring*, Algorithmic Learning Theory (ALT 2006); the analysis is
that of follow the regularized leader, T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*,
Cambridge University Press (2020), Chapter 28. Derived here: the constants. -/
theorem expect_loss_le [NeZero k] {η : ℝ} (hη : 0 < η) {T : ℕ} {y : Fin T → Fin k → ℝ}
    (hy : ∀ t i, 0 ≤ y t i ∧ y t i ≤ 1) (j : Fin k) :
    (actionLaw (logBarrier η) y).expect (fun a ↦ ∑ t, y t (a t)) - ∑ t, y t j ≤
        (k - 1) * log T / η + 1 +
          η / 2 * (actionLaw (logBarrier η) y).expect (fun a ↦ ∑ t, y t (a t) ^ 2) ∧
    (actionLaw (logBarrier η) y).expect (fun a ↦ ∑ t, y t (a t)) - ∑ t, y t j ≤
        (k - 1) * log T / η + 1 +
          η / 2 * (actionLaw (logBarrier η) y).expect (fun a ↦ ∑ t, y t (a t)) := by
  set P := actionLaw (logBarrier η) y
  have hsq : P.expect (fun a ↦ ∑ t, y t (a t) ^ 2) ≤ P.expect (fun a ↦ ∑ t, y t (a t)) :=
    PMF.expect_le_expect fun a => sum_le_sum fun t _ => by
      have := hy t (a t)
      nlinarith
  suffices h : P.expect (fun a ↦ ∑ t, y t (a t)) - ∑ t, y t j ≤
      (k - 1) * log T / η + 1 + η / 2 * P.expect (fun a ↦ ∑ t, y t (a t) ^ 2) by
    refine ⟨h, h.trans ?_⟩
    have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ η / 2)
    linarith
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [PMF.expect_const]
  obtain ⟨hu, hus, hlogu, hcomp⟩ := comparator_spec hT j
  set u : Fin k → ℝ := fun i => (if i = j then 1 - 1 / (T : ℝ) else 0) + 1 / (k * T)
  -- along every arm sequence
  have hpath : ∀ a : Fin T → Fin k, ∑ t, y t (a t) - ∑ i, u i * barrierEst η T (history y a) i ≤
      (k - 1) * log T / η + η / 2 * ∑ t, y t (a t) ^ 2 := by
    intro a
    have h1 := potential_path_ge hη y (fun t i => (hy t i).1) a
    have h2 := potential_le_objective hη (barrierEst η T (history y a)) hu hus
    simp only [objective] at h2
    have hsum : ∑ t, (y t (a t) - η * y t (a t) ^ 2 / 2) =
        ∑ t, y t (a t) - η / 2 * ∑ t, y t (a t) ^ 2 := by
      rw [sum_sub_distrib, mul_sum]
      congr 1
      exact sum_congr rfl fun t _ => by ring
    rw [hsum] at h1
    have h3 : 1 / η * (-(∑ i, log (u i)) - k * log k) ≤ 1 / η * ((k - 1) * log T) :=
      mul_le_mul_of_nonneg_left hlogu (by positivity)
    have e1 : (k : ℝ) * log k / η = 1 / η * (k * log k) := by ring
    have e2 : ((k : ℝ) - 1) * log T / η = 1 / η * ((k - 1) * log T) := by ring
    rw [e2]
    rw [e1] at h1
    have e3 : (∑ i, u i * barrierEst η T (history y a) i) =
        ∑ i, u i * barrierEst η T (history y a) i := rfl
    nlinarith
  -- in expectation
  have hEu : P.expect (fun a ↦ ∑ i, u i * barrierEst η T (history y a) i) =
      ∑ i, u i * ∑ t, y t i := by
    rw [PMF.expect_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [PMF.expect_const_mul, expect_barrierEst hη]
  have hL := hcomp (fun i => ∑ t, y t i) fun i => ⟨sum_nonneg fun t _ => (hy t i).1, by
    calc ∑ t, y t i ≤ ∑ _t : Fin T, (1 : ℝ) := sum_le_sum fun t _ => (hy t i).2
      _ = T := by simp⟩
  have hmono := PMF.expect_le_expect (p := P) hpath
  have hl : P.expect (fun a ↦ ∑ t, y t (a t) - ∑ i, u i * barrierEst η T (history y a) i) =
      P.expect (fun a ↦ ∑ t, y t (a t)) - ∑ i, u i * ∑ t, y t i := by
    rw [← hEu, show (fun a ↦ ∑ t, y t (a t) - ∑ i, u i * barrierEst η T (history y a) i) =
      (fun a ↦ ∑ t, y t (a t)) + fun a ↦ (-1) * ∑ i, u i * barrierEst η T (history y a) i by
        funext a; simp only [Pi.add_apply]; ring, PMF.expect_add, PMF.expect_const_mul]
    ring
  have hr : P.expect (fun a ↦ (k - 1) * log T / η + η / 2 * ∑ t, y t (a t) ^ 2) =
      (k - 1) * log T / η + η / 2 * P.expect (fun a ↦ ∑ t, y t (a t) ^ 2) := by
    rw [show (fun a : Fin T → Fin k ↦ ((k : ℝ) - 1) * log T / η + η / 2 * ∑ t, y t (a t) ^ 2) =
      (fun _ ↦ ((k : ℝ) - 1) * log T / η) + fun a : Fin T → Fin k ↦ η / 2 * ∑ t, y t (a t) ^ 2
      from rfl, PMF.expect_add, PMF.expect_const, PMF.expect_const_mul]
  rw [hl, hr] at hmono
  linarith

/-- **For at least one arm and losses in $[0, 1]$ fixed in advance, the regret of the logarithmic
barrier with a rate $0 < \eta \le 1$ is at most $\eta L^* + 2 (k - 1) \log T / \eta + 2$; with at
least two arms, $T \ge 2$ rounds and any $B > 0$ with $L^* \le B$, the rate
$\eta = \min(1, \sqrt{2 (k - 1) \log T / B})$ gives at most
$2 \sqrt{2 (k - 1) \log T \cdot B} + 4 (k - 1) \log T + 2$, where $L^*$ is the least total loss of
an arm.**

A loss table $y_t(i)$, for the rounds $t < T$ and the arms $i$ of a set of $k \ge 1$ arms, is
fixed in advance. In round $t$ the policy draws an arm $A_t$ with the law
$p_t(i) = 1 / (\eta (\hat L_t(i) + \lambda_t))$, where $\lambda_t$ is the normalizer of the
estimates $\hat L_t = \sum_{s < t} \hat\ell_s$, and it sees only the loss $y_t(A_t)$; the estimate
$\hat\ell_t(i)$ is $y_t(A_t) / p_t(A_t)$ for $i = A_t$ and $0$ otherwise. For a given
$\eta$ the policy does not use $T$.
The regret is $\mathbb{E}[\sum_t y_t(A_t)] - L^*$, with $L^* = \min_i \sum_{t < T} y_t(i)$.

Let $k \ge 1$ and $0 \le y_t(i) \le 1$. Then:

1. for every $0 < \eta \le 1$, the regret is at most $\eta L^* + 2 (k - 1) \log T / \eta + 2$;
2. if $k \ge 2$, $T \ge 2$, $B > 0$ and $L^* \le B$, then with
   $\eta = \min(1, \sqrt{2 (k - 1) \log T / B})$ the regret is at most
   $2 \sqrt{2 (k - 1) \log T \cdot B} + 4 (k - 1) \log T + 2$.

The rate of item 2 uses the number of rounds $T$ and the bound $B$ on the loss of the best arm,
which must be known in advance.

Source: in substance, regret bounds of the order $\sqrt{k L^* \log T}$ are in D. J. Foster, Z. Li,
T. Lykouris, K. Sridharan and É. Tardos, *Learning in games: robustness of fast convergence*,
Advances in Neural Information Processing Systems 29 (NeurIPS 2016), after the bounds in terms of
the loss of the best arm of C. Allenberg, P. Auer, L. Györfi and G. Ottucsák, *Hannan consistency in
on-line learning in case of unbounded losses under partial monitoring*, Algorithmic Learning Theory
(ALT 2006). Derived here: the constants. -/
theorem lossRegret_le [NeZero k] {T : ℕ} {y : Fin T → Fin k → ℝ}
    (hy : ∀ t i, 0 ≤ y t i ∧ y t i ≤ 1) :
    (∀ η, 0 < η → η ≤ 1 → lossRegret (logBarrier η) y ≤
      η * univ.inf' univ_nonempty (fun i ↦ ∑ t, y t i) + 2 * (k - 1) * log T / η + 2) ∧
    (∀ B : ℝ, 2 ≤ k → 2 ≤ T → 0 < B → univ.inf' univ_nonempty (fun i ↦ ∑ t, y t i) ≤ B →
      lossRegret (logBarrier (min 1 √(2 * (k - 1) * log T / B))) y ≤
        2 * √(2 * (k - 1) * log T * B) + 4 * (k - 1) * log T + 2) := by
  set m := univ.inf' univ_nonempty (fun i ↦ ∑ t, y t i)
  obtain ⟨j, -, hj⟩ := exists_mem_eq_inf' (univ_nonempty (α := Fin k)) (fun i ↦ ∑ t, y t i)
  have hm0 : 0 ≤ m := by
    rw [show m = ∑ t, y t j from hj]
    exact sum_nonneg fun t _ => (hy t j).1
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne k)
  have hlogT : 0 ≤ log (T : ℝ) := Real.log_natCast_nonneg T
  have ha : 0 ≤ ((k : ℝ) - 1) * log T := mul_nonneg (by linarith) hlogT
  have item1 : ∀ η, 0 < η → η ≤ 1 → lossRegret (logBarrier η) y ≤
      η * m + 2 * (k - 1) * log T / η + 2 := by
    intro η hη hη1
    have h := (expect_loss_le hη hy j).2
    rw [← hj] at h
    have hR : lossRegret (logBarrier η) y =
        (actionLaw (logBarrier η) y).expect (fun a ↦ ∑ t, y t (a t)) - m := rfl
    rw [hR]
    set E := (actionLaw (logBarrier η) y).expect (fun a ↦ ∑ t, y t (a t))
    have hc : 0 ≤ ((k : ℝ) - 1) * log T / η := div_nonneg ha hη.le
    have e : 2 * ((k : ℝ) - 1) * log T / η = 2 * (((k : ℝ) - 1) * log T / η) := by ring
    rw [e]
    by_cases hR0 : 0 ≤ E - m
    · nlinarith
    · nlinarith
  refine ⟨item1, fun B hk2 hT2 hB hmB => ?_⟩
  set a := ((k : ℝ) - 1) * log T
  have hk2' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hT2' : (2 : ℝ) ≤ T := by exact_mod_cast hT2
  have hapos : 0 < a := mul_pos (by linarith) (Real.log_pos (by linarith))
  have e1 : 2 * ((k : ℝ) - 1) * log T = 2 * a := by simp only [a]; ring
  have e2 : 4 * ((k : ℝ) - 1) * log T = 4 * a := by simp only [a]; ring
  rw [e1, e2]
  set s := √(2 * a / B)
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s ^ 2 = 2 * a / B := Real.sq_sqrt (by positivity)
  have hη : 0 < min 1 s := lt_min one_pos hs0
  have h := item1 (min 1 s) hη (min_le_left _ _)
  rw [e1] at h
  have hmη : min 1 s * m ≤ min 1 s * B := mul_le_mul_of_nonneg_left hmB hη.le
  have hsq0 : 0 ≤ √(2 * a * B) := Real.sqrt_nonneg _
  rcases le_total s 1 with hs1 | hs1
  · rw [min_eq_right hs1] at h hmη ⊢
    have hsB : s * B = √(2 * a * B) := by
      rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
      have : s * B * (s * B) = s ^ 2 * B ^ 2 := by ring
      rw [this, hs2]
      field_simp
    have h2a : 2 * a / s = s * B := by
      have : 2 * a = s ^ 2 * B := by rw [hs2]; field_simp
      rw [this]
      field_simp
    rw [h2a] at h
    linarith
  · rw [min_eq_left hs1] at h hmη ⊢
    have hB2 : B ≤ 2 * a := by
      have : 1 ≤ 2 * a / B := by nlinarith
      rwa [le_div_iff₀ hB, one_mul] at this
    linarith

end Cslib.MachineLearning.Bandit.Adversarial.LogBarrier
