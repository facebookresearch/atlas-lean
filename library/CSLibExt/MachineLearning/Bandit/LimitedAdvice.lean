/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Hedge
public import MathlibExt.Combinatorics.SimpleGraph.CutMoments
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Exponential weights when only some of the experts are looked at in each round

$N$ experts (advisers, reward models, judges) can be followed, but looking at the loss of an expert
is expensive, so only some of them are looked at in each round. The losses $\ell_t(i) \in [0, 1]$ of
$n$ rounds are fixed in advance. In round $t$ a set $O_t$ of experts is looked at, independently of
the other rounds, each expert with probability $\rho > 0$. The learner forms the estimates
$\hat\ell_t(i) = \ell_t(i) / \rho$ if $i \in O_t$ and $0$ otherwise. For $N \ge 1$ use probabilities
$p_t(j) \propto \exp(-\eta \sum_{s < t} \hat\ell_s(j))$. The loss $L = \sum_t \sum_j p_t(j)\,
\ell_t(j)$ is that of a learner that draws $j$ with probability $p_t(j)$, averaged over these draws.

The sets are measurable random sets, mutually independent under a probability measure.

* `limited_advice_regret`: if $\rho > 0$ and every expert is looked at with probability $\rho$ in
  every round, then for every $\eta > 0$ and every expert $i$,
  $\mathbb{E} L - \sum_t \ell_t(i) \le \log N / \eta + \eta n / (2 \rho)$.
* `limited_advice_tuned`: if $M \ge 1$ and every expert is looked at with probability $M / N$ in
  every round, the estimates use $\rho = M / N$, and the bound is
  $\log N / \eta + \eta N n / (2 M)$ for every $\eta > 0$, and $\sqrt{2 (N / M)\, n \log N}$ for
  $\eta = \sqrt{2 M \log N / (N n)}$; this $\eta$ is $0$ when $N = 1$ or $n = 0$. If $M \le N$, a
  uniformly random set of $M$ experts contains each expert with probability $M / N$.

So looking at $M$ experts instead of all of them multiplies the tuned bound by $\sqrt{N / M}$.
Lower bounds are not treated.

## Implementation notes

The looked-at sets are Boolean vectors indexed by the experts: any family of measurable,
mutually independent random variables on a probability space. Along every outcome, the estimates
are nonnegative losses for exponential weights, whose second-order bound applies. Since the
probabilities of round $t$ depend only on the sets of the earlier rounds, which are independent
of $O_t$, the mean of $p_t(j)\, \hat\ell_t(j)$ is the mean of $p_t(j)\, \ell_t(j)$, and the mean of
$p_t(j)\, \hat\ell_t(j)^2$ is that of $p_t(j)\, \ell_t(j)^2 / \rho$.

## References

* Y. Seldin, P. Bartlett, K. Crammer and Y. Abbasi-Yadkori, *Prediction with Limited Advice and
  Multiarmed Bandits with Paid Observations*, ICML 2014 (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.Bandit.LimitedAdvice

open Finset MeasureTheory ProbabilityTheory Cslib.MachineLearning.Hedge

variable {n N : ℕ}

/-- **Estimated loss of an expert in one round with limited advice.** Let $N$ be a number of
experts, $\rho$ a real number, $\ell_j$ real losses indexed by $0 \le j < N$, and $O$ the set of
experts looked at. The estimate of expert $q$ is $\ell_q / \rho$ if $q \in O$ and $0$ otherwise,
with $\ell_q / 0 = 0$.

Source: For positive observation probability this is inverse-probability loss estimation as in Y.
Seldin, P. Bartlett, K. Crammer and Y. Abbasi-Yadkori, *Prediction with Limited Advice and
Multiarmed Bandits with Paid Observations*, ICML 2014 (not read; unverified). Here the denominator
is common to all experts. -/
noncomputable def estimate (ρ : ℝ) (ℓ : Fin N → ℝ) (o : Fin N → Bool) (q : Fin N) : ℝ :=
  if o q = true then ℓ q / ρ else 0

/-- **Probabilities of exponential weights.** Let $n$ and $N$ be natural numbers, $\eta$ a real
number and $e_s(j)$ real losses of the experts $j$ in the rounds $s < n$. In round $t < n$, expert
$j < N$ has probability $\exp(-\eta \sum_{s < t} e_s(j)) / \sum_k \exp(-\eta \sum_{s < t} e_s(k))$.
For $N = 0$ there is no index $j$ at which to evaluate this expression.

Source: The exponential weights used with estimated losses by Y. Seldin, P. Bartlett, K. Crammer and
Y. Abbasi-Yadkori, *Prediction with Limited Advice and Multiarmed Bandits with Paid Observations*,
ICML 2014 (not read; unverified). Here the input losses and rate are arbitrary real numbers. -/
noncomputable def hedgeProb (η : ℝ) (e : Fin n → Fin N → ℝ) (t : Fin n) (j : Fin N) : ℝ :=
  Real.exp (-η * ∑ s ∈ univ.filter (· < t), e s j) /
    ∑ k, Real.exp (-η * ∑ s ∈ univ.filter (· < t), e s k)

/-- **Loss of exponential weights on the estimated losses, given the observed sets; for at least one
expert this is a conditional expected loss.** Let $n$ and $N$ be natural numbers, $\eta$ and $\rho$
real numbers, $\ell_t(j)$ real losses and $O_t$ sets of experts for the rounds $t < n$. With
estimates $\hat\ell_s(j) = \ell_s(j) / \rho$ if $j \in O_s$ and $0$ otherwise, and weights $p_t(j) =
\exp(-\eta \sum_{s < t} \hat\ell_s(j)) / \sum_k \exp(-\eta \sum_{s < t} \hat\ell_s(k))$, the loss is
$\sum_t \sum_j p_t(j)\, \ell_t(j)$, with $x/0 = 0$. For $N = 0$ the inner sums are empty and the
loss is zero; there is no distribution on experts.

Source: introduced here. -/
noncomputable def learnerLoss (η ρ : ℝ) (ℓ : Fin n → Fin N → ℝ) (o : Fin n → Fin N → Bool) : ℝ :=
  ∑ t, ∑ j, hedgeProb η (fun s => estimate ρ (ℓ s) (o s)) t j * ℓ t j

/-! ### Exponential weights on a sequence of losses -/

-- The probabilities sum to one.
private lemma sum_hedgeProb [NeZero N] (η : ℝ) (e : Fin n → Fin N → ℝ) (t : Fin n) :
    ∑ j, hedgeProb η e t j = 1 := by
  simp only [hedgeProb, ← sum_div]
  exact div_self (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty).ne'

-- The probabilities are nonnegative.
private lemma hedgeProb_nonneg (η : ℝ) (e : Fin n → Fin N → ℝ) (t : Fin n) (j : Fin N) :
    0 ≤ hedgeProb η e t j :=
  div_nonneg (Real.exp_pos _).le (sum_nonneg fun _ _ => (Real.exp_pos _).le)

-- The cumulative losses before an early round involve only the first rounds.
private lemma sum_filter_lt_castSucc (e : Fin (n + 1) → Fin N → ℝ) (t : Fin n) (j : Fin N) :
    ∑ s ∈ univ.filter (· < Fin.castSucc t), e s j =
      ∑ s ∈ univ.filter (· < t), e (Fin.castSucc s) j := by
  rw [sum_filter, sum_filter, Fin.sum_univ_castSucc]
  have h : ¬ Fin.last n < Fin.castSucc t := not_lt.2 (Fin.castSucc_lt_last t).le
  simp [Fin.castSucc_lt_castSucc_iff, h]

-- The cumulative losses before the last round are the losses of the first rounds.
private lemma sum_filter_lt_last (e : Fin (n + 1) → Fin N → ℝ) (j : Fin N) :
    ∑ s ∈ univ.filter (· < Fin.last n), e s j = ∑ s : Fin n, e (Fin.castSucc s) j := by
  rw [sum_filter, Fin.sum_univ_castSucc]
  simp [Fin.castSucc_lt_last]

-- The probabilities of an early round involve only the first rounds.
private lemma hedgeProb_castSucc (η : ℝ) (e : Fin (n + 1) → Fin N → ℝ) (t : Fin n) :
    hedgeProb η e (Fin.castSucc t) = hedgeProb η (fun s => e (Fin.castSucc s)) t := by
  funext j
  simp only [hedgeProb, sum_filter_lt_castSucc]

-- The Hedge weights after the first rounds, from unit weights.
private lemma weights_ofFn (η : ℝ) (e : Fin n → Fin N → ℝ) :
    weights η (List.ofFn e) (fun _ => 1) = fun j => Real.exp (-η * ∑ s, e s j) := by
  funext j
  rw [weights_apply, one_mul]
  simp [expertLoss, List.sum_ofFn]

-- The total loss of an expert over the rounds.
private lemma expertLoss_ofFn (e : Fin n → Fin N → ℝ) (q : Fin N) :
    expertLoss q (List.ofFn e) = ∑ t, e t q := by
  simp [expertLoss, List.sum_ofFn]

-- The loss of Hedge from unit weights is the sum of the rounds' weighted losses.
private lemma algLoss_ofFn (η : ℝ) : ∀ {n : ℕ} (e : Fin n → Fin N → ℝ),
    algLoss η (List.ofFn e) (fun _ => 1) = ∑ t, ∑ j, hedgeProb η e t j * e t j
  | 0, e => by simp [algLoss]
  | n + 1, e => by
    rw [List.ofFn_succ', List.concat_eq_append, algLoss_append, algLoss_ofFn η,
      weights_ofFn, Fin.sum_univ_castSucc]
    simp only [algLoss, add_zero, hedgeProb_castSucc]
    congr 1
    simp only [roundLoss, total, hedgeProb, sum_filter_lt_last, sum_div]
    exact sum_congr rfl fun j _ => by ring

-- The summed second moments of Hedge from unit weights.
private lemma algSq_ofFn (η : ℝ) : ∀ {n : ℕ} (e : Fin n → Fin N → ℝ),
    algSq η (List.ofFn e) (fun _ => 1) = ∑ t, ∑ j, hedgeProb η e t j * e t j ^ 2
  | 0, e => by simp [algSq]
  | n + 1, e => by
    rw [List.ofFn_succ', List.concat_eq_append, algSq_append, algSq_ofFn η,
      weights_ofFn, Fin.sum_univ_castSucc]
    simp only [algSq, add_zero, hedgeProb_castSucc]
    congr 1
    simp only [roundSq, total, hedgeProb, sum_filter_lt_last, sum_div]
    exact sum_congr rfl fun j _ => by ring

/-! ### Expectations over the looked-at experts -/

section Probability

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {O : Fin n → Ω → Fin N → Bool}

-- Every real function of the looked-at experts is integrable.
private lemma integrable_comp [IsFiniteMeasure μ] (hO : ∀ t, Measurable (O t))
    (F : (Fin n → Fin N → Bool) → ℝ) : Integrable (fun ω => F (fun t => O t ω)) μ :=
  (Integrable.of_finite (μ := μ.map (fun ω t => O t ω)) (f := F)).comp_measurable
    (Measurable.of_eval hO)

-- A function of the experts looked at before round `t` is independent of whether expert `j` is
-- looked at in round `t`.
private lemma integral_mul_obs (hO : ∀ t, Measurable (O t)) (hind : iIndepFun O μ) (t : Fin n)
    (j : Fin N) (F : (Fin n → Fin N → Bool) → ℝ)
    (hF : ∀ o o' : Fin n → Fin N → Bool, (∀ s, s < t → o s = o' s) → F o = F o') :
    ∫ ω, F (fun s => O s ω) * (if O t ω j = true then 1 else 0) ∂μ =
      (∫ ω, F (fun s => O s ω) ∂μ) * μ.real {ω | O t ω j = true} := by
  classical
  set S : Finset (Fin n) := univ.filter (· < t) with hS
  have hST : Disjoint S {t} := by simp [S]
  have hInd := hind.indepFun_finset S {t} hST hO
  set F' : (S → Fin N → Bool) → ℝ :=
    fun v => F (fun s => if h : s ∈ S then v ⟨s, h⟩ else fun _ => false) with hF'def
  set G' : (({t} : Finset (Fin n)) → Fin N → Bool) → ℝ :=
    fun v => if v ⟨t, mem_singleton_self t⟩ j = true then 1 else 0 with hG'def
  have hF' : ∀ ω, F (fun s => O s ω) = F' (fun s : S => O s ω) := fun ω =>
    hF _ _ fun s hs => by simp [S, hs]
  have hG' : ∀ ω, (if O t ω j = true then (1 : ℝ) else 0) =
      G' (fun s : ({t} : Finset (Fin n)) => O s ω) := fun ω => rfl
  simp only [hF', hG']
  have hX : Measurable (fun ω (s : S) => O s ω) := Measurable.of_eval fun s => hO s
  have hY : Measurable (fun ω (s : ({t} : Finset (Fin n))) => O s ω) :=
    Measurable.of_eval fun s => hO s
  rw [hInd.integral_fun_comp_mul_comp hX.aemeasurable hY.aemeasurable
    Measurable.of_discrete.aestronglyMeasurable Measurable.of_discrete.aestronglyMeasurable]
  congr 1
  have hmeas : MeasurableSet {ω | O t ω j = true} :=
    hO t ((measurable_pi_apply j) (measurableSet_singleton true))
  rw [← integral_indicator_one hmeas]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  by_cases h : O t ω j = true
  · simp [G', h]
  · simp [G', h]


/-- **Regret of exponential weights when each expert is looked at with probability $\rho$.**
Let $n, N \in \mathbb{N}$ (rounds and experts) and let $\ell_t(i) \in [0, 1]$ be
the losses. Let $P$ be a probability measure on a measurable space $\Omega$ and, for each round
$t$, let $O_t$ be a measurable map from $\Omega$ to the sets of experts (the experts looked at in
round $t$), the $O_t$ being mutually independent under $P$. For $\rho, \eta \in \mathbb{R}$, let
$\hat\ell_s(j) = \ell_s(j) / \rho$ if $j \in O_s$ and $\hat\ell_s(j) = 0$ otherwise, let
$p_t(j) = \exp(-\eta \sum_{s < t} \hat\ell_s(j)) / \sum_k \exp(-\eta \sum_{s < t} \hat\ell_s(k))$,
and let $L = \sum_t \sum_j p_t(j)\, \ell_t(j)$ be the expected loss of the learner that follows
expert $j$ with probability $p_t(j)$ in round $t$, given the looked-at sets. Assume $\rho > 0$
and $P(i \in O_t) = \rho$ for every round $t$ and expert $i$. Then for every $\eta > 0$ and every
expert $i$,
$$\mathbb{E} L - \sum_t \ell_t(i) \le \frac{\log N}{\eta} + \frac{\eta n}{2 \rho}.$$

Source: prediction with expert advice in which the losses of only some of the experts are seen in
each round is from Y. Seldin, P. Bartlett, K. Crammer and Y. Abbasi-Yadkori, *Prediction with
Limited Advice and Multiarmed Bandits with Paid Observations*, ICML 2014 (not read; unverified),
whose algorithm has regret of order $\sqrt{(N/M)\, n \log N}$ when $M$ of the $N$ experts are seen.
Derived here, with its proof: the bound for looked-at sets that contain each expert with probability
$\rho$, independently across rounds. -/
theorem limited_advice_regret (hO : ∀ t, Measurable (O t)) (hind : iIndepFun O μ) {ρ : ℝ}
    (hρ : 0 < ρ) (hobs : ∀ t q, μ.real {ω | O t ω q = true} = ρ) {ℓ : Fin n → Fin N → ℝ}
    (hℓ : ∀ t q, ℓ t q ∈ Set.Icc (0 : ℝ) 1) {η : ℝ} (hη : 0 < η) (q : Fin N) :
    ∫ ω, learnerLoss η ρ ℓ (fun t => O t ω) ∂μ - ∑ t, ℓ t q ≤
      Real.log N / η + η * n / (2 * ρ) := by
  have := hind.isProbabilityMeasure
  have : NeZero N := NeZero.of_pos (Fin.pos q)
  set X : Ω → Fin n → Fin N → Bool := fun ω t => O t ω with hX
  set e : (Fin n → Fin N → Bool) → Fin n → Fin N → ℝ := fun o s => estimate ρ (ℓ s) (o s)
    with he
  set P : Fin n → Fin N → (Fin n → Fin N → Bool) → ℝ := fun t j o => hedgeProb η (e o) t j
    with hP
  have hU : μ.real Set.univ = 1 := by simp [measureReal_def]
  have hint : ∀ F : (Fin n → Fin N → Bool) → ℝ, Integrable (fun ω => F (X ω)) μ :=
    fun F => integrable_comp hO F
  -- The probabilities of round `t` depend only on the earlier rounds.
  have hPdep : ∀ t j o o', (∀ s, s < t → o s = o' s) → P t j o = P t j o' := by
    intro t j o o' h
    have hk : ∀ k, ∑ s ∈ univ.filter (· < t), estimate ρ (ℓ s) (o s) k =
        ∑ s ∈ univ.filter (· < t), estimate ρ (ℓ s) (o' s) k :=
      fun k => sum_congr rfl fun s hs => by rw [h s (mem_filter.1 hs).2]
    simp only [hP, hedgeProb, he, hk]
  -- The estimate is the indicator of a look times `ℓ / ρ`.
  have hest : ∀ ω t j, e (X ω) t j = (if O t ω j = true then 1 else 0) * (ℓ t j / ρ) := by
    intro ω t j
    simp only [he, hX, estimate]
    split_ifs <;> simp
  have hmom : ∀ t j, ∫ ω, P t j (X ω) * (if O t ω j = true then 1 else 0) ∂μ =
      (∫ ω, P t j (X ω) ∂μ) * ρ := by
    intro t j
    rw [integral_mul_obs hO hind t j (P t j) (hPdep t j), hobs]
  have hlook : ∀ t j, ∫ ω, (if O t ω j = true then (1 : ℝ) else 0) ∂μ = ρ := by
    intro t j
    have h := integral_mul_obs hO hind t j (fun _ => 1) (fun _ _ _ => rfl)
    simp only [one_mul, integral_const, hU, smul_eq_mul] at h
    rw [h, hobs]
  have hsum : ∀ f : Fin n → Fin N → (Fin n → Fin N → Bool) → ℝ,
      ∫ ω, ∑ t, ∑ j, f t j (X ω) ∂μ = ∑ t, ∑ j, ∫ ω, f t j (X ω) ∂μ := by
    intro f
    rw [integral_finsetSum univ (fun t _ => hint (fun o => ∑ j, f t j o))]
    exact sum_congr rfl fun t _ => integral_finsetSum univ (fun j _ => hint (f t j))
  -- The pointwise second-order bound of exponential weights on the estimates.
  have hpt : ∀ ω, ∑ t, ∑ j, P t j (X ω) * e (X ω) t j ≤
      ∑ t, e (X ω) t q + η / 2 * ∑ t, ∑ j, P t j (X ω) * e (X ω) t j ^ 2 + Real.log N / η := by
    intro ω
    have hnn : Hedge.Nonneg (List.ofFn (e (X ω))) := by
      intro v hv j
      obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hv
      simp only [he, estimate]
      split_ifs
      · exact div_nonneg (hℓ t j).1 hρ.le
      · exact le_rfl
    have h := algLoss_le_half_sq hη (List.ofFn (e (X ω))) hnn q
    rwa [algLoss_ofFn, algSq_ofFn, expertLoss_ofFn] at h
  have hI := integral_mono (hint fun o => ∑ t, ∑ j, P t j o * e o t j)
    (hint fun o => ∑ t, e o t q + η / 2 * ∑ t, ∑ j, P t j o * e o t j ^ 2 + Real.log N / η) hpt
  -- The mean loss of exponential weights on the estimates is the mean loss of the learner.
  have hL : ∫ ω, ∑ t, ∑ j, P t j (X ω) * e (X ω) t j ∂μ =
      ∫ ω, learnerLoss η ρ ℓ (X ω) ∂μ := by
    have h1 : ∫ ω, learnerLoss η ρ ℓ (X ω) ∂μ = ∑ t, ∑ j, (∫ ω, P t j (X ω) ∂μ) * ℓ t j := by
      rw [show (fun ω => learnerLoss η ρ ℓ (X ω)) = fun ω => ∑ t, ∑ j, P t j (X ω) * ℓ t j from
        rfl, hsum (fun t j o => P t j o * ℓ t j)]
      exact sum_congr rfl fun t _ => sum_congr rfl fun j _ => integral_mul_const _ _
    rw [hsum (fun t j o => P t j o * e o t j), h1]
    refine sum_congr rfl fun t _ => sum_congr rfl fun j _ => ?_
    simp only [hest, ← mul_assoc]
    rw [integral_mul_const, hmom]
    field_simp
  -- The mean estimated loss of expert `q` is its loss.
  have hE : ∫ ω, ∑ t, e (X ω) t q ∂μ = ∑ t, ℓ t q := by
    rw [integral_finsetSum univ (fun t _ => hint (fun o => e o t q))]
    refine sum_congr rfl fun t _ => ?_
    simp only [hest]
    rw [integral_mul_const, hlook]
    field_simp
  -- The mean summed second moments are at most `n / ρ`.
  have hQ : ∫ ω, ∑ t, ∑ j, P t j (X ω) * e (X ω) t j ^ 2 ∂μ ≤ n / ρ := by
    rw [hsum (fun t j o => P t j o * e o t j ^ 2)]
    have hterm : ∀ t j, ∫ ω, P t j (X ω) * e (X ω) t j ^ 2 ∂μ ≤ (∫ ω, P t j (X ω) ∂μ) / ρ := by
      intro t j
      have hsq : ∀ ω, P t j (X ω) * e (X ω) t j ^ 2 =
          P t j (X ω) * (if O t ω j = true then 1 else 0) * (ℓ t j / ρ) ^ 2 := by
        intro ω
        rw [hest]
        split_ifs <;> ring
      simp only [hsq]
      rw [integral_mul_const, hmom]
      have hP0 : 0 ≤ ∫ ω, P t j (X ω) ∂μ :=
        integral_nonneg fun ω => hedgeProb_nonneg η _ t j
      have hl : (ℓ t j) ^ 2 ≤ 1 := by
        have := hℓ t j
        nlinarith [this.1, this.2]
      rw [div_pow, show (∫ ω, P t j (X ω) ∂μ) * ρ * (ℓ t j ^ 2 / ρ ^ 2) =
        (∫ ω, P t j (X ω) ∂μ) * ℓ t j ^ 2 / ρ by field_simp]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hP0 hl) hρ.le
    have hone : ∀ t, ∑ j, (∫ ω, P t j (X ω) ∂μ) = 1 := by
      intro t
      rw [← integral_finsetSum univ (fun j _ => hint (P t j))]
      simp only [hP, sum_hedgeProb, integral_const, hU, smul_eq_mul, mul_one]
    calc ∑ t, ∑ j, ∫ ω, P t j (X ω) * e (X ω) t j ^ 2 ∂μ
        ≤ ∑ t, ∑ j, (∫ ω, P t j (X ω) ∂μ) / ρ :=
          sum_le_sum fun t _ => sum_le_sum fun j _ => hterm t j
      _ = n / ρ := by
          simp only [← sum_div, hone, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_one]
  have hR : ∫ ω, (∑ t, e (X ω) t q + η / 2 * ∑ t, ∑ j, P t j (X ω) * e (X ω) t j ^ 2 +
      Real.log N / η) ∂μ = ∑ t, ℓ t q + η / 2 * ∫ ω, ∑ t, ∑ j, P t j (X ω) * e (X ω) t j ^ 2 ∂μ +
        Real.log N / η := by
    have h1 : Integrable (fun ω => ∑ t, e (X ω) t q) μ := hint fun o => ∑ t, e o t q
    have h2 : Integrable (fun ω => η / 2 * ∑ t, ∑ j, P t j (X ω) * e (X ω) t j ^ 2) μ :=
      hint fun o => η / 2 * ∑ t, ∑ j, P t j o * e o t j ^ 2
    have h12 : Integrable (fun ω => ∑ t, e (X ω) t q +
        η / 2 * ∑ t, ∑ j, P t j (X ω) * e (X ω) t j ^ 2) μ := h1.add h2
    rw [integral_add h12 (integrable_const _), integral_add h1 h2, integral_const_mul, hE,
      integral_const, hU, one_smul]
  rw [hL, hR] at hI
  have hQ' := mul_le_mul_of_nonneg_left hQ (by positivity : (0 : ℝ) ≤ η / 2)
  have e2 : η / 2 * (n / ρ) = η * n / (2 * ρ) := by
    field_simp
  linarith


-- Among the sets of `M` of the `N` experts, the proportion of those that contain a given expert is
-- `M / N`.
private theorem uniform_subset_mem {M : ℕ} (hMN : M ≤ N) (q : Fin N) :
    (((univ.powersetCard M).filter (fun T => q ∈ T)).card : ℝ) /
      ((univ : Finset (Fin N)).powersetCard M).card = M / N := by
  have hN : 0 < N := Fin.pos q
  rw [card_powersetCard, card_univ, Fintype.card_fin]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have hcount : ((univ.powersetCard M).filter (fun T => q ∈ T)).card =
        (N - 1).choose (M - 1) := by
      have h := card_powersetCard_filter_subset_disjoint (A := ({q} : Finset (Fin N)))
        (B := ∅) (disjoint_empty_right _) (t := M) (by simpa using Nat.one_le_iff_ne_zero.2 hM.ne')
      rw [filter_congr (q := fun T => q ∈ T) (fun T _ => by simp)] at h
      simpa using h
    rw [hcount]
    have hchoose := Nat.add_one_mul_choose_eq (N - 1) (M - 1)
    rw [Nat.sub_add_cancel hN, Nat.sub_add_cancel hM] at hchoose
    have hpos : 0 < N.choose M := Nat.choose_pos hMN
    rw [div_eq_div_iff (by positivity) (by positivity)]
    have : ((N - 1).choose (M - 1) : ℝ) * N = M * N.choose M := by
      exact_mod_cast (by linarith [hchoose] : (N - 1).choose (M - 1) * N = M * N.choose M)
    exact this

/-- **Regret of exponential weights when each expert is looked at with probability $M / N$.** Let
$n, N \in \mathbb{N}$ (rounds and experts) and let $\ell_t(i) \in [0, 1]$ be the losses. Let $P$ be
a probability measure on a measurable space $\Omega$ and, for each round $t$, let $O_t$ be a
measurable map from $\Omega$ to the sets of experts (the experts looked at in round $t$), the $O_t$
being mutually independent under $P$. For $\rho, \eta \in \mathbb{R}$, let $\hat\ell_s(j) =
\ell_s(j) / \rho$ if $j \in O_s$ and $\hat\ell_s(j) = 0$ otherwise, let $p_t(j) = \exp(-\eta \sum_{s
< t} \hat\ell_s(j)) / \sum_k \exp(-\eta \sum_{s < t} \hat\ell_s(k))$, and let $L = \sum_t \sum_j
p_t(j)\, \ell_t(j)$ be the expected loss of the learner that follows expert $j$ with probability
$p_t(j)$ in round $t$, given the looked-at sets. Let $M \ge 1$, assume $P(i \in O_t) = M / N$ for
every round $t$ and expert $i$, take $\rho = M / N$, and let $i$ be an expert. Then:

1. for every $\eta > 0$, $\mathbb{E} L - \sum_t \ell_t(i) \le \log N / \eta + \eta N n / (2 M)$;
2. for $\eta = \sqrt{2 M \log N / (N n)}$, which is $0$ when $N = 1$ or $n = 0$,
   $\mathbb{E} L - \sum_t \ell_t(i) \le \sqrt{2 (N / M)\, n \log N}$;
3. if $M \le N$, the proportion of sets of $M$ experts that contain $i$ is $M / N$. Uniform samples
   of $M$ experts drawn independently across rounds satisfy both the marginal and independence
   conditions.

Source: regret of order $\sqrt{(N/M)\, n \log N}$ when the losses of $M$ of the $N$ experts are seen
in each round is from Y. Seldin, P. Bartlett, K. Crammer and Y. Abbasi-Yadkori, *Prediction with
Limited Advice and Multiarmed Bandits with Paid Observations*, ICML 2014 (not read; unverified).
Derived here, with their proofs: items 1 and 2 with these constants, for the estimates and the
independent looked-at sets here, and item 3. -/
theorem limited_advice_tuned (hO : ∀ t, Measurable (O t)) (hind : iIndepFun O μ)
    {ℓ : Fin n → Fin N → ℝ} (hℓ : ∀ t q, ℓ t q ∈ Set.Icc (0 : ℝ) 1) {M : ℕ} (hM : 1 ≤ M)
    (hobs : ∀ t q, μ.real {ω | O t ω q = true} = M / N) (q : Fin N) :
    (∀ η : ℝ, 0 < η → ∫ ω, learnerLoss η (M / N) ℓ (fun t => O t ω) ∂μ - ∑ t, ℓ t q ≤
      Real.log N / η + η * N * n / (2 * M)) ∧
    ∫ ω, learnerLoss (√(2 * M * Real.log N / (N * n))) (M / N) ℓ (fun t => O t ω) ∂μ -
      ∑ t, ℓ t q ≤ √(2 * (N / M) * n * Real.log N) ∧
    (M ≤ N → (((univ.powersetCard M).filter (fun T => q ∈ T)).card : ℝ) /
      ((univ : Finset (Fin N)).powersetCard M).card = M / N) := by
  have := hind.isProbabilityMeasure
  have hNpos : 0 < N := Fin.pos q
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 hNpos
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have part1 : ∀ η : ℝ, 0 < η → ∫ ω, learnerLoss η (M / N) ℓ (fun t => O t ω) ∂μ -
      ∑ t, ℓ t q ≤ Real.log N / η + η * N * n / (2 * M) := by
    intro η hη
    have h := limited_advice_regret hO hind (div_pos hMpos hN) hobs hℓ hη q
    have e : η * n / (2 * (M / N : ℝ)) = η * N * n / (2 * M) := by
      field_simp
    rwa [e] at h
  refine ⟨part1, ?_, fun h => uniform_subset_mem h q⟩
  by_cases hdeg : N = 1 ∨ n = 0
  · -- With one expert or no rounds the regret is `0`.
    have hzero : ∀ (η ρ : ℝ) (o : Fin n → Fin N → Bool), learnerLoss η ρ ℓ o = ∑ t, ℓ t q := by
      intro η ρ o
      rcases hdeg with h1 | h0
      · subst h1
        have : NeZero 1 := ⟨one_ne_zero⟩
        refine sum_congr rfl fun t _ => ?_
        have h := sum_hedgeProb η (fun s => estimate ρ (ℓ s) (o s)) t
        rw [Fin.sum_univ_one] at h
        rw [Fin.sum_univ_one, h, one_mul, Subsingleton.elim q 0]
      · subst h0
        simp [learnerLoss]
    simp only [hzero, integral_const, smul_eq_mul]
    simp [measureReal_def]
  · obtain ⟨hN1, hn0⟩ := not_or.1 hdeg
    have hN2 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
    have hA : 0 < Real.log N := Real.log_pos hN2
    have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn0)
    set x := √(2 * M * Real.log N / (N * n)) with hx
    have hx2 : x ^ 2 = 2 * M * Real.log N / (N * n) := Real.sq_sqrt (by positivity)
    have hx0 : 0 < x := Real.sqrt_pos.2 (by positivity)
    have hx2' : x ^ 2 * (N * n) = 2 * M * Real.log N := by
      rw [hx2]
      field_simp
    refine (part1 x hx0).trans ?_
    have h1 : x * N * n / (2 * M) = Real.log N / x := by
      rw [div_eq_div_iff (by positivity) hx0.ne']
      linear_combination hx2'
    rw [h1, ← two_mul, ← mul_div_assoc]
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, hx2]
    apply le_of_eq
    field_simp

end Probability

/-! ### A uniformly random set of experts -/

end Cslib.MachineLearning.Bandit.LimitedAdvice
