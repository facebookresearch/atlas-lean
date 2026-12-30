/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.LogSumExp
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.PSeries

/-!
# Committing to one answer

A softmax policy is trained on its own samples: it draws an answer, sees its reward and changes its
logits. Can it happen that it draws the same answer at every time from some time on, although other
answers are better? With an importance-weighted update, a positive step and rewards above a constant
baseline it can, with positive probability, even on the worst answer; with the plain sampled policy
gradient it cannot, except with probability $0$.

The setting: finitely many answers with real rewards $r(a)$, a real baseline $b$, a real step $\eta$
and real start logits $\theta_0$. The policy of logits $\theta$ is the softmax
$\pi_\theta(a) = e^{\theta(a)}/\sum_c e^{\theta(c)}$, and $e_a$ is the indicator of the answer $a$.
After the answer $a$, the plain update gives $\theta + \eta (r(a) - b)(e_a - \pi_\theta)$ and the
weighted update gives $\theta + \eta (r(a) - b) e_a/\pi_\theta(a)$. The answers $A_0, A_1, \dots$
are random, and each is drawn from the policy of the logits obtained by the updates with the earlier
answers.

* `plainStep`: the plain update.
* `weightedStep`: the weighted update.
* `DrawsFromSoftmax`: answers drawn from the softmax of their own logits. For every finite list $l$
  of answers and every answer $c$, the probability that the first answers are $l$ followed by $c$ is
  the probability that the first answers are $l$ times $\pi_{\theta_l}(c)$, where $\theta_l$ are the
  logits after the updates with $l$.
* `same_answer_probability`: for measurable answers drawn from the softmax of their own logits under
  a probability measure and any update, the first $n$ answers are all $a$ with probability $\prod_{t
  < n} p_t$, where $p_t$ is the probability of $a$ after $t$ updates with $a$, and the answer is $a$
  at every time with probability $\lim_{n \to \infty} \prod_{t < n} p_t$.
* `weighted_update_commits`: for measurable answers drawn with the weighted update, a step
  $\eta > 0$ and an answer $a$ with $r(a) > b$, the answer is $a$ at every time with probability at
  least $\pi_{\theta_0}(a) \exp(-C_0 q/(1 - q)) > 0$, where
  $C_0 = \sum_{c \ne a} e^{\theta_0(c) - \theta_0(a)}$ and $q = e^{-\eta (r(a) - b)}$, and on this
  event the probability of $a$ tends to $1$.
* `weighted_update_below_baseline`: for the weighted update, a step $\eta \ge 0$ and at least two
  answers, an answer $a$ with $r(a) \le b$ is drawn at every time from a time $T$ on with
  probability $0$, for every $T$.
* `weighted_update_large_step`: for measurable answers drawn with the weighted update and an answer
  $a$ with $r(a) > b$, the probability that the answer is $a$ at every time tends to
  $\pi_{\theta_0}(a)$ as the step tends to infinity, uniformly over the processes; if $r(c) > b$ for
  every answer $c$, the probability that the first answer is repeated at every time tends to $1$.
* `plain_update_never_commits`: for the plain update with every real step, every real baseline and
  at least two answers, each answer is drawn at every time from a time $T$ on with probability $0$,
  for every $T$, and with probability one at least two answers are drawn infinitely often.

**Reading.** With a positive step and rewards that are all above the baseline, the weighted update
can lock itself in on any answer, the worst one included: with two answers of rewards $1$ and $1/2$,
no baseline, step $1$ and start logits $0$, the worse answer is drawn at every time with probability
above $1/10$. For a step $\eta \ge 0$ and at least two answers, a constant baseline below the best
reward and not below the second-best one leaves only the answers of best reward as possible locks;
related results with a baseline between the two best rewards are Proposition 6 of Chung et al., ICML
2021 (not read; unverified), and Theorem 8 of Mei et al., NeurIPS 2021 (not read; unverified). With
rewards $1$ for right and $0$ for wrong answers and no baseline, a wrong answer changes no logit of
the weighted update, so with at least two answers a lock on a wrong answer has probability $0$,
while, for a positive step, a lock on one right answer has positive probability and sends the
probabilities of the other right answers to $0$: the policy loses its diversity. When all rewards
are above the baseline and the step is very large, the answer locked in is, with probability close
to one, the first answer drawn, whose law is the start policy.

## References

* W. Chung, V. Thomas, M. C. Machado and N. Le Roux, *Beyond Variance Reduction: Understanding the
  True Impact of Baselines on Policy Optimization*, ICML 2021, Proposition 1, p. 5, and Proposition
  6 (not read; unverified).
* J. Mei, B. Dai, C. Xiao, Cs. Szepesvári and D. Schuurmans, *Understanding the Effect of
  Stochasticity in Policy Optimization*, NeurIPS 2021, arXiv:2110.15572, Theorem 3(ii), p. 5, with
  its proof in the appendix, Theorems 7 and 8 and Lemma 18 (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.CommittingToOneAnswer

open MeasureTheory Filter Finset Real
open scoped Topology

variable {ι : Type*} [Fintype ι]


/-- **The plain sampled update.** For real rewards $r$ on a finite set of answers, a real baseline
$b$, a real step $\eta$, real logits $\theta$ on the answers and an answer $a$, the plain update
gives the logits $\theta'(c) = \theta(c) + \eta (r(a) - b)(\mathbf{1}\{c = a\} - \pi_\theta(c))$ for
every answer $c$, where $\pi_\theta(c) = e^{\theta(c)}/\sum_{c'} e^{\theta(c')}$ is the softmax
policy of $\theta$.

Source: for $b = 0$, the sampled softmax policy gradient update with the on-policy
importance-weighted estimate of the reward, of Theorem 7 of J. Mei, B. Dai, C. Xiao, Cs. Szepesvári
and D. Schuurmans, *Understanding the Effect of Stochasticity in Policy Optimization*, NeurIPS 2021
(not read; unverified). The effect of the baseline $b$ on such updates is studied in W. Chung, V.
Thomas, M. C. Machado and N. Le Roux, *Beyond Variance Reduction: Understanding the True Impact of
Baselines on Policy Optimization*, ICML 2021 (not read; unverified). -/
noncomputable def plainStep [DecidableEq ι] (r : ι → ℝ) (b η : ℝ) (θ : ι → ℝ) (a : ι) : ι → ℝ :=
  fun c => θ c + η * (r a - b) * ((if c = a then 1 else 0) - softmax θ c)

/-- **The weighted sampled update.** For real rewards $r$ on a finite set of answers, a real
baseline $b$, a real step $\eta$, real logits $\theta$ on the answers and an answer $a$, the
weighted update gives the logits $\theta'(a) = \theta(a) + \eta (r(a) - b)/\pi_\theta(a)$ and
$\theta'(c) = \theta(c)$ for every answer $c \ne a$, where
$\pi_\theta(c) = e^{\theta(c)}/\sum_{c'} e^{\theta(c')}$ is the softmax policy of $\theta$, which is
positive.

Source: for $b = 0$, the sampled natural policy gradient update with the on-policy
importance-weighted estimate, $\theta \mapsto \theta + \eta\, r(a)\, e_a/\pi_\theta(a)$ with $e_a$
the indicator of $a$, of Theorem 3 of J. Mei, B. Dai, C. Xiao, Cs. Szepesvári and D. Schuurmans,
*Understanding the Effect of Stochasticity in Policy Optimization*, NeurIPS 2021 (not read;
unverified). The effect of the baseline $b$ on sampled policy gradient methods is studied in W.
Chung, V. Thomas, M. C. Machado and N. Le Roux, *Beyond Variance Reduction: Understanding the True
Impact of Baselines on Policy Optimization*, ICML 2021 (not read; unverified). -/
noncomputable def weightedStep [DecidableEq ι] (r : ι → ℝ) (b η : ℝ) (θ : ι → ℝ) (a : ι) : ι → ℝ :=
  Function.update θ a (θ a + η * (r a - b) / softmax θ a)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Answers drawn from the softmax of their own logits.** Let $P$ be a measure on a measurable
space $\Omega$, the measure of a set being read as a real number and an infinite measure as $0$, let
$A_0, A_1, \dots$ be functions from $\Omega$ to a finite set of answers, let $\theta_0$ be real
start logits on the answers and let $u$ be an update, which maps logits $\theta$ and an answer $c$
to new logits $u(\theta, c)$. For a finite list $l = (l_0, \dots, l_{m-1})$ of answers, let
$H_l = \{A_0 = l_0, \dots, A_{m-1} = l_{m-1}\}$ be the event that the first $m$ answers are $l$, let
$\theta_l$ be the logits obtained from $\theta_0$ by the updates with $l_0, \dots, l_{m-1}$ in turn,
and let $\pi_\theta(c) = e^{\theta(c)}/\sum_{c'} e^{\theta(c')}$ be the softmax policy of logits
$\theta$. The answers are drawn from the softmax of their own logits when
$P(H_l \cap \{A_m = c\}) = P(H_l)\,\pi_{\theta_l}(c)$ for every such list $l$ and every answer $c$;
the empty list gives $P(A_0 = c) = P(\Omega)\,\pi_{\theta_0}(c)$. For a probability measure and
measurable answers this says that, given first answers $l$ of positive probability, the next answer
is $c$ with conditional probability $\pi_{\theta_l}(c)$.

Source: introduced here.
-/
def DrawsFromSoftmax (P : Measure Ω) (A : ℕ → Ω → ι) (step : (ι → ℝ) → ι → ι → ℝ)
    (θ₀ : ι → ℝ) : Prop :=
  ∀ (l : List ι) (c : ι),
    P.real {ω | List.ofFn (fun t : Fin (l.length + 1) => A t ω) = l ++ [c]} =
      P.real {ω | List.ofFn (fun t : Fin l.length => A t ω) = l} * softmax (l.foldl step θ₀) c

variable {P : Measure Ω} [IsProbabilityMeasure P] {A : ℕ → Ω → ι}

-- Two lengths that are equal give the same event on the first answers.
omit [Fintype ι] [MeasurableSpace Ω] in
private theorem setOf_ofFn_congr {m₁ m₂ : ℕ} (h : m₁ = m₂) (L : List ι) :
    {ω | List.ofFn (fun t : Fin m₁ => A t ω) = L} =
      {ω | List.ofFn (fun t : Fin m₂ => A t ω) = L} := by
  subst h; rfl

-- Updating along a list followed by repeats of one answer iterates the update.
omit [Fintype ι] in
private theorem foldl_append_replicate (step : (ι → ℝ) → ι → ι → ℝ) (θ : ι → ℝ) (l : List ι)
    (a : ι) (s : ℕ) :
    (l ++ List.replicate s a).foldl step θ = (fun θ' => step θ' a)^[s] (l.foldl step θ) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [List.replicate_succ', ← List.append_assoc, List.foldl_append, ih,
      Function.iterate_succ_apply']
    rfl

-- The chain rule along a history followed by `n` repeats of one answer.
omit [IsProbabilityMeasure P] in
private theorem run_prob {step : (ι → ℝ) → ι → ι → ℝ} {θ₀ : ι → ℝ}
    (hP : DrawsFromSoftmax P A step θ₀) (h : List ι) (a : ι) (n : ℕ) :
    P.real {ω | List.ofFn (fun t : Fin (h.length + n) => A t ω) = h ++ List.replicate n a} =
      P.real {ω | List.ofFn (fun t : Fin h.length => A t ω) = h} *
        ∏ s ∈ range n, softmax ((fun θ => step θ a)^[s] (h.foldl step θ₀)) a := by
  induction n with
  | zero => simp
  | succ n ih =>
    have key := hP (h ++ List.replicate n a) a
    rw [setOf_ofFn_congr (m₂ := h.length + n) (by simp) (h ++ List.replicate n a),
      setOf_ofFn_congr (m₂ := h.length + (n + 1)) (by simp; omega),
      List.append_assoc, ← List.replicate_succ', foldl_append_replicate] at key
    rw [key, ih, prod_range_succ, mul_assoc]

-- The first `n` answers are all `a` exactly when their list is `n` repeats of `a`.
omit [Fintype ι] [MeasurableSpace Ω] in
private theorem setOf_forall_lt (a : ι) (n : ℕ) :
    {ω | ∀ t < n, A t ω = a} = {ω | List.ofFn (fun t : Fin n => A t ω) = List.replicate n a} := by
  ext ω
  simp only [Set.mem_ofPred_eq, ← List.ofFn_const, List.ofFn_inj, funext_iff]
  exact ⟨fun h t => h t t.2, fun h t ht => h ⟨t, ht⟩⟩

-- The softmax probabilities are positive and at most one.
private theorem softmax_pos' (θ : ι → ℝ) (a : ι) : 0 < softmax θ a := by
  have : Nonempty ι := ⟨a⟩
  exact softmax_pos θ a

private theorem softmax_le_one (θ : ι → ℝ) (a : ι) : softmax θ a ≤ 1 := by
  have : Nonempty ι := ⟨a⟩
  rw [softmax, div_le_one (sum_exp_pos θ)]
  exact single_le_sum (fun c _ => (exp_pos (θ c)).le) (mem_univ a)

-- If, from any logits, the runs of repeats of `a` have probabilities tending to `0`, then `a` is
-- drawn at every time from `T` on with probability `0`.
private theorem prob_eventually_eq_zero {step : (ι → ℝ) → ι → ι → ℝ} {θ₀ : ι → ℝ}
    (hP : DrawsFromSoftmax P A step θ₀) (a : ι) (T : ℕ)
    (h0 : ∀ θ, Tendsto (fun n => ∏ s ∈ range n, softmax ((fun θ' => step θ' a)^[s] θ) a) atTop
      (𝓝 0)) :
    P.real {ω | ∀ t ≥ T, A t ω = a} = 0 := by
  set g : ℕ → ℝ := fun n => ∑ h : Fin T → ι,
    ∏ s ∈ range n, softmax ((fun θ' => step θ' a)^[s] ((List.ofFn h).foldl step θ₀)) a
  have hg : Tendsto g atTop (𝓝 0) := by
    have := tendsto_finsetSum (univ : Finset (Fin T → ι))
      (fun h _ => h0 ((List.ofFn h).foldl step θ₀))
    simpa using this
  have hle : ∀ n, P.real {ω | ∀ t ≥ T, A t ω = a} ≤ g n := by
    intro n
    have hsub : {ω | ∀ t ≥ T, A t ω = a} ⊆ ⋃ h : Fin T → ι,
        {ω | List.ofFn (fun t : Fin (T + n) => A t ω) = List.ofFn h ++ List.replicate n a} := by
      intro ω hω
      refine Set.mem_iUnion.2 ⟨fun t => A t ω, ?_⟩
      simp only [Set.mem_ofPred_eq]
      rw [List.ofFn_add]
      refine congrArg₂ (· ++ ·) rfl ?_
      rw [← List.ofFn_const, List.ofFn_inj]
      funext j
      exact hω _ (by simp)
    calc P.real {ω | ∀ t ≥ T, A t ω = a}
        ≤ P.real (⋃ h : Fin T → ι,
            {ω | List.ofFn (fun t : Fin (T + n) => A t ω) = List.ofFn h ++ List.replicate n a}) :=
          measureReal_mono hsub
      _ ≤ ∑ h : Fin T → ι,
            P.real {ω | List.ofFn (fun t : Fin (T + n) => A t ω) =
              List.ofFn h ++ List.replicate n a} := measureReal_iUnion_fintype_le _
      _ ≤ g n := by
          refine sum_le_sum fun h _ => ?_
          rw [setOf_ofFn_congr (m₂ := (List.ofFn h).length + n) (by simp), run_prob hP]
          have h2 : 0 ≤ ∏ s ∈ range n,
              softmax ((fun θ' => step θ' a)^[s] ((List.ofFn h).foldl step θ₀)) a :=
            prod_nonneg fun _ _ => (softmax_pos' _ _).le
          have h1 : P.real {ω | List.ofFn (fun t : Fin (List.ofFn h).length => A t ω) =
              List.ofFn h} ≤ 1 := measureReal_le_one
          nlinarith [measureReal_nonneg (μ := P)
            (s := {ω | List.ofFn (fun t : Fin (List.ofFn h).length => A t ω) = List.ofFn h})]
  exact le_antisymm (ge_of_tendsto' hg hle) measureReal_nonneg

-- Products of numbers in `[0, c]` with `c < 1` tend to `0`.
private theorem tendsto_prod_of_le {p : ℕ → ℝ} {c : ℝ} (h0 : ∀ s, 0 ≤ p s) (hc : ∀ s, p s ≤ c)
    (hc1 : c < 1) : Tendsto (fun n => ∏ s ∈ range n, p s) atTop (𝓝 0) := by
  have hc0 : 0 ≤ c := (h0 0).trans (hc 0)
  refine squeeze_zero (fun n => prod_nonneg fun s _ => h0 s) (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1)
  calc ∏ s ∈ range n, p s ≤ ∏ _s ∈ range n, c := prod_le_prod₀ (fun s _ => h0 s) fun s _ => hc s
    _ = c ^ n := by rw [prod_const, card_range]

-- Products of the probabilities `1 / (1 + o s)` tend to `0` when `1 / o` grows at most linearly.
private theorem tendsto_prod_of_inv_odds_le {o : ℕ → ℝ} {κ : ℝ} (hκ : 0 ≤ κ)
    (ho : ∀ s, 0 < o s) (hstep : ∀ s, 1 / o (s + 1) ≤ 1 / o s + κ) :
    Tendsto (fun n => ∏ s ∈ range n, 1 / (1 + o s)) atTop (𝓝 0) := by
  set B := 1 + 1 / o 0 with hB
  have hB1 : 1 ≤ B := by have := one_div_pos.2 (ho 0); linarith
  have hlin : ∀ s, 1 / o s ≤ 1 / o 0 + s * κ := by
    intro s
    induction s with
    | zero => simp
    | succ s ih => push_cast; linarith [hstep s]
  -- Each probability is at most `exp (-1 / (B + s κ))`.
  have hp : ∀ s, 1 / (1 + o s) ≤ exp (-(1 / (B + s * κ))) := by
    intro s
    have hos := ho s
    have hinv : 1 / (1 + 1 / o s) = o s / (1 + o s) := by field_simp; ring
    have hu : 1 / (B + s * κ) ≤ o s / (1 + o s) := by
      rw [← hinv]
      exact one_div_le_one_div_of_le (by have := one_div_pos.2 hos; linarith)
        (by linarith [hlin s])
    have h1 : 1 / (1 + o s) = 1 - o s / (1 + o s) := by field_simp; ring
    calc 1 / (1 + o s) = 1 - o s / (1 + o s) := h1
      _ ≤ exp (-(o s / (1 + o s))) := by linarith [add_one_le_exp (-(o s / (1 + o s)))]
      _ ≤ exp (-(1 / (B + s * κ))) := exp_le_exp.2 (by linarith)
  have hsum : Tendsto (fun n => ∑ s ∈ range n, 1 / (B + s * κ)) atTop atTop := by
    have h := tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop
      (one_div_pos.2 (by linarith : 0 < B + κ))
    refine tendsto_atTop_mono (fun n => ?_) h
    rw [mul_sum]
    refine sum_le_sum fun s _ => ?_
    have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    rw [one_div_mul_one_div]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  refine squeeze_zero (fun n => prod_nonneg fun s _ => (one_div_pos.2 (by linarith [ho s])).le)
    (fun n => ?_) (tendsto_exp_neg_atTop_nhds_zero.comp hsum)
  calc ∏ s ∈ range n, 1 / (1 + o s) ≤ ∏ s ∈ range n, exp (-(1 / (B + s * κ))) :=
        prod_le_prod₀ (fun s _ => (one_div_pos.2 (by linarith [ho s])).le) fun s _ => hp s
    _ = exp (-∑ s ∈ range n, 1 / (B + s * κ)) := by rw [← exp_sum, sum_neg_distrib]

-- The run from the start.
private theorem run_prob_nil {step : (ι → ℝ) → ι → ι → ℝ} {θ₀ : ι → ℝ}
    (hP : DrawsFromSoftmax P A step θ₀) (a : ι) (n : ℕ) :
    P.real {ω | ∀ t < n, A t ω = a} = ∏ t ∈ range n, softmax ((fun θ => step θ a)^[t] θ₀) a := by
  have h := run_prob hP [] a n
  rw [setOf_ofFn_congr (m₂ := n) (by simp)] at h
  simp only [List.nil_append, List.length_nil, List.foldl_nil] at h
  rw [setOf_forall_lt, h]
  have : {ω | List.ofFn (fun t : Fin 0 => A t ω) = []} = Set.univ := by ext; simp
  rw [this, probReal_univ, one_mul]

/-- **For measurable answers drawn from the softmax of their own logits under a probability measure,
the first $n$ answers are all $a$ with probability $\prod_{t < n} p_t$, where $p_t$ is the
probability of $a$ after $t$ updates with $a$, and the answer is $a$ at every time with probability
$\lim_{n \to \infty} \prod_{t < n} p_t$.** Let $P$ be a probability measure on a measurable space
$\Omega$ and $A_0, A_1, \dots$ functions from $\Omega$ to a finite set of answers. For a finite list
$l = (l_0, \dots, l_{m-1})$ of answers let $H_l = \{A_0 = l_0, \dots, A_{m-1} = l_{m-1}\}$, let
$\theta_l$ be the logits obtained from real start logits $\theta_0$ by the updates $\theta \mapsto
u(\theta, c)$, for a map $u$ from logits and answers to logits, with $l_0, \dots, l_{m-1}$ in turn,
and let $\pi_\theta(c) = e^{\theta(c)}/\sum_{c'} e^{\theta(c')}$ for logits $\theta$ and an answer
$c$. Assume that every $A_t$ is measurable for a σ-algebra on the answers in which every single
answer is measurable, and that $P(H_l \cap \{A_m = c\}) = P(H_l)\,\pi_{\theta_l}(c)$ for every such
list $l$ and every answer $c$. Fix an answer $a$, let $\theta^{(0)} = \theta_0$, $\theta^{(t+1)} =
u(\theta^{(t)}, a)$ and $p_t = \pi_{\theta^{(t)}}(a)$. Then:

1. $P(A_t = a \text{ for all } t < n) = \prod_{t < n} p_t$ for every $n \ge 0$, the empty product
   being $1$;
2. $\prod_{t < n} p_t$ tends to $P(A_t = a \text{ for all } t)$ as $n \to \infty$.

Source: for the sampled natural policy gradient and the sampled softmax policy gradient, both with
the on-policy importance-weighted estimate and without a baseline, the probability of a run of one
answer is the product of its probabilities along the run in the proofs of Theorems 3(ii) and 7 of J.
Mei, B. Dai, C. Xiao, Cs. Szepesvári and D. Schuurmans, *Understanding the Effect of Stochasticity
in Policy Optimization*, NeurIPS 2021 (not read; unverified). Derived here: the formula for any
update, and item 2, with their proofs. -/
theorem same_answer_probability [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (hA : ∀ t, Measurable (A t)) {step : (ι → ℝ) → ι → ι → ℝ} {θ₀ : ι → ℝ}
    (hP : DrawsFromSoftmax P A step θ₀) (a : ι) :
    (∀ n, P.real {ω | ∀ t < n, A t ω = a} =
      ∏ t ∈ range n, softmax ((fun θ => step θ a)^[t] θ₀) a) ∧
    Tendsto (fun n => ∏ t ∈ range n, softmax ((fun θ => step θ a)^[t] θ₀) a) atTop
      (𝓝 (P.real {ω | ∀ t, A t ω = a})) := by
  refine ⟨run_prob_nil hP a, ?_⟩
  have hmeas : ∀ n, MeasurableSet {ω | ∀ t < n, A t ω = a} := by
    intro n
    have : {ω | ∀ t < n, A t ω = a} = ⋂ t, ⋂ (_ : t < n), A t ⁻¹' {a} := by ext; simp
    rw [this]
    exact MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ =>
      hA t (measurableSet_singleton a)
  have hanti : Antitone fun n => {ω | ∀ t < n, A t ω = a} :=
    fun m n hmn ω hω t ht => hω t (lt_of_lt_of_le ht hmn)
  have hinter : (⋂ n, {ω | ∀ t < n, A t ω = a}) = {ω | ∀ t, A t ω = a} := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h t => h (t + 1) t (Nat.lt_succ_self t), fun h n t _ => h t⟩
  have hlim := tendsto_measure_iInter_atTop (μ := P) (fun n => (hmeas n).nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  rw [hinter] at hlim
  have := (ENNReal.tendsto_toReal (measure_ne_top P _)).comp hlim
  refine this.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [← run_prob_nil hP a n]
  rfl

variable [DecidableEq ι]

-- The odds against the answer `a` under the logits `θ`.
private noncomputable def odds (θ : ι → ℝ) (a : ι) : ℝ := ∑ c ∈ univ.erase a, exp (θ c - θ a)

private theorem odds_nonneg (θ : ι → ℝ) (a : ι) : 0 ≤ odds θ a :=
  sum_nonneg fun _ _ => (exp_pos _).le

private theorem odds_pos [Nontrivial ι] (θ : ι → ℝ) (a : ι) : 0 < odds θ a := by
  obtain ⟨c, hc⟩ := exists_ne a
  exact sum_pos (fun _ _ => exp_pos _) ⟨c, mem_erase.2 ⟨hc, mem_univ c⟩⟩

-- The probability of an answer from the odds against it.
private theorem softmax_eq_odds (θ : ι → ℝ) (a : ι) : softmax θ a = 1 / (1 + odds θ a) := by
  have hsum : ∑ c, exp (θ c) = exp (θ a) * (1 + odds θ a) := by
    rw [← add_sum_erase _ _ (mem_univ a), odds, mul_add, mul_one, mul_sum]
    congr 1
    refine sum_congr rfl fun c _ => ?_
    rw [← exp_add]
    congr 1
    ring
  have h1 : 0 < 1 + odds θ a := by linarith [odds_nonneg θ a]
  rw [softmax, hsum]
  field_simp

-- The weighted update multiplies the odds against the drawn answer by a factor.
private theorem odds_weightedStep (r : ι → ℝ) (b η : ℝ) (θ : ι → ℝ) (a : ι) :
    odds (weightedStep r b η θ a) a = exp (-(η * (r a - b) / softmax θ a)) * odds θ a := by
  rw [odds, odds, mul_sum]
  refine sum_congr rfl fun c hc => ?_
  have hca : c ≠ a := (mem_erase.1 hc).1
  simp only [weightedStep, Function.update_self, Function.update_of_ne hca]
  rw [← exp_add]
  congr 1
  ring

-- Along repeated weighted updates with the same answer above the baseline, the odds against it
-- decrease at least geometrically.
private theorem odds_weighted_iterate_le {r : ι → ℝ} {b η : ℝ} (θ₀ : ι → ℝ) {a : ι}
    (hδ : 0 < η * (r a - b)) (s : ℕ) :
    odds ((fun θ => weightedStep r b η θ a)^[s] θ₀) a ≤
      exp (-(η * (r a - b))) ^ s * odds θ₀ a := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply', odds_weightedStep]
    set θ := (fun θ => weightedStep r b η θ a)^[s] θ₀
    have hp := softmax_pos' θ a
    have hp1 := softmax_le_one θ a
    have hle : η * (r a - b) ≤ η * (r a - b) / softmax θ a := by
      rw [le_div_iff₀ hp]
      nlinarith
    calc exp (-(η * (r a - b) / softmax θ a)) * odds θ a
        ≤ exp (-(η * (r a - b))) * (exp (-(η * (r a - b))) ^ s * odds θ₀ a) :=
          mul_le_mul (exp_le_exp.2 (by linarith)) ih (odds_nonneg _ _) (exp_pos _).le
      _ = exp (-(η * (r a - b))) ^ (s + 1) * odds θ₀ a := by ring

-- After a plain update with the answer `a`, the inverse odds against `a` grow by at most a
-- constant.
private theorem inv_odds_plainStep_le [Nontrivial ι] (r : ι → ℝ) (b η : ℝ) (θ : ι → ℝ) (a : ι) :
    1 / odds (plainStep r b η θ a) a ≤ 1 / odds θ a + (exp (2 * |η * (r a - b)|) - 1) := by
  set δ := η * (r a - b) with hδ
  set p := softmax θ a with hp
  have ho := odds_pos θ a
  have hoθ : 0 < 1 + odds θ a := by linarith
  have hu : 1 - p = odds θ a / (1 + odds θ a) := by
    rw [hp, softmax_eq_odds]; field_simp; ring
  have hκ : 0 ≤ exp (2 * |δ|) - 1 := by
    linarith [one_le_exp (by positivity : (0 : ℝ) ≤ 2 * |δ|)]
  -- The new odds, term by term.
  have hnew : odds (plainStep r b η θ a) a =
      ∑ c ∈ univ.erase a, exp (θ c - θ a) * exp (-(δ * (softmax θ c + (1 - p)))) := by
    rw [odds]
    refine sum_congr rfl fun c hc => ?_
    have hca : c ≠ a := (mem_erase.1 hc).1
    simp only [plainStep, hca, ↓reduceIte]
    rw [← exp_add]
    congr 1
    ring
  -- Each other answer has probability at most `1 - p`.
  have hother : ∀ c ∈ univ.erase a, softmax θ c ≤ 1 - p := by
    intro c hc
    have hs := sum_softmax θ
    rw [← add_sum_erase _ _ (mem_univ a)] at hs
    have := single_le_sum (fun c _ => (softmax_pos' θ c).le) hc
    linarith
  have hp1 : 1 - p ≥ 0 := by linarith [softmax_le_one θ a]
  have hnew_pos : 0 < odds (plainStep r b η θ a) a := odds_pos _ a
  rcases le_or_gt 0 δ with hδ0 | hδ0
  · -- A nonnegative advantage: the odds shrink by at most `exp (-2 δ (1 - p))`.
    have hge : exp (-(2 * δ * (1 - p))) * odds θ a ≤ odds (plainStep r b η θ a) a := by
      rw [hnew, odds, mul_sum]
      refine sum_le_sum fun c hc => ?_
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (exp_pos _).le
      nlinarith [hother c hc]
    have hconv : exp (2 * δ * (1 - p)) ≤ 1 + (1 - p) * (exp (2 * δ) - 1) := by
      have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (2 * δ))
        (by linarith [softmax_pos' θ a] : (0 : ℝ) ≤ p) hp1 (by ring : p + (1 - p) = 1)
      simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at h
      calc exp (2 * δ * (1 - p)) = exp ((1 - p) * (2 * δ)) := by ring_nf
        _ ≤ p + (1 - p) * exp (2 * δ) := h
        _ = 1 + (1 - p) * (exp (2 * δ) - 1) := by ring
    have habs : |δ| = δ := abs_of_nonneg hδ0
    rw [habs]
    calc 1 / odds (plainStep r b η θ a) a ≤ 1 / (exp (-(2 * δ * (1 - p))) * odds θ a) :=
          one_div_le_one_div_of_le (by positivity) hge
      _ = exp (2 * δ * (1 - p)) / odds θ a := by
          rw [exp_neg]; field_simp
      _ ≤ (1 + (1 - p) * (exp (2 * δ) - 1)) / odds θ a := by gcongr
      _ = 1 / odds θ a + p * (exp (2 * δ) - 1) := by
          rw [hu, hp, softmax_eq_odds]; field_simp
      _ ≤ 1 / odds θ a + (exp (2 * δ) - 1) := by
          have hκ' : 0 ≤ exp (2 * δ) - 1 := by rw [← habs]; exact hκ
          nlinarith [softmax_le_one θ a]
  · -- A negative advantage: the odds do not shrink.
    have hge : odds θ a ≤ odds (plainStep r b η θ a) a := by
      rw [hnew, odds]
      refine sum_le_sum fun c hc => ?_
      have h1 : 1 ≤ exp (-(δ * (softmax θ c + (1 - p)))) :=
        one_le_exp (by nlinarith [softmax_pos' θ c])
      nlinarith [exp_pos (θ c - θ a)]
    have := one_div_le_one_div_of_le ho hge
    linarith

/-- **For measurable answers drawn from the softmax of their own logits with the weighted update, a
step $\eta > 0$ and an answer $a$ of reward above the baseline, the answer is $a$ at every time with
probability at least $\pi_{\theta_0}(a) \exp(-C_0 q/(1 - q)) > 0$, where
$C_0 = \sum_{c \ne a} e^{\theta_0(c) - \theta_0(a)}$ and $q = e^{-\eta (r(a) - b)}$, and on this
event the probability of $a$ tends to $1$.** Let $P$ be a probability measure on a measurable space
$\Omega$ and $A_0, A_1, \dots$ functions from $\Omega$ to a finite set of answers. For a finite list
$l = (l_0, \dots, l_{m-1})$ of answers let $H_l = \{A_0 = l_0, \dots, A_{m-1} = l_{m-1}\}$, let
$\theta_l$ be the logits obtained from real start logits $\theta_0$ by the weighted updates
$\theta \mapsto \theta + \eta (r(c) - b) e_c/\pi_\theta(c)$, for real rewards $r$, a real baseline
$b$, a real step $\eta$ and $e_c$ the indicator of the answer $c$, with $l_0, \dots, l_{m-1}$ in
turn, and let $\pi_\theta(c) = e^{\theta(c)}/\sum_{c'} e^{\theta(c')}$ for logits $\theta$ and an
answer $c$. Assume that $P(H_l \cap \{A_m = c\}) = P(H_l)\,\pi_{\theta_l}(c)$ for every such list
$l$ and every answer $c$. Let $\eta > 0$, assume that every $A_t$ is measurable for a σ-algebra on
the answers in which every single answer is measurable, let $a$ be an answer with $r(a) > b$, and
put $C_0 = \sum_{c \ne a} e^{\theta_0(c) - \theta_0(a)}$ and $q = e^{-\eta (r(a) - b)}$. Then:

1. $P(A_t = a \text{ for all } t) \ge \pi_{\theta_0}(a) \exp(-C_0 q/(1 - q))$;
2. $P(A_t = a \text{ for all } t) > 0$;
3. for every $\omega \in \Omega$ with $A_t(\omega) = a$ for all $t$, the probability
   $\pi_{\theta_{l(t)}}(a)$ tends to $1$ as $t \to \infty$, where
   $l(t) = (A_0(\omega), \dots, A_{t-1}(\omega))$.

Source: for $b = 0$ and rewards in $(0, 1]$, items 2 and 3 are Theorem 3(ii) of J. Mei, B. Dai, C.
Xiao, Cs. Szepesvári and D. Schuurmans, *Understanding the Effect of Stochasticity in Policy
Optimization*, NeurIPS 2021, p. 5, proved in its appendix, in the second part of the proof of that
theorem (not read; unverified), for the sampled natural policy gradient with the on-policy
importance-weighted estimate $\theta \mapsto \theta + \eta\, r(a)\, e_a/\pi_\theta(a)$, by the same
product bound $\exp(-C_0 q^t)$; that theorem extends Proposition 1 of W. Chung, V. Thomas, M. C.
Machado and N. Le Roux, *Beyond Variance Reduction: Understanding the True Impact of Baselines on
Policy Optimization*, ICML 2021, p. 5 (not read; unverified), for two answers. Derived here: real
rewards and baselines of any sign, and the explicit bound of item 1, with their proofs. -/
theorem weighted_update_commits [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (hA : ∀ t, Measurable (A t)) {r : ι → ℝ} {b η : ℝ} {θ₀ : ι → ℝ}
    (hP : DrawsFromSoftmax P A (weightedStep r b η) θ₀) (hη : 0 < η) {a : ι} (ha : b < r a) :
    softmax θ₀ a * exp (-((∑ c ∈ univ.erase a, exp (θ₀ c - θ₀ a)) *
        exp (-(η * (r a - b))) / (1 - exp (-(η * (r a - b)))))) ≤
      P.real {ω | ∀ t, A t ω = a} ∧
    0 < P.real {ω | ∀ t, A t ω = a} ∧
    ∀ ω, (∀ t, A t ω = a) →
      Tendsto (fun t => softmax ((List.ofFn fun s : Fin t => A s ω).foldl
        (weightedStep r b η) θ₀) a) atTop (𝓝 1) := by
  have hδ : 0 < η * (r a - b) := mul_pos hη (by linarith)
  set q := exp (-(η * (r a - b))) with hq
  set C₀ := ∑ c ∈ univ.erase a, exp (θ₀ c - θ₀ a) with hC₀
  have hq0 : 0 < q := exp_pos _
  have hq1 : q < 1 := by rw [hq, ← exp_zero]; exact exp_lt_exp.2 (by linarith)
  have hC0 : 0 ≤ C₀ := odds_nonneg θ₀ a
  set p := fun s => softmax ((fun θ => weightedStep r b η θ a)^[s] θ₀) a with hp
  -- Each probability along the run is at least `exp (-C₀ q ^ s)`.
  have hps : ∀ s, exp (-(C₀ * q ^ s)) ≤ p s := by
    intro s
    have ho := odds_weighted_iterate_le θ₀ hδ s
    rw [hp]
    dsimp only
    rw [softmax_eq_odds, exp_neg, ← one_div]
    have h0 : 0 ≤ odds ((fun θ => weightedStep r b η θ a)^[s] θ₀) a := odds_nonneg _ _
    calc 1 / exp (C₀ * q ^ s) ≤ 1 / (1 + C₀ * q ^ s) :=
          one_div_le_one_div_of_le (by positivity) (by linarith [add_one_le_exp (C₀ * q ^ s)])
      _ ≤ _ := one_div_le_one_div_of_le (by linarith) (by
          have ho' : _ ≤ q ^ s * C₀ := ho
          linarith)
  have hbound : ∀ n, softmax θ₀ a * exp (-(C₀ * q / (1 - q))) ≤ ∏ s ∈ range (n + 1), p s := by
    intro n
    have hp0 : p 0 = softmax θ₀ a := rfl
    rw [prod_range_succ', hp0, mul_comm _ (softmax θ₀ a)]
    refine mul_le_mul_of_nonneg_left ?_ (softmax_pos' θ₀ a).le
    calc exp (-(C₀ * q / (1 - q))) ≤ exp (-∑ s ∈ range n, C₀ * q ^ (s + 1)) := by
          refine exp_le_exp.2 (neg_le_neg ?_)
          rw [← mul_sum]
          have hgeom := geom_sum_mul_neg q n
          have hsum : ∑ s ∈ range n, q ^ (s + 1) = q * ∑ s ∈ range n, q ^ s := by
            rw [mul_sum]; exact sum_congr rfl fun s _ => by ring
          rw [hsum, mul_div_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hC0
          rw [le_div_iff₀ (by linarith), mul_assoc, hgeom]
          nlinarith [pow_pos hq0 n]
      _ = ∏ s ∈ range n, exp (-(C₀ * q ^ (s + 1))) := by rw [← exp_sum, sum_neg_distrib]
      _ ≤ ∏ s ∈ range n, p (s + 1) :=
          prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun s _ => hps (s + 1)
  obtain ⟨-, hlim⟩ := same_answer_probability hA hP a
  have hge : softmax θ₀ a * exp (-(C₀ * q / (1 - q))) ≤ P.real {ω | ∀ t, A t ω = a} := by
    refine ge_of_tendsto hlim (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact hbound m
  refine ⟨hge, lt_of_lt_of_le (mul_pos (softmax_pos' θ₀ a) (exp_pos _)) hge, ?_⟩
  intro ω hω
  have hlist : ∀ t, List.ofFn (fun s : Fin t => A s ω) = List.replicate t a := by
    intro t
    rw [← List.ofFn_const, List.ofFn_inj]
    funext s
    exact hω s
  have hrw : ∀ t, softmax ((List.ofFn fun s : Fin t => A s ω).foldl (weightedStep r b η) θ₀) a =
      1 / (1 + odds ((fun θ => weightedStep r b η θ a)^[t] θ₀) a) := by
    intro t
    rw [hlist, ← List.nil_append (List.replicate t a), foldl_append_replicate, softmax_eq_odds]
    rfl
  simp only [hrw]
  have ho : Tendsto (fun t => odds ((fun θ => weightedStep r b η θ a)^[t] θ₀) a) atTop (𝓝 0) := by
    refine squeeze_zero (fun t => odds_nonneg _ _) (odds_weighted_iterate_le θ₀ hδ) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const (odds θ₀ a)
  have := ((tendsto_const_nhds (x := (1 : ℝ))).add ho).inv₀ (by norm_num : (1 : ℝ) + 0 ≠ 0)
  simpa using this

/-- **For answers drawn from the softmax of their own logits with the weighted update, a step
$\eta \ge 0$ and at least two answers, an answer $a$ of reward at most the baseline is drawn at
every time from a time $T$ on with probability $0$, for every $T$.** Let $P$ be a probability
measure on a measurable space $\Omega$ and $A_0, A_1, \dots$ functions from $\Omega$ to a finite set
of answers. For a finite list $l = (l_0, \dots, l_{m-1})$ of answers let
$H_l = \{A_0 = l_0, \dots, A_{m-1} = l_{m-1}\}$, let $\theta_l$ be the logits obtained from real
start logits $\theta_0$ by the weighted updates
$\theta \mapsto \theta + \eta (r(c) - b) e_c/\pi_\theta(c)$, for real rewards $r$, a real baseline
$b$, a real step $\eta$ and $e_c$ the indicator of the answer $c$, with $l_0, \dots, l_{m-1}$ in
turn, and let $\pi_\theta(c) = e^{\theta(c)}/\sum_{c'} e^{\theta(c')}$ for logits $\theta$ and an
answer $c$. Assume that $P(H_l \cap \{A_m = c\}) = P(H_l)\,\pi_{\theta_l}(c)$ for every such list
$l$ and every answer $c$. Let $\eta \ge 0$, assume that there are at least two answers, and let $a$
be an answer with $r(a) \le b$. Then $P(A_t = a \text{ for all } t \ge T) = 0$ for every $T \ge 0$.

When the answers are not measurable, the probability of a set is its outer measure.

Source: derived here. The effect of the baseline on the convergence of sampled policy gradient
methods is studied in W. Chung, V. Thomas, M. C. Machado and N. Le Roux, *Beyond Variance Reduction:
Understanding the True Impact of Baselines on Policy Optimization*, ICML 2021 (not read;
unverified); related results with a baseline between the two best rewards are its Proposition 6 (not
read; unverified) and Theorem 8 of J. Mei, B. Dai, C. Xiao, Cs. Szepesvári and D. Schuurmans,
*Understanding the Effect of Stochasticity in Policy Optimization*, NeurIPS 2021 (not read;
unverified). -/
theorem weighted_update_below_baseline [Nontrivial ι] {r : ι → ℝ} {b η : ℝ} {θ₀ : ι → ℝ}
    (hP : DrawsFromSoftmax P A (weightedStep r b η) θ₀) (hη : 0 ≤ η) {a : ι} (ha : r a ≤ b)
    (T : ℕ) : P.real {ω | ∀ t ≥ T, A t ω = a} = 0 := by
  refine prob_eventually_eq_zero hP a T fun θ => ?_
  have hδ : η * (r a - b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hη (by linarith)
  have hmono : ∀ s, odds θ a ≤ odds ((fun θ' => weightedStep r b η θ' a)^[s] θ) a := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Function.iterate_succ_apply', odds_weightedStep]
      set θ' := (fun θ' => weightedStep r b η θ' a)^[s] θ
      have hp := softmax_pos' θ' a
      have h1 : 1 ≤ exp (-(η * (r a - b) / softmax θ' a)) :=
        one_le_exp (neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg hδ hp.le))
      nlinarith [odds_nonneg θ' a]
  refine tendsto_prod_of_le (c := 1 / (1 + odds θ a)) (fun s => (softmax_pos' _ _).le)
    (fun s => ?_) ?_
  · rw [softmax_eq_odds]
    exact one_div_le_one_div_of_le (by linarith [odds_pos θ a]) (by linarith [hmono s])
  · rw [div_lt_one (by linarith [odds_pos θ a])]
    linarith [odds_pos θ a]

omit [IsProbabilityMeasure P] in
/-- **For measurable answers drawn from the softmax of their own logits with the weighted update, as
the step grows the probability that the answer is $a$ at every time tends to $\pi_{\theta_0}(a)$ for
every answer $a$ of reward above the baseline, uniformly over the processes, and if every reward is
above the baseline the probability that the first answer is repeated at every time tends to $1$.**
Fix real rewards $r$ on a finite set of answers, a real baseline $b$, real start logits $\theta_0$
and a measurable space $\Omega$, and let $\pi_\theta(c) = e^{\theta(c)}/\sum_{c'} e^{\theta(c')}$
for logits $\theta$ and an answer $c$. For a real step $\eta$, a process with step $\eta$ is a
probability measure $P$ on $\Omega$ with functions $A_0, A_1, \dots$ from $\Omega$ to the answers
such that every $A_t$ is measurable for a σ-algebra on the answers in which every single answer is
measurable and $P(H_l \cap \{A_m = c\}) = P(H_l)\,\pi_{\theta_l}(c)$ for every finite list
$l = (l_0, \dots, l_{m-1})$ of answers and every answer $c$, where
$H_l = \{A_0 = l_0, \dots, A_{m-1} = l_{m-1}\}$ and $\theta_l$ is obtained from $\theta_0$ by the
weighted updates $\theta \mapsto \theta + \eta (r(c) - b) e_c/\pi_\theta(c)$ with
$l_0, \dots, l_{m-1}$ in turn, $e_c$ being the indicator of the answer $c$. Then:

1. for every answer $a$ with $r(a) > b$ and every $\varepsilon > 0$ there is a real $\eta_0$ such
   that $\pi_{\theta_0}(a) - \varepsilon \le P(A_t = a \text{ for all } t) \le \pi_{\theta_0}(a)$
   for every process with a step $\eta \ge \eta_0$;
2. if $r(c) > b$ for every answer $c$, then for every $\varepsilon > 0$ there is a real $\eta_0$
   such that $P(A_t = A_0 \text{ for all } t) \ge 1 - \varepsilon$ for every process with a step
   $\eta \ge \eta_0$.

Source: derived here. -/
theorem weighted_update_large_step [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (r : ι → ℝ) (b : ℝ) (θ₀ : ι → ℝ) :
    (∀ a, b < r a → ∀ ε > 0, ∃ η₀, ∀ η ≥ η₀, ∀ (P : Measure Ω) [IsProbabilityMeasure P]
      (A : ℕ → Ω → ι), (∀ t, Measurable (A t)) →
        DrawsFromSoftmax P A (weightedStep r b η) θ₀ →
        softmax θ₀ a - ε ≤ P.real {ω | ∀ t, A t ω = a} ∧
          P.real {ω | ∀ t, A t ω = a} ≤ softmax θ₀ a) ∧
    ((∀ a, b < r a) → ∀ ε > 0, ∃ η₀, ∀ η ≥ η₀, ∀ (P : Measure Ω) [IsProbabilityMeasure P]
      (A : ℕ → Ω → ι), (∀ t, Measurable (A t)) →
        DrawsFromSoftmax P A (weightedStep r b η) θ₀ →
        1 - ε ≤ P.real {ω | ∀ t, A t ω = A 0 ω}) := by
  -- The bound of the weighted theorem tends to the first probability as the step grows.
  have hlim : ∀ a, b < r a → Tendsto (fun η => softmax θ₀ a *
      exp (-((∑ c ∈ univ.erase a, exp (θ₀ c - θ₀ a)) * exp (-(η * (r a - b))) /
        (1 - exp (-(η * (r a - b))))))) atTop (𝓝 (softmax θ₀ a)) := by
    intro a ha
    have hq : Tendsto (fun η => exp (-(η * (r a - b)))) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const (by linarith))
    have h1 := ((tendsto_const_nhds (x := ∑ c ∈ univ.erase a, exp (θ₀ c - θ₀ a))).mul hq).div
      (tendsto_const_nhds.sub hq) (by norm_num : (1 : ℝ) - 0 ≠ 0)
    have h2 := tendsto_const_nhds (x := softmax θ₀ a) |>.mul
      ((continuous_exp.tendsto _).comp h1.neg)
    simpa using h2
  have hev : ∀ a, b < r a → ∀ ε > 0, ∀ᶠ η in atTop, ∀ (P : Measure Ω) [IsProbabilityMeasure P]
      (A : ℕ → Ω → ι), (∀ t, Measurable (A t)) →
        DrawsFromSoftmax P A (weightedStep r b η) θ₀ →
        softmax θ₀ a - ε ≤ P.real {ω | ∀ t, A t ω = a} ∧
          P.real {ω | ∀ t, A t ω = a} ≤ softmax θ₀ a := by
    intro a ha ε hε
    filter_upwards [(tendsto_order.1 (hlim a ha)).1 _ (by linarith : softmax θ₀ a - ε <
      softmax θ₀ a), eventually_gt_atTop 0] with η hη hη0
    intro P _ A hA hP
    refine ⟨hη.le.trans (weighted_update_commits hA hP hη0 ha).1, ?_⟩
    have h1 := (same_answer_probability hA hP a).1 1
    simp only [range_one, prod_singleton, Function.iterate_zero, id_eq] at h1
    calc P.real {ω | ∀ t, A t ω = a} ≤ P.real {ω | ∀ t < 1, A t ω = a} :=
          measureReal_mono fun ω h t _ => h t
      _ = softmax θ₀ a := h1
  refine ⟨fun a ha ε hε => eventually_atTop.1 (hev a ha ε hε), fun hall ε hε => ?_⟩
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨0, fun η _ P _ A _ _ => ?_⟩
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure P
    exact (IsEmpty.false (A 0 ω)).elim
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨η₀, hη₀⟩ := eventually_atTop.1
    (eventually_all.2 fun a => hev a (hall a) (ε / Fintype.card ι) (div_pos hε hcard))
  refine ⟨η₀, fun η hη P _ A hA hP => ?_⟩
  have hunion : {ω | ∀ t, A t ω = A 0 ω} = ⋃ a, {ω | ∀ t, A t ω = a} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun h => ⟨A 0 ω, h⟩, fun ⟨a, h⟩ t => (h t).trans (h 0).symm⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun a => {ω | ∀ t, A t ω = a}) := by
    intro a a' haa'
    refine Set.disjoint_left.2 fun ω h h' => haa' ?_
    exact (h 0).symm.trans (h' 0)
  have hmeas : ∀ a, MeasurableSet {ω | ∀ t, A t ω = a} := by
    intro a
    have : {ω | ∀ t, A t ω = a} = ⋂ t, A t ⁻¹' {a} := by ext; simp
    rw [this]
    exact MeasurableSet.iInter fun t => hA t (measurableSet_singleton a)
  rw [hunion, measureReal_iUnion_fintype hdisj hmeas]
  calc 1 - ε = ∑ a, (softmax θ₀ a - ε / Fintype.card ι) := by
        rw [sum_sub_distrib, sum_softmax, sum_const, card_univ, nsmul_eq_mul,
          mul_div_cancel₀ _ hcard.ne']
    _ ≤ ∑ a, P.real {ω | ∀ t, A t ω = a} :=
        sum_le_sum fun a _ => (hη₀ η hη a P A hA hP).1

/-- **For answers drawn from the softmax of their own logits with the plain update, every real step,
every real baseline and at least two answers, each answer is drawn at every time from a time $T$ on
with probability $0$, for every $T$, and with probability one at least two answers are drawn
infinitely often.** Let $P$ be a probability measure on a measurable space $\Omega$ and
$A_0, A_1, \dots$ functions from $\Omega$ to a finite set of answers. For a finite list
$l = (l_0, \dots, l_{m-1})$ of answers let $H_l = \{A_0 = l_0, \dots, A_{m-1} = l_{m-1}\}$, let
$\theta_l$ be the logits obtained from real start logits $\theta_0$ by the plain updates
$\theta \mapsto \theta + \eta (r(c) - b)(e_c - \pi_\theta)$, for real rewards $r$, a real baseline
$b$, a real step $\eta$ and $e_c$ the indicator of the answer $c$, with $l_0, \dots, l_{m-1}$ in
turn, and let $\pi_\theta(c) = e^{\theta(c)}/\sum_{c'} e^{\theta(c')}$ for logits $\theta$ and an
answer $c$. Assume that $P(H_l \cap \{A_m = c\}) = P(H_l)\,\pi_{\theta_l}(c)$ for every such list
$l$ and every answer $c$. Assume that there are at least two answers. Then:

1. $P(A_t = a \text{ for all } t \ge T) = 0$ for every answer $a$ and every $T \ge 0$;
2. for $P$-almost every $\omega \in \Omega$ there are answers $a \ne c$ such that $A_t(\omega) = a$
   for infinitely many $t$ and $A_t(\omega) = c$ for infinitely many $t$.

When the answers are not measurable, the probability of a set is its outer measure.

Source: for $b = 0$ and an answer $a$ with $r(a) > 0$, the product of the probabilities of $a$ along
a run of $a$ tends to $0$ by Theorem 7 and Lemma 18 of J. Mei, B. Dai, C. Xiao, Cs. Szepesvári and
D. Schuurmans, *Understanding the Effect of Stochasticity in Policy Optimization*, NeurIPS 2021 (not
read; unverified), for the sampled softmax policy gradient with the on-policy importance-weighted
estimate; the case $T = 0$ of item 1 rests on that limit. Derived here: real rewards and baselines
of any sign, every real step, the runs from any time $T$ on, and item 2, with their proofs. -/
theorem plain_update_never_commits [Nontrivial ι] {r : ι → ℝ} {b η : ℝ} {θ₀ : ι → ℝ}
    (hP : DrawsFromSoftmax P A (plainStep r b η) θ₀) :
    (∀ a T, P.real {ω | ∀ t ≥ T, A t ω = a} = 0) ∧
    ∀ᵐ ω ∂P, ∃ a c, a ≠ c ∧ (∃ᶠ t in atTop, A t ω = a) ∧ ∃ᶠ t in atTop, A t ω = c := by
  have h1 : ∀ a T, P.real {ω | ∀ t ≥ T, A t ω = a} = 0 := by
    intro a T
    refine prob_eventually_eq_zero hP a T fun θ => ?_
    have := tendsto_prod_of_inv_odds_le
      (o := fun s => odds ((fun θ' => plainStep r b η θ' a)^[s] θ) a)
      (κ := exp (2 * |η * (r a - b)|) - 1)
      (by linarith [one_le_exp (by positivity : (0 : ℝ) ≤ 2 * |η * (r a - b)|)])
      (fun s => odds_pos _ a) (fun s => by
        simp only [Function.iterate_succ_apply']
        exact inv_odds_plainStep_le r b η _ a)
    refine this.congr fun n => prod_congr rfl fun s _ => ?_
    rw [softmax_eq_odds]
  refine ⟨h1, ?_⟩
  have hnull : P (⋃ a, ⋃ T, {ω | ∀ t ≥ T, A t ω = a}) = 0 :=
    measure_iUnion_null fun a => measure_iUnion_null fun T =>
      (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (h1 a T)
  refine (measure_eq_zero_iff_ae_notMem.1 hnull).mono fun ω hω => ?_
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hω
  -- Some answer is drawn infinitely often.
  obtain ⟨a, ha⟩ : ∃ a, ∃ᶠ t in atTop, A t ω = a := by
    by_contra h
    simp only [not_exists, not_frequently] at h
    obtain ⟨t, ht⟩ := (eventually_all.2 h).exists
    exact ht (A t ω) rfl
  -- Some other answer is drawn infinitely often.
  have hne : ∃ᶠ t in atTop, A t ω ≠ a := by
    rw [frequently_atTop]
    intro T
    by_contra h
    push Not at h
    exact hω a T fun t ht => h t ht
  obtain ⟨c, hca, hc⟩ : ∃ c, c ≠ a ∧ ∃ᶠ t in atTop, A t ω = c := by
    by_contra h
    simp only [not_exists, not_and, not_frequently] at h
    have hev : ∀ᶠ t in atTop, ∀ c, c ≠ a → A t ω ≠ c :=
      eventually_all.2 fun c => by
        by_cases hc : c = a
        · exact Eventually.of_forall fun _ h => absurd hc h
        · exact (h c hc).mono fun _ ht _ => ht
    obtain ⟨t, ht1, ht2⟩ := (hne.and_eventually hev).exists
    exact ht2 (A t ω) ht1 rfl
  exact ⟨a, c, hca.symm, ha, hc⟩

end Cslib.MachineLearning.CommittingToOneAnswer
