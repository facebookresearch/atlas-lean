/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.KLRegularizedOptimalPolicy
public import CSLibExt.MachineLearning.SoftmaxBanditGradients
public import CSLibExt.MachineLearning.TokenLevelKL
import MathlibExt.InformationTheory.FiniteEntropy
import MathlibExt.Probability.FiniteProbability
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # A KL penalty in the loss or in the reward

An answer is written token by token by a policy, which is tuned to have a large mean reward while
staying close to a reference policy. The Kullback–Leibler penalty to the reference can be put in
the reward of every token, or, as in the token-level losses described in the first reference below,
in the loss of every token: the divergence of the next-token law at the prefixes that were sampled,
without its effect on the later prefixes. The first maximizes $\mathbb E\, r - \beta\, \mathrm{KL}$
over the laws of answers. Where does the second lead?

Let $V$ be a finite vocabulary, answers sequences of $T$ tokens, $\mathrm{ref}$ a reference policy,
$r$ a reward of the whole answer and $\beta > 0$. For a policy $\pi$ and a prefix $h$, $Q^\pi(h, v)$
is the mean reward when the next token is $v$ and $\pi$ writes the rest of the answer. The update
with the penalty in the loss moves the next-token law at $h$ along the gradient, in its logits, of
the expected next-token reward $\sum_v \pi(v \mid h)\, Q^\pi(h, v)$ minus
$\beta\, \mathrm{KL}(\pi(\cdot \mid h) \,\|\, \mathrm{ref}(\cdot \mid h))$, holding $Q^\pi$ fixed.

* `prefixValue`: the mean reward of an answer started with a given prefix, when the policy writes
  the rest.
* `IsLossFixedPoint`: the policies whose next-token law at every prefix $h$ is proportional to
  $\mathrm{ref}(v \mid h)\, e^{Q^\pi(h, v)/\beta}$.
* `existsUnique_isLossFixedPoint`: there is exactly one such choice of next-token laws at the
  prefixes of length less than $T$, computed from the last token backwards, and for $\beta > 0$ the
  update leaves a next-token law unchanged, at a prefix where the reference is positive, exactly
  when it has this form.
* `objective_eq_log_partitionFunction_sub_klDiv`: the objective of a policy is the best value
  $\beta \log Z$ minus $\beta$ times the divergence of its law of answers from the best law $\pi^*$,
  proportional to $\mathrm{ref}(o)\, e^{r(o)/\beta}$; so the fixed point $\pi^\circ$ loses
  $\beta\, \mathrm{KL}(\pi^\circ \,\|\, \pi^*)$, and nothing for answers of one token.
* `lossFixedPoint_example`: for two tokens, the two penalties can prefer opposite first tokens, and
  the fixed point can have a smaller objective than the reference itself.

**Reading.** The penalty in the loss does not see that a token leads to prefixes where the policy
will have to move far from the reference: in the example, the first token $A$ leads to a prefix
where a right answer is rare under the reference. The fixed point moves there to a right answer with
probability $1/2$ and pays a large divergence, which the penalty in the loss does not count when it
chooses the first token. The penalty belongs in the return. For $N = 10^8$ and $c = 1/4$ the
objective of the fixed point is at most $1/20$, that of the reference more than $1/8$ and the best
value more than $1/5$. Nothing is claimed on sampled gradients, on shared parameters or on real
models.

## References

* [Y. Tang and R. Munos, *On a few pitfalls in KL divergence gradient estimation for RL*,
  arXiv:2506.09477, 2025, Section 4.1 and Appendix D][tang2025pitfalls]
* R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference
  Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023 (not read; unverified)
* M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos, *A
  General Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS 2024 (not
  read; unverified)
-/

@[expose] public section

open MeasureTheory InformationTheory Finset
open Real (log exp softmax)
open scoped ENNReal
open Cslib.MachineLearning.KLRegularizedReward Cslib.MachineLearning.TokenLevelKL

namespace Cslib.MachineLearning.TokenPenaltyInLoss

variable {V : Type*} [Fintype V]

/-- **Mean reward of an answer started with a prefix.** Let $V$ be a finite vocabulary, $T$ a number
of tokens, $r$ a real reward of the answers, which are the sequences of $T$ tokens, and $\pi$ a
policy, giving every prefix $h$, a sequence of tokens, a next-token law $\pi(\cdot \mid h)$. For a
prefix $h$ of length $t$, the value $W^\pi(h)$ is the mean reward when $\pi$ writes the rest of the
answer:

1. $W^\pi(o) = r(o)$ for an answer $o$;
2. $W^\pi(h) = \sum_v \pi(v \mid h)\, W^\pi(hv)$ for $t < T$, where $hv$ is $h$ followed by $v$;
3. $W^\pi(h) = 0$ for $t > T$.

The mean reward when the next token after $h$ is $v$ is $Q^\pi(h, v) = W^\pi(hv)$.

Source: introduced here. -/
noncomputable def prefixValue (π : (t : ℕ) → (Fin t → V) → PMF V) {T : ℕ}
    (r : (Fin T → V) → ℝ) {t : ℕ} (h : Fin t → V) : ℝ :=
  if _ht : t < T then ∑ v, (π t h v).toReal * prefixValue π r (Fin.snoc (α := fun _ ↦ V) h v)
  else if ht' : t = T then r fun i ↦ h (Fin.cast ht'.symm i) else 0
termination_by T - t

/-- **Fixed points of the penalty in the loss.** Let $V$ be a finite vocabulary and $T$ a number of
tokens. An answer is a sequence of $T$ tokens, a prefix of length $t$ is a sequence $h$ of $t$
tokens, and a policy $\pi$ gives every prefix $h$ a next-token law $\pi(\cdot \mid h)$, a
probability mass function on $V$; the law of answers of $\pi$ draws each token from the next-token
law at the prefix written before it. Let $\mathrm{ref}$ be a reference policy, $r(o)$ a real reward
of the whole answer $o$ and $\beta$ a real number. For a prefix $h$ of length $t < T$ and a token
$v$, $Q^\pi(h, v)$ is the mean reward when the next token is $v$ and $\pi$ writes the rest of the
answer. For such a prefix let

$$G_\pi(v \mid h) = \frac{\mathrm{ref}(v \mid h)\, e^{Q^\pi(h, v)/\beta}}
  {\sum_{w} \mathrm{ref}(w \mid h)\, e^{Q^\pi(h, w)/\beta}},$$

with the convention $u/0 = 0$, so that $G_\pi(\cdot \mid h) = \mathrm{ref}(\cdot \mid h)$ for
$\beta = 0$. A fixed point of the penalty in the loss is a policy $\pi$ with
$\pi(\cdot \mid h) = G_\pi(\cdot \mid h)$ at every prefix $h$ of length less than $T$. The prefixes
of length at least $T$ are not part of answers, and nothing is required there.

Source: introduced here. The penalty in the loss of every token is the token-level loss described in
[Y. Tang and R. Munos, *On a few pitfalls in KL divergence gradient estimation for RL*,
arXiv:2506.09477, 2025, Section 4.1 and Appendix D][tang2025pitfalls], which gives only a part of
the gradient of the divergence of the sequences. -/
def IsLossFixedPoint (πref π : (t : ℕ) → (Fin t → V) → PMF V) {T : ℕ}
    (r : (Fin T → V) → ℝ) (β : ℝ) : Prop :=
  ∀ t < T, ∀ h : Fin t → V, π t h =
    optimalPolicy (fun p : (Fin t → V) × V ↦ prefixValue π r (Fin.snoc (α := fun _ ↦ V) p.1 p.2))
      (πref t) β h

/-! ### Values of prefixes -/

omit [Fintype V] in
-- The value of a prefix shorter than the answer: the mean of the values of its extensions.
private theorem prefixValue_of_lt (π : (t : ℕ) → (Fin t → V) → PMF V) {T : ℕ}
    (r : (Fin T → V) → ℝ) {t : ℕ} (h : Fin t → V) (ht : t < T) [Fintype V] :
    prefixValue π r h =
      ∑ v, (π t h v).toReal * prefixValue π r (Fin.snoc (α := fun _ ↦ V) h v) := by
  rw [prefixValue]
  simp only [ht, ↓reduceDIte]

-- The value of a whole answer is its reward.
private theorem prefixValue_self (π : (t : ℕ) → (Fin t → V) → PMF V) {T : ℕ}
    (r : (Fin T → V) → ℝ) (o : Fin T → V) : prefixValue π r o = r o := by
  rw [prefixValue]
  simp only [lt_irrefl, ↓reduceDIte]
  rfl

-- The value of a prefix depends only on the next-token laws at prefixes at least as long.
private theorem prefixValue_congr {π π' : (t : ℕ) → (Fin t → V) → PMF V} {T : ℕ}
    (r : (Fin T → V) → ℝ) {t : ℕ}
    (hπ : ∀ s, t ≤ s → s < T → ∀ h : Fin s → V, π s h = π' s h) (h : Fin t → V) :
    prefixValue π r h = prefixValue π' r h := by
  -- Induction on the number `T - t` of tokens still to be written.
  suffices H : ∀ k t, T - t = k → (∀ s, t ≤ s → s < T → ∀ h : Fin s → V, π s h = π' s h) →
      ∀ h : Fin t → V, prefixValue π r h = prefixValue π' r h from H _ t rfl hπ h
  intro k
  induction k with
  | zero =>
    intro t hk _ h
    have ht : ¬ t < T := by omega
    rw [prefixValue, prefixValue]
    simp only [ht, ↓reduceDIte]
  | succ k ih =>
    intro t hk hπ h
    rw [prefixValue_of_lt π r h (by omega), prefixValue_of_lt π' r h (by omega),
      hπ t le_rfl (by omega) h]
    refine sum_congr rfl fun v _ ↦ ?_
    rw [ih (t + 1) (by omega) (fun s hs hsT h ↦ hπ s (by omega) hsT h)]

-- The next-token rewards at a prefix of length `t`: the values of its extensions.
private noncomputable abbrev nextValue (π : (t : ℕ) → (Fin t → V) → PMF V) {T : ℕ}
    (r : (Fin T → V) → ℝ) (t : ℕ) : (Fin t → V) × V → ℝ :=
  fun p ↦ prefixValue π r (Fin.snoc (α := fun _ ↦ V) p.1 p.2)

-- A policy satisfying the fixed-point condition at the prefixes of length at least `T - k`, for
-- every `k ≤ T`, by backward induction.
private theorem exists_fixed_from (πref : (t : ℕ) → (Fin t → V) → PMF V) {T : ℕ}
    (r : (Fin T → V) → ℝ) (β : ℝ) :
    ∀ k ≤ T, ∃ π : (t : ℕ) → (Fin t → V) → PMF V, ∀ t, T - k ≤ t → t < T →
      ∀ h : Fin t → V, π t h = optimalPolicy (nextValue π r t) (πref t) β h := by
  intro k
  induction k with
  | zero => exact fun _ ↦ ⟨πref, fun t ht htT ↦ absurd htT (by omega)⟩
  | succ k ih =>
    intro hk
    obtain ⟨π, hπ⟩ := ih (by omega)
    -- Change the next-token laws at the prefixes of length `T - k - 1` only.
    let π' : (t : ℕ) → (Fin t → V) → PMF V := fun t h ↦
      if t = T - k - 1 then optimalPolicy (nextValue π r t) (πref t) β h else π t h
    have hsame : ∀ s, T - k ≤ s → ∀ h : Fin s → V, π' s h = π s h := by
      intro s hs h
      have hs' : s ≠ T - k - 1 := by omega
      simp only [π', hs', ↓reduceIte]
    have hnext : ∀ t, T - k - 1 ≤ t → nextValue π' r t = nextValue π r t := by
      intro t ht
      funext p
      exact prefixValue_congr r (fun s hs hsT h ↦ hsame s (by omega) h) _
    refine ⟨π', fun t ht htT h ↦ ?_⟩
    rw [hnext t (by omega)]
    by_cases hte : t = T - k - 1
    · simp only [π', hte, ↓reduceIte]
    · rw [hsame t (by omega) h]
      exact hπ t (by omega) htT h

-- Two policies satisfying the fixed-point condition agree at the prefixes of length at least
-- `T - k`.
private theorem fixed_unique_from {πref π π' : (t : ℕ) → (Fin t → V) → PMF V} {T : ℕ}
    {r : (Fin T → V) → ℝ} {β : ℝ}
    (hπ : ∀ t < T, ∀ h : Fin t → V, π t h = optimalPolicy (nextValue π r t) (πref t) β h)
    (hπ' : ∀ t < T, ∀ h : Fin t → V, π' t h = optimalPolicy (nextValue π' r t) (πref t) β h) :
    ∀ k t, T - k ≤ t → t < T → ∀ h : Fin t → V, π t h = π' t h := by
  intro k
  induction k with
  | zero => exact fun t ht htT ↦ absurd htT (by omega)
  | succ k ih =>
    intro t ht htT h
    have hnext : nextValue π r t = nextValue π' r t := by
      funext p
      exact prefixValue_congr r (fun s hs hsT h ↦ ih s (by omega) hsT h) _
    rw [hπ t htT h, hπ' t htT h, hnext]

/-- **For answers of $T$ tokens there is exactly one choice of next-token laws at the prefixes $h$
of length less than $T$ that are proportional to $\mathrm{ref}(v \mid h)\,e^{Q^\pi(h, v)/\beta}$,
with $Q^\pi(h, v)$ the mean reward when the policy $\pi$ writes the rest of the answer, and for
$\beta > 0$, at a prefix where the reference is positive, the gradient with the penalty in the loss
vanishes exactly when the next-token law has this form.** Let $V$ be a finite vocabulary and $T$ a
number of tokens. An answer is a sequence of $T$ tokens, a prefix of length $t$ is a sequence $h$
of $t$ tokens, and a policy $\pi$ gives every prefix $h$ a next-token law $\pi(\cdot \mid h)$, a
probability mass function on $V$; the law of answers of $\pi$ draws each token from the next-token
law at the prefix written before it. Let $\mathrm{ref}$ be a reference policy, $r(o)$ a real reward
of the whole answer $o$ and $\beta$ a real number. For a prefix $h$ of length $t < T$ and a token
$v$, $Q^\pi(h, v)$ is the mean reward when the next token is $v$ and $\pi$ writes the rest of the
answer. For such a prefix let

$$G_\pi(v \mid h) = \frac{\mathrm{ref}(v \mid h)\, e^{Q^\pi(h, v)/\beta}}
  {\sum_{w} \mathrm{ref}(w \mid h)\, e^{Q^\pi(h, w)/\beta}},$$

with the convention $u/0 = 0$, so that $G_\pi(\cdot \mid h) = \mathrm{ref}(\cdot \mid h)$ for
$\beta = 0$. A fixed point of the penalty in the loss is a policy $\pi$ with
$\pi(\cdot \mid h) = G_\pi(\cdot \mid h)$ at every prefix $h$ of length less than $T$. For a prefix
$h$, real logits $H$ on $V$ and $\pi_H(v) = e^{H(v)} / \sum_w e^{H(w)}$, let

$$J(H) = \sum_v \pi_H(v)\, Q^\pi(h, v)
   {} - \beta\, \mathrm{KL}(\pi_H \,\|\, \mathrm{ref}(\cdot \mid h)),$$

the objective of the next token at $h$ with the penalty in the loss, for fixed $Q^\pi$. When the
reference is positive at $h$, its partial derivatives in $H$ are

$$g(v) = \pi_H(v)\bigl(Q^\pi(h, v) + \beta \log \mathrm{ref}(v \mid h) - \beta \log \pi_H(v)
   {} - J(H)\bigr).$$

Then:

1. there is a fixed point;
2. two fixed points have the same next-token law at every prefix of length less than $T$;
3. let $\beta > 0$, $\pi$ a policy, $h$ a prefix with $\mathrm{ref}(v \mid h) > 0$ for every token
   $v$, and $H$ real logits with $\pi(\cdot \mid h) = \pi_H$; then $g(v) = 0$ for every token $v$ if
   and only if $\pi(\cdot \mid h) = G_\pi(\cdot \mid h)$.

The logarithm is natural, and the divergence is taken as a real number.

Source: derived here. The penalty in the loss of every token is the token-level loss described in
[Y. Tang and R. Munos, *On a few pitfalls in KL divergence gradient estimation for RL*,
arXiv:2506.09477, 2025, Section 4.1 and Appendix D][tang2025pitfalls], which gives only a part of
the gradient of the divergence of the sequences. -/
theorem existsUnique_isLossFixedPoint (πref : (t : ℕ) → (Fin t → V) → PMF V) {T : ℕ}
    (r : (Fin T → V) → ℝ) (β : ℝ) :
    (∃ π, IsLossFixedPoint πref π r β) ∧
    (∀ π π', IsLossFixedPoint πref π r β → IsLossFixedPoint πref π' r β →
      ∀ t < T, ∀ h : Fin t → V, π t h = π' t h) ∧
    (0 < β → ∀ (π : (t : ℕ) → (Fin t → V) → PMF V) (t : ℕ) (h : Fin t → V) (H : V → ℝ),
      (∀ v, πref t h v ≠ 0) → (∀ v, (π t h v).toReal = softmax H v) →
      ((∀ v, SoftmaxBandit.gradient β (fun v ↦ prefixValue π r (Fin.snoc (α := fun _ ↦ V) h v) +
          β * log (πref t h v).toReal) H v = 0) ↔
        π t h = optimalPolicy
          (fun p : (Fin t → V) × V ↦ prefixValue π r (Fin.snoc (α := fun _ ↦ V) p.1 p.2))
          (πref t) β h)) := by
  refine ⟨?_, fun π π' hπ hπ' t ht h ↦ fixed_unique_from hπ hπ' T t (by omega) ht h,
    fun hβ π t h H href hH ↦ ?_⟩
  · obtain ⟨π, hπ⟩ := exists_fixed_from πref r β T le_rfl
    exact ⟨π, fun t ht h ↦ hπ t (by omega) ht h⟩
  · have : Nonempty V := ⟨(πref t h).support_nonempty.some⟩
    set q : V → ℝ := fun v ↦ prefixValue π r (Fin.snoc (α := fun _ ↦ V) h v) +
      β * log (πref t h v).toReal with hq
    have hpos : ∀ v, 0 < (πref t h v).toReal := fun v ↦
      ENNReal.toReal_pos (href v) (PMF.apply_ne_top _ _)
    -- The softmax of `q / β` is the tilted law.
    have hsoft : ∀ v, softmax (fun v ↦ q v / β) v = (optimalPolicy
        (fun p : (Fin t → V) × V ↦ prefixValue π r (Fin.snoc (α := fun _ ↦ V) p.1 p.2))
        (πref t) β h v).toReal := by
      intro v
      have hexp : ∀ w, exp (q w / β) = (πref t h w).toReal *
          exp (prefixValue π r (Fin.snoc (α := fun _ ↦ V) h w) / β) := by
        intro w
        rw [hq, add_div, mul_div_cancel_left₀ _ hβ.ne', Real.exp_add, Real.exp_log (hpos w),
          mul_comm]
      rw [optimalPolicy_toReal, Real.softmax, hexp, partitionFunction]
      simp only [hexp]
    rw [(SoftmaxBandit.gradient_eq_zero_iff hβ q H).1]
    constructor
    · intro hs
      refine PMF.ext fun v ↦ ?_
      rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), hH,
        ← hsoft, hs]
    · intro he
      funext v
      rw [← hH, he, hsoft]

variable [MeasurableSpace V] [MeasurableSingletonClass V]

-- The objective of a law of answers that charges only answers the reference charges: the value of
-- the sequence-level tilted law minus `β` times the divergence from it.
private theorem objective_identity (πref : (t : ℕ) → (Fin t → V) → PMF V) {T : ℕ}
    (r : (Fin T → V) → ℝ) {β : ℝ} (hβ : 0 < β) {δ : PMF (Fin T → V)}
    (hδ : ∀ o, seqLaw πref T o = 0 → δ o = 0) :
    ∑ o, (δ o).toReal * r o - β * (klDiv δ.toMeasure (seqLaw πref T).toMeasure).toReal =
      β * log (partitionFunction (fun p : Unit × (Fin T → V) ↦ r p.2) (fun _ ↦ seqLaw πref T) β ())
        - β * (klDiv δ.toMeasure (optimalPolicy (fun p : Unit × (Fin T → V) ↦ r p.2)
          (fun _ ↦ seqLaw πref T) β ()).toMeasure).toReal := by
  rw [toReal_klDiv_toMeasure hδ]
  exact sub_eq_log_partitionFunction_sub_klDiv (fun p : Unit × (Fin T → V) ↦ r p.2)
    (fun _ ↦ seqLaw πref T) hβ.ne' () hδ

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
-- A law of answers that charges only answers the reference charges also charges only answers the
-- sequence-level tilted law charges.
private theorem charges_optimalPolicy {πref : (t : ℕ) → (Fin t → V) → PMF V} {T : ℕ}
    (r : (Fin T → V) → ℝ) (β : ℝ) {δ : PMF (Fin T → V)}
    (hδ : ∀ o, seqLaw πref T o = 0 → δ o = 0) (o : Fin T → V) :
    optimalPolicy (fun p : Unit × (Fin T → V) ↦ r p.2) (fun _ ↦ seqLaw πref T) β () o = 0 →
      δ o = 0 := fun h ↦ hδ o ((optimalPolicy_eq_zero_iff _ _ β () o).1 h)

/-- **The objective $\mathbb E\,r - \beta\,\mathrm{KL}$ of a policy that charges only answers of the
reference is the best value minus $\beta > 0$ times its divergence from the best law, so the fixed
point of the penalty in the loss loses $\beta\,\mathrm{KL}(\pi^\circ \| \pi^*)$, and nothing for
answers of one token.** Let $V$ be a finite vocabulary and $T$ a number of tokens. An answer is a
sequence of $T$ tokens, a prefix of length $t$ is a sequence $h$ of $t$ tokens, and a policy $\pi$
gives every prefix $h$ a next-token law $\pi(\cdot \mid h)$, a probability mass function on $V$; the
law of answers of $\pi$ draws each token from the next-token law at the prefix written before it.
Let $\mathrm{ref}$ be a reference policy, $r(o)$ a real reward of the whole answer $o$ and $\beta$ a
real number. For a prefix $h$ of length $t < T$ and a token $v$, $Q^\pi(h, v)$ is the mean reward
when the next token is $v$ and $\pi$ writes the rest of the answer. For such a prefix let

$$G_\pi(v \mid h) = \frac{\mathrm{ref}(v \mid h)\, e^{Q^\pi(h, v)/\beta}}
  {\sum_{w} \mathrm{ref}(w \mid h)\, e^{Q^\pi(h, w)/\beta}},$$

with the convention $u/0 = 0$, so that $G_\pi(\cdot \mid h) = \mathrm{ref}(\cdot \mid h)$ for
$\beta = 0$. A fixed point of the penalty in the loss is a policy $\pi$ with
$\pi(\cdot \mid h) = G_\pi(\cdot \mid h)$ at every prefix $h$ of length less than $T$. Let
$\beta > 0$ and let $\rho$ be the law of answers of the reference. For a law $\delta$ of answers let
$J(\delta) = \sum_o \delta(o)\, r(o) - \beta\, \mathrm{KL}(\delta \,\|\, \rho)$, the divergence
taken as a real number. Let $Z = \sum_o \rho(o)\, e^{r(o)/\beta}$ and let $\pi^*$ be the law of
answers $\pi^*(o) = \rho(o)\, e^{r(o)/\beta} / Z$. For a policy $\pi$ let $\delta_\pi$ be its law of
answers. Then:

1. if $\delta_\pi$ charges only answers that $\rho$ charges, then
   $J(\delta_\pi) = \beta \log Z - \beta\, \mathrm{KL}(\delta_\pi \,\|\, \pi^*)$, so
   $J(\delta_\pi) \le \beta \log Z$, with equality if and only if $\delta_\pi = \pi^*$;
2. $J(\pi^*) = \beta \log Z$;
3. if $\pi$ is a fixed point of the penalty in the loss, then $\delta_\pi$ charges only answers that
   $\rho$ charges;
4. for $T = 1$, the law of answers of a fixed point is $\pi^*$.

The logarithm is natural.

Source: items 1 and 2 are the maximizer property, on the answers, of KL-regularized reward
maximization: R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct
Preference Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023, Section 4,
equation (4), with its derivation in Appendix A.1 of the supplementary material (not read;
unverified); M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R.
Munos, *A General Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS 2024,
Appendix A.1 (not read; unverified). Derived here: items 3 and 4, with their proofs. -/
theorem objective_eq_log_partitionFunction_sub_klDiv (πref π : (t : ℕ) → (Fin t → V) → PMF V)
    {T : ℕ} (r : (Fin T → V) → ℝ) {β : ℝ} (hβ : 0 < β) :
    let Z := partitionFunction (fun p : Unit × (Fin T → V) ↦ r p.2) (fun _ ↦ seqLaw πref T) β ()
    let πstar := optimalPolicy (fun p : Unit × (Fin T → V) ↦ r p.2) (fun _ ↦ seqLaw πref T) β ()
    let J : PMF (Fin T → V) → ℝ := fun δ ↦
      ∑ o, (δ o).toReal * r o - β * (klDiv δ.toMeasure (seqLaw πref T).toMeasure).toReal
    ((∀ o, seqLaw πref T o = 0 → seqLaw π T o = 0) →
      J (seqLaw π T) = β * log Z - β * (klDiv (seqLaw π T).toMeasure πstar.toMeasure).toReal ∧
      J (seqLaw π T) ≤ β * log Z ∧ (J (seqLaw π T) = β * log Z ↔ seqLaw π T = πstar)) ∧
    J πstar = β * log Z ∧
    (IsLossFixedPoint πref π r β → ∀ o, seqLaw πref T o = 0 → seqLaw π T o = 0) ∧
    (T = 1 → IsLossFixedPoint πref π r β → seqLaw π T = πstar) := by
  intro Z πstar J
  -- The identity, the bound and its equality case for every law of answers charging only what the
  -- reference charges.
  have key : ∀ δ : PMF (Fin T → V), (∀ o, seqLaw πref T o = 0 → δ o = 0) →
      J δ = β * log Z - β * (klDiv δ.toMeasure πstar.toMeasure).toReal ∧
      J δ ≤ β * log Z ∧ (J δ = β * log Z ↔ δ = πstar) := by
    intro δ hδ
    have hid : J δ = β * log Z - β * (klDiv δ.toMeasure πstar.toMeasure).toReal :=
      objective_identity πref r hβ hδ
    have hfin : klDiv δ.toMeasure πstar.toMeasure ≠ ⊤ :=
      klDiv_ne_top (toMeasure_absolutelyContinuous (charges_optimalPolicy r β hδ))
        Integrable.of_finite
    refine ⟨hid, ?_, ?_⟩
    · rw [hid]
      linarith [mul_nonneg hβ.le (ENNReal.toReal_nonneg (a := klDiv δ.toMeasure πstar.toMeasure))]
    · rw [hid]
      constructor
      · intro h
        have h0 : (klDiv δ.toMeasure πstar.toMeasure).toReal = 0 := by
          have : β * (klDiv δ.toMeasure πstar.toMeasure).toReal = 0 := by linarith
          exact (mul_eq_zero.1 this).resolve_left hβ.ne'
        rcases (ENNReal.toReal_eq_zero_iff _).1 h0 with h0 | h0
        · exact PMF.toMeasure_inj.1 (klDiv_eq_zero_iff.1 h0)
        · exact absurd h0 hfin
      · rintro rfl
        rw [klDiv_self]
        simp
  -- A fixed point charges only answers that the reference charges.
  have hfix : IsLossFixedPoint πref π r β → ∀ o, seqLaw πref T o = 0 → seqLaw π T o = 0 := by
    intro hπ o ho
    rw [seqLaw_apply, prod_eq_zero_iff] at ho ⊢
    obtain ⟨t, -, ht⟩ := ho
    refine ⟨t, mem_univ t, ?_⟩
    rw [hπ t t.isLt]
    exact (optimalPolicy_eq_zero_iff _ _ β _ _).2 ht
  refine ⟨key (seqLaw π T), ?_, hfix, fun hT hπ ↦ ?_⟩
  · have := (key πstar fun o ho ↦ (optimalPolicy_eq_zero_iff _ _ β () o).2 ho).2.2
    exact this.2 rfl
  · subst hT
    refine PMF.ext fun o ↦ ?_
    rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    -- One token: the answer is `snoc h₀ v` for the empty prefix `h₀`.
    set h₀ : Fin 0 → V := Fin.take 0 (Nat.zero_le 1) o with hh₀
    have ho : ∀ o' : Fin 1 → V, o' = Fin.snoc (α := fun _ ↦ V) h₀ (o' 0) := by
      intro o'
      funext i
      rw [Fin.fin_one_eq_zero i]
      rfl
    have hseq : ∀ (σ : (t : ℕ) → (Fin t → V) → PMF V) (o' : Fin 1 → V),
        seqLaw σ 1 o' = σ 0 h₀ (o' 0) := by
      intro σ o'
      rw [seqLaw_apply, Fin.prod_univ_one]
      change σ 0 (Fin.take 0 (Nat.zero_le 1) o') (o' 0) = σ 0 h₀ (o' 0)
      rw [show Fin.take 0 (Nat.zero_le 1) o' = h₀ from funext fun i ↦ i.elim0]
    have hQ : ∀ v, prefixValue π r (Fin.snoc (α := fun _ ↦ V) h₀ v) =
        r (Fin.snoc (α := fun _ ↦ V) h₀ v) := fun v ↦ prefixValue_self π r _
    have hZ : partitionFunction (fun p : Unit × (Fin 1 → V) ↦ r p.2) (fun _ ↦ seqLaw πref 1) β () =
        partitionFunction (nextValue π r 0) (πref 0) β h₀ := by
      simp only [partitionFunction, nextValue, hQ]
      rw [← (Equiv.funUnique (Fin 1) V).symm.sum_comp]
      refine sum_congr rfl fun v _ ↦ ?_
      have hv : (Equiv.funUnique (Fin 1) V).symm v = Fin.snoc (α := fun _ ↦ V) h₀ v := by
        rw [ho ((Equiv.funUnique (Fin 1) V).symm v)]
        rfl
      have hs : Fin.snoc (α := fun _ ↦ V) h₀ v 0 = v :=
        Fin.snoc_last (α := fun _ ↦ V) (p := h₀) (x := v)
      rw [hv, hseq πref, hs]
    rw [hseq π o, hπ 0 one_pos h₀, optimalPolicy_toReal, optimalPolicy_toReal, hseq πref o]
    change _ = _ /
      partitionFunction (fun p : Unit × (Fin 1 → V) ↦ r p.2) (fun _ ↦ seqLaw πref 1) β ()
    rw [hZ]
    simp only [hQ]
    rw [← ho o]

/-! ### Two tokens -/

-- A sum over the answers of two binary tokens.
private theorem sum_answers_two (f : (Fin 2 → Bool) → ℝ) :
    ∑ o, f o = f ![true, true] + f ![true, false] + (f ![false, true] + f ![false, false]) := by
  rw [← (piFinTwoEquiv fun _ ↦ Bool).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rfl

-- The probability of an answer of two binary tokens.
private theorem seqLaw_two (σ : (t : ℕ) → (Fin t → Bool) → PMF Bool) (h₀ : Fin 0 → Bool)
    (a b : Bool) : seqLaw σ 2 ![a, b] = σ 0 h₀ a * σ 1 (fun _ ↦ a) b := by
  rw [seqLaw_apply, Fin.prod_univ_two]
  change σ 0 (Fin.take 0 (by omega) ![a, b]) a * σ 1 (Fin.take 1 (by omega) ![a, b]) b = _
  rw [show Fin.take 0 (by omega) ![a, b] = h₀ from funext fun i ↦ Fin.elim0 i,
    show Fin.take 1 (by omega) ![a, b] = fun _ ↦ a from funext fun i ↦ by
      rw [Fin.fin_one_eq_zero i]; rfl]

-- The first token of an extension of a prefix of one token, and its second token.
private theorem snoc_zero (h : Fin 1 → Bool) (v : Bool) :
    Fin.snoc (α := fun _ ↦ Bool) h v 0 = h 0 := by
  simp [Fin.snoc]

private theorem snoc_one (h : Fin 1 → Bool) (v : Bool) :
    Fin.snoc (α := fun _ ↦ Bool) h v 1 = v := by
  simp [Fin.snoc]

-- A term `x log (x / y)` with `x = a q` and `y = q / 2`.
private theorem mul_log_half {a q : ℝ} (ha : 0 < a) (hq : 0 ≤ q) :
    a * q * log (a * q / (1 / 2 * q)) = a * q * log (2 * a) := by
  rcases hq.eq_or_lt with rfl | hq
  · simp
  · congr 2
    field_simp

/-- **For two tokens, a reference that is right after $A$ with probability $1/(N + 1)$, a reward
$c$ after $B$ and $\beta = 1/\log N$, the two penalties prefer opposite first tokens when
$2N/(N + 1) < N^c$ and $c < 1/2$, and for $N = 10^8$, $c = 1/4$ the fixed point of the penalty in
the loss has a smaller objective than the reference itself.** Answers are two binary tokens. The
first token is $A$ or $B$; after $A$ the second token makes the answer right, with reward $1$, or
wrong, with reward $0$; after $B$ the reward is $c$ whatever the second token; let $r$ be this
reward, $N > 1$ and $\beta = 1/\log N$. The reference takes $A$ and $B$ with probability $1/2$
each, and after $A$ it is right with probability $1/(N + 1)$; after $B$ its next-token law is any
law. Let $\rho$ be its law of answers,
$J(\delta) = \sum_o \delta(o)\, r(o) - \beta\, \mathrm{KL}(\delta \,\|\, \rho)$ for a law $\delta$
of answers, the divergence taken as a real number, and $\pi^*$ the law of answers proportional to
$\rho(o)\, e^{r(o)/\beta}$. Let $\pi$ be a fixed point of the penalty in the loss: at every prefix
$h$ of length $0$ or $1$, the next-token law $\pi(v \mid h)$ is proportional to
$\mathrm{ref}(v \mid h)\, e^{Q^\pi(h, v)/\beta}$, with $Q^\pi(h, v)$ the mean reward when the next
token is $v$ and $\pi$ writes the rest. For a law $\delta$ of answers let $\delta(A)$ be its
probability of the first token $A$. Then:

1. after $A$, $\pi$ is right with probability $1/2$;
2. after $B$, $\pi$ is the reference;
3. $\pi$ takes $A$ with probability $N^{1/2} / (N^{1/2} + N^c)$;
4. $\pi^*(A)\, N^c = \frac{2N}{N + 1}\, (1 - \pi^*(A))$;
5. $\pi^*(A) < 1/2$ if and only if $2N/(N + 1) < N^c$;
6. the law of answers of $\pi$ takes $A$ with probability more than $1/2$ if and only if $c < 1/2$;
7. for $N = 10^8$ and $c = 1/4$, the objective of the law of answers of $\pi$ is at most $1/20$,
  that of $\rho$ is more than $1/8$, and that of $\pi^*$ is more than $1/5$.

The logarithm is natural and $N^x$ is the real power.

Source: derived here. The penalty in the loss of every token is the token-level loss described in
[Y. Tang and R. Munos, *On a few pitfalls in KL divergence gradient estimation for RL*,
arXiv:2506.09477, 2025, Section 4.1 and Appendix D][tang2025pitfalls], which gives only a part of
the gradient of the divergence of the sequences. -/
theorem lossFixedPoint_example {N c : ℝ} (hN : 1 < N) (πref : (t : ℕ) → (Fin t → Bool) → PMF Bool)
    (h0 : ∀ (h : Fin 0 → Bool) v, (πref 0 h v).toReal = 1 / 2)
    (hA : ∀ h : Fin 1 → Bool, h 0 = true →
      (πref 1 h true).toReal = 1 / (N + 1) ∧ (πref 1 h false).toReal = N / (N + 1))
    (π : (t : ℕ) → (Fin t → Bool) → PMF Bool) :
    let r : (Fin 2 → Bool) → ℝ := fun o ↦ if o 0 then (if o 1 then 1 else 0) else c
    let β := 1 / log N
    let πstar := optimalPolicy (fun p : Unit × (Fin 2 → Bool) ↦ r p.2) (fun _ ↦ seqLaw πref 2) β ()
    let J : PMF (Fin 2 → Bool) → ℝ := fun δ ↦
      ∑ o, (δ o).toReal * r o - β * (klDiv δ.toMeasure (seqLaw πref 2).toMeasure).toReal
    let A : PMF (Fin 2 → Bool) → ℝ := fun δ ↦ ∑ o with o 0 = true, (δ o).toReal
    IsLossFixedPoint πref π r β →
    (∀ h : Fin 1 → Bool, h 0 = true →
      (π 1 h true).toReal = 1 / 2 ∧ (π 1 h false).toReal = 1 / 2) ∧
    (∀ h : Fin 1 → Bool, h 0 = false → π 1 h = πref 1 h) ∧
    (∀ h : Fin 0 → Bool, (π 0 h true).toReal = N ^ (1 / 2 : ℝ) / (N ^ (1 / 2 : ℝ) + N ^ c)) ∧
    A πstar * N ^ c = 2 * N / (N + 1) * (1 - A πstar) ∧
    (A πstar < 1 / 2 ↔ 2 * N / (N + 1) < N ^ c) ∧ (1 / 2 < A (seqLaw π 2) ↔ c < 1 / 2) ∧
    (N = 10 ^ 8 → c = 1 / 4 →
      J (seqLaw π 2) ≤ 1 / 20 ∧ 1 / 8 < J (seqLaw πref 2) ∧ 1 / 5 < J πstar) := by
  intro r β πstar J A hπ
  have hN0 : 0 < N := by linarith
  have hL : 0 < log N := Real.log_pos hN
  have hβ : 0 < β := by positivity
  have hexp : ∀ x : ℝ, exp (x / β) = N ^ x := by
    intro x
    rw [Real.rpow_def_of_pos hN0]
    congr 1
    simp only [β]
    field_simp
  have hexp1 : exp (1 / β) = N := by rw [hexp, Real.rpow_one]
  have hr : ∀ (h : Fin 1 → Bool) v, prefixValue π r (Fin.snoc (α := fun _ ↦ Bool) h v) =
      if h 0 = true then (if v = true then 1 else 0) else c := by
    intro h v
    rw [prefixValue_self]
    simp only [r, snoc_zero, snoc_one]
  -- After `A`: right with probability `1/2`.
  have hafterA : ∀ h : Fin 1 → Bool, h 0 = true →
      (π 1 h true).toReal = 1 / 2 ∧ (π 1 h false).toReal = 1 / 2 := by
    intro h hh
    obtain ⟨h1, h2⟩ := hA h hh
    have hZ : partitionFunction (nextValue π r 1) (πref 1) β h = 2 * N / (N + 1) := by
      simp only [partitionFunction, Fintype.sum_bool, nextValue, hr, hh, ↓reduceIte, h1, h2,
        hexp1, Bool.false_eq_true, zero_div, Real.exp_zero]
      field_simp
      ring
    rw [hπ 1 (by norm_num) h]
    refine ⟨?_, ?_⟩ <;>
    · rw [optimalPolicy_toReal]
      change _ / partitionFunction (nextValue π r 1) (πref 1) β h = _
      rw [hZ]
      simp only [hr, hh, ↓reduceIte, h1, h2, hexp1, Bool.false_eq_true, zero_div, Real.exp_zero]
      field_simp
  -- After `B`: the reference.
  have hafterB : ∀ h : Fin 1 → Bool, h 0 = false → π 1 h = πref 1 h := by
    intro h hh
    have hc : ∀ v, prefixValue π r (Fin.snoc (α := fun _ ↦ Bool) h v) = c := fun v ↦ by
      rw [hr, hh]
      rfl
    have hZ : partitionFunction (nextValue π r 1) (πref 1) β h = exp (c / β) := by
      simp only [partitionFunction, nextValue, hc, ← sum_mul,
        MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one, one_mul]
    rw [hπ 1 (by norm_num) h]
    refine PMF.ext fun v ↦ ?_
    rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
      optimalPolicy_toReal]
    change _ / partitionFunction (nextValue π r 1) (πref 1) β h = _
    rw [hZ, hc, mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
  -- The values of the two first tokens.
  have hsum1 : ∀ (σ : (t : ℕ) → (Fin t → Bool) → PMF Bool) t (h : Fin t → Bool),
      (σ t h true).toReal + (σ t h false).toReal = 1 := by
    intro σ t h
    have := MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one (σ t h)
    rwa [Fintype.sum_bool] at this
  have hlast : ∀ (h₀ : Fin 0 → Bool) v, Fin.snoc (α := fun _ ↦ Bool) h₀ v 0 = v :=
    fun h₀ v ↦ Fin.snoc_last (α := fun _ ↦ Bool) (p := h₀) (x := v)
  have hQA : ∀ h₀ : Fin 0 → Bool,
      prefixValue π r (Fin.snoc (α := fun _ ↦ Bool) h₀ true) = 1 / 2 := by
    intro h₀
    rw [prefixValue_of_lt π r _ (by norm_num), Fintype.sum_bool]
    obtain ⟨h1, h2⟩ := hafterA _ (hlast h₀ true)
    rw [h1, h2, hr, hr, hlast]
    norm_num
  have hQB : ∀ h₀ : Fin 0 → Bool, prefixValue π r (Fin.snoc (α := fun _ ↦ Bool) h₀ false) = c := by
    intro h₀
    rw [prefixValue_of_lt π r _ (by norm_num), Fintype.sum_bool, hr, hr, hlast]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← add_mul, hsum1, one_mul]
  have hroot : ∀ h₀ : Fin 0 → Bool,
      (π 0 h₀ true).toReal = N ^ (1 / 2 : ℝ) / (N ^ (1 / 2 : ℝ) + N ^ c) := by
    intro h₀
    rw [hπ 0 (by norm_num) h₀, optimalPolicy_toReal]
    change _ / partitionFunction (nextValue π r 0) (πref 0) β h₀ = _
    simp only [partitionFunction, Fintype.sum_bool, nextValue, hQA, hQB, h0, hexp]
    have h1 : 0 < N ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hN0 _
    have h2 : 0 < N ^ c := Real.rpow_pos_of_pos hN0 _
    field_simp
  -- The laws of answers.
  set h₀ : Fin 0 → Bool := fun i ↦ Fin.elim0 i with hh₀
  set p := (π 0 h₀ true).toReal with hp
  have hpv : p = N ^ (1 / 2 : ℝ) / (N ^ (1 / 2 : ℝ) + N ^ c) := hroot h₀
  have hq : ∀ (σ : (t : ℕ) → (Fin t → Bool) → PMF Bool) a b,
      (seqLaw σ 2 ![a, b]).toReal = (σ 0 h₀ a).toReal * (σ 1 (fun _ ↦ a) b).toReal := by
    intro σ a b
    rw [seqLaw_two σ h₀, ENNReal.toReal_mul]
  have hAt := hA (fun _ ↦ true) rfl
  have hAπ := hafterA (fun _ ↦ true) rfl
  have hBπ := hafterB (fun _ ↦ false) rfl
  set qt := (πref 1 (fun _ ↦ false) true).toReal with hqt
  set qf := (πref 1 (fun _ ↦ false) false).toReal with hqf
  have hqsum : qt + qf = 1 := hsum1 πref 1 _
  have hpf : (π 0 h₀ false).toReal = 1 - p := by linarith [hsum1 π 0 h₀]
  have hAδ : A (seqLaw π 2) = p := by
    simp only [A, Finset.sum_filter, sum_answers_two, hq, Matrix.cons_val_zero,
      Bool.false_eq_true, ↓reduceIte, add_zero, hAπ.1, hAπ.2]
    rw [← hp]
    ring
  -- The sequence-level tilted law.
  set Zs := partitionFunction (fun p : Unit × (Fin 2 → Bool) ↦ r p.2) (fun _ ↦ seqLaw πref 2) β ()
    with hZs
  have hr2 : ∀ a b : Bool, r ![a, b] = if a = true then (if b = true then 1 else 0) else c :=
    fun a b ↦ rfl
  have hZsv : Zs = N / (N + 1) + N ^ c / 2 := by
    simp only [hZs, partitionFunction, sum_answers_two, hq, hr2, h0, hAt.1, hAt.2, ↓reduceIte,
      Bool.false_eq_true, hexp, Real.rpow_one, Real.rpow_zero]
    rw [← hqt, ← hqf]
    have : N ^ c / 2 = 1 / 2 * qt * N ^ c + 1 / 2 * qf * N ^ c := by
      rw [← add_mul, ← mul_add, hqsum]; ring
    rw [this]
    field_simp
    ring
  have hZpos : 0 < Zs := by
    rw [hZsv]
    have := Real.rpow_pos_of_pos hN0 c
    positivity
  have hstar : ∀ o, (πstar o).toReal = (seqLaw πref 2 o).toReal * exp (r o / β) / Zs :=
    fun o ↦ optimalPolicy_toReal _ _ _ _ _
  have hAstar : A πstar = N / (N + 1) / Zs := by
    simp only [A, Finset.sum_filter, sum_answers_two, Matrix.cons_val_zero, Bool.false_eq_true,
      ↓reduceIte, add_zero, hstar, hq, hr2, h0, hAt.1, hAt.2, hexp, Real.rpow_one, Real.rpow_zero]
    field_simp
    ring
  have hNc := Real.rpow_pos_of_pos hN0 c
  have hNh := Real.rpow_pos_of_pos hN0 (1 / 2 : ℝ)
  refine ⟨hafterA, hafterB, hroot, ?_, ?_, ?_, ?_⟩
  · rw [hAstar, hZsv]
    field_simp
    ring
  · rw [hAstar, hZsv, div_lt_iff₀ (by positivity)]
    have e : 2 * N / (N + 1) = 2 * (N / (N + 1)) := by ring
    rw [e]
    constructor <;> intro h <;> linarith
  · rw [hAδ, hpv, lt_div_iff₀ (by positivity)]
    constructor
    · intro h
      have : N ^ c < N ^ (1 / 2 : ℝ) := by linarith
      exact (Real.rpow_lt_rpow_left_iff hN).1 this
    · intro h
      have := (Real.rpow_lt_rpow_left_iff hN).2 h
      linarith
  · intro hN8 hc
    subst hN8 hc
    have hL18 : 18 ≤ log ((10 : ℝ) ^ 8) := by
      rw [Real.le_log_iff_exp_le (by norm_num), ← Real.exp_one_rpow]
      have h := Real.exp_one_lt_d9
      calc exp 1 ^ (18 : ℝ) = exp 1 ^ (18 : ℕ) := by norm_cast
        _ ≤ 2.7182818286 ^ 18 := by gcongr
        _ ≤ 10 ^ 8 := by norm_num
    set L := log ((10 : ℝ) ^ 8) with hLdef
    have hβL : β = 1 / L := rfl
    -- `N^{1/2} = 10^4`, `N^{1/4} = 100`, so `p = 100/101`.
    have hsq : ((10 : ℝ) ^ 8) ^ (1 / 2 : ℝ) = 10 ^ 4 := by
      rw [show ((10 : ℝ) ^ 8) = ((10 : ℝ) ^ 4) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hqr : ((10 : ℝ) ^ 8) ^ (1 / 4 : ℝ) = 100 := by
      rw [show ((10 : ℝ) ^ 8) = (100 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hp' : p = 100 / 101 := by
      rw [hpv, hsq, hqr]
      norm_num
    -- The objective of the fixed point.
    have hac := (objective_eq_log_partitionFunction_sub_klDiv πref π r hβ).2.2.1 hπ
    have hqt0 : 0 ≤ qt := ENNReal.toReal_nonneg
    have hqf0 : 0 ≤ qf := ENNReal.toReal_nonneg
    have hBt : (π 1 (fun _ ↦ false) true).toReal = qt := by rw [hBπ]
    have hBf : (π 1 (fun _ ↦ false) false).toReal = qf := by rw [hBπ]
    have h1p : 0 < 1 - p := by rw [hp']; norm_num
    have hE : ∑ o, (seqLaw π 2 o).toReal * r o = p / 2 + (1 - p) / 4 := by
      simp only [sum_answers_two, hq, hr2, ↓reduceIte, Bool.false_eq_true, hAπ.1, hAπ.2, hpf,
        hBt, hBf]
      rw [← hp]
      linear_combination (1 - p) / 4 * hqsum
    have hKL : (klDiv (seqLaw π 2).toMeasure (seqLaw πref 2).toMeasure).toReal =
        p / 2 * log (p * ((10 : ℝ) ^ 8 + 1)) +
          p / 2 * log (p * ((10 : ℝ) ^ 8 + 1) / (10 : ℝ) ^ 8) + (1 - p) * log (2 * (1 - p)) := by
      rw [toReal_klDiv_toMeasure hac]
      simp only [sum_answers_two, hq, hAπ.1, hAπ.2, hpf, hBt, hBf, h0, hAt.1, hAt.2]
      rw [← hp, ← hqt, ← hqf, mul_log_half h1p hqt0, mul_log_half h1p hqf0]
      have e1 : p * (1 / 2) / (1 / 2 * (1 / ((10 : ℝ) ^ 8 + 1))) = p * ((10 : ℝ) ^ 8 + 1) := by
        field_simp
      have e2 : p * (1 / 2) / (1 / 2 * ((10 : ℝ) ^ 8 / ((10 : ℝ) ^ 8 + 1))) =
          p * ((10 : ℝ) ^ 8 + 1) / (10 : ℝ) ^ 8 := by
        field_simp
      rw [e1, e2]
      linear_combination (1 - p) * log (2 * (1 - p)) * hqsum
    have hp0 : 0 < p := by rw [hp']; norm_num
    have hlogp : -(1 / 100) ≤ log p := by
      have := Real.one_sub_inv_le_log_of_pos hp0
      rw [hp'] at this ⊢
      norm_num at this ⊢
      linarith
    have hlogN1 : L ≤ log ((10 : ℝ) ^ 8 + 1) := Real.log_le_log (by norm_num) (by linarith)
    have hlog2 : -4 ≤ log (2 * (1 - p)) := by
      rw [hp', show (2 : ℝ) * (1 - 100 / 101) = (101 / 2)⁻¹ by norm_num, Real.log_inv]
      have : log (101 / 2 : ℝ) ≤ 4 := by
        rw [Real.log_le_iff_le_exp (by norm_num), ← Real.exp_one_rpow]
        have h := Real.exp_one_gt_d9
        calc (101 / 2 : ℝ) ≤ 2.7182818283 ^ 4 := by norm_num
          _ ≤ exp 1 ^ (4 : ℕ) := by gcongr
          _ = exp 1 ^ (4 : ℝ) := by norm_cast
      linarith
    have hlogA : log (p * ((10 : ℝ) ^ 8 + 1)) = log p + log ((10 : ℝ) ^ 8 + 1) :=
      Real.log_mul hp0.ne' (by norm_num)
    have hlogB : log (p * ((10 : ℝ) ^ 8 + 1) / (10 : ℝ) ^ 8) =
        log p + log ((10 : ℝ) ^ 8 + 1) - L := by
      rw [Real.log_div (by positivity) (by norm_num), hlogA]
    have hLpos : 0 < L := by linarith
    refine ⟨?_, ?_, ?_⟩
    · change ∑ o, (seqLaw π 2 o).toReal * r o -
          β * (klDiv (seqLaw π 2).toMeasure (seqLaw πref 2).toMeasure).toReal ≤ 1 / 20
      rw [hE, hKL, hlogA, hlogB, hβL]
      set X := p / 2 * (log p + log ((10 : ℝ) ^ 8 + 1)) +
        p / 2 * (log p + log ((10 : ℝ) ^ 8 + 1) - L) + (1 - p) * log (2 * (1 - p)) with hX
      have hXb : p / 2 * (L - 1 / 50) - 4 * (1 - p) ≤ X := by
        rw [hX]
        rw [hp'] at hlogp hlog2 ⊢
        linear_combination (100 / 101 : ℝ) * hlogp + (100 / 101 : ℝ) * hlogN1 +
          (1 / 101 : ℝ) * hlog2
      have h1 : (p / 2 * (L - 1 / 50) - 4 * (1 - p)) / L ≤ X / L :=
        div_le_div_of_nonneg_right hXb hLpos.le
      have h2 : (p / 2 * (L - 1 / 50) - 4 * (1 - p)) / L = p / 2 - (p / 100 + 4 * (1 - p)) / L := by
        field_simp
        ring
      have h3 : (p / 100 + 4 * (1 - p)) / L ≤ (p / 100 + 4 * (1 - p)) / 18 :=
        div_le_div_of_nonneg_left (by rw [hp']; norm_num) (by norm_num) hL18
      have h4 : 1 / L * X = X / L := by ring
      rw [h4]
      rw [hp'] at h1 h2 h3 ⊢
      norm_num at h1 h2 h3 ⊢
      linarith
    · change 1 / 8 < ∑ o, (seqLaw πref 2 o).toReal * r o -
          β * (klDiv (seqLaw πref 2).toMeasure (seqLaw πref 2).toMeasure).toReal
      rw [klDiv_self]
      simp only [sum_answers_two, hq, hr2, ↓reduceIte, Bool.false_eq_true, h0, hAt.1, hAt.2,
        ENNReal.toReal_zero, mul_zero, sub_zero]
      rw [← hqt, ← hqf]
      nlinarith
    · have hJs := (objective_eq_log_partitionFunction_sub_klDiv πref π r hβ).2.1
      change J πstar = β * log Zs at hJs
      rw [hJs, hZsv, hqr, hβL]
      have h50 : log 50 < log ((10 : ℝ) ^ 8 / ((10 : ℝ) ^ 8 + 1) + 100 / 2) :=
        Real.log_lt_log (by norm_num) (by norm_num)
      have h5 : L < 5 * log 50 := by
        rw [hLdef, ← Real.log_rpow (by norm_num)]
        exact Real.log_lt_log (by norm_num) (by norm_num)
      rw [one_div_mul_eq_div, lt_div_iff₀ hLpos]
      linarith

end Cslib.MachineLearning.TokenPenaltyInLoss
