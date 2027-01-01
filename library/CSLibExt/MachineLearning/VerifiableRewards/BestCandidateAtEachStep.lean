/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.TokenLevelKL
public import CSLibExt.MachineLearning.BestOfN
public import CSLibExt.Privacy.FingerprintingCode
public import CSLibExt.MachineLearning.VerifiableRewards.PassAtK

/-!
# Keeping the best of K candidates at every step

A model writes a solution step by step. At every step one can draw $K$ candidates for the next step
and keep the one from which the model, continuing alone, is most likely to succeed. How does this
compare with $K$ complete solutions and a checker at the end?

**Setting.** The steps form a finite set $V$ with a total order, used only to break ties. After
every beginning $h \in V^t$ the model gives a probability law $\pi(\cdot \mid h)$ on the next step;
every step and every candidate is drawn afresh from this law, independently of the other candidates.
A solution has $T$ steps, and a final value $v(y) \in \{0, 1\}$ marks the right solutions (a reward
in $[0, 1]$ in the last example). The value $v(h)$ of a beginning is the probability that the model,
continuing alone after $h$, ends with a right solution, given by
$v(h) = \sum_a \pi(a \mid h)\, v(ha)$ for fewer than $T$ steps, and $v = v(\emptyset)$ is the
success probability of the model alone. The choice at every step knows these values, or scores
within $\varepsilon$ of them: after a beginning $h$ it draws $K \ge 1$ independent candidates from
$\pi(\cdot \mid h)$, keeps one with the largest value $v(ha)$ or score, ties broken by the largest
candidate, and goes on. $K$ complete solutions with a checker that recognises a right solution
succeed when one of them is right.

* `stepwiseLaw`: the law of the solutions written with a choice among $K$ candidates at every step
  by a score.
* `stepwiseValue`: the mean reward of these solutions.
* `IsContinuationValue`: the values $v(h) = \sum_a \pi(a \mid h)\, v(ha)$ of the model continuing
  alone.
* `nextValue`: the value $v(ha)$ of a candidate $a$ after $h$.
* `stepwise_ge_passAtK`: for $K \ge 1$ and right-or-wrong solutions, keeping a candidate with the
  largest value succeeds with probability at least $1 - (1 - v)^K$, with equality for $T = 1$; and
  $v$ is the success probability of the model alone.
* `stepwise_worst_le`: for $K \ge 1$ and right-or-wrong solutions, keeping a candidate with the
  smallest value succeeds with probability at most $v^K$.
* `stepwise_estimates`: for $K \ge 1$, right-or-wrong solutions and scores within $\varepsilon$ of
  the values, the probability is at least $1 - (1 - v)^K - 2\varepsilon K T$.
* `stepCoin`: the law on true and false with probability $q$ of true.
* `chainValue`: the values of a chain of independent steps that must all be right.
* `independent_steps`: for $T$ independent steps, each right with probability $q \in [0, 1]$, and
  $K \ge 1$, the probability $(1 - (1 - q)^K)^T$, against $1 - (1 - q^T)^K$; at least $99/100$
  against at most $41/100$ for $T = 20$, $q = 9/10$, $K = 4$.
* `twoBranchStep`, `twoBranchValue`: a long branch of 40 steps right with probability $9/10$ each
  and a short branch whose next step is right with probability $3/200$ and whose later steps are
  sure.
* `more_candidates_worse`: in this tree, above $18/100$ for $K = 2$ and below $11/100$ for $K = 5$.
* `gradedValue`, `graded_rewards`: a sure reward $3/5$ against a fair coin with rewards $0$ and $1$;
  two candidates at every step earn $51/80$, the larger reward of two complete solutions $59/80$.

**Reading.** With exact success probabilities, $K \ge 1$ and right-or-wrong solutions, the choice at
every step never loses against $K$ complete solutions and a checker. For long chains the gain can be
large: for $T = 20$ independent steps, each right with probability $9/10$, a solution right when all
its steps are, and $K = 4$, at least $99/100$ against at most $41/100$. The success probability is
not monotone in $K$. When the first step chooses, with probability $1/2$ each, a long branch of 40
steps, each right with probability $9/10$, or a short branch whose next step is right with
probability $3/200$ and whose later steps are sure, a solution being right when all its steps after
the first are right, it is above $18/100$ for $K = 2$ and below $11/100$ for $K = 5$: the choice
prefers the short branch, which is better for the model alone since $(9/10)^{40} < 3/200$. With
graded rewards in $[0, 1]$ the comparison can reverse: with two fair steps, the reward $3/5$ after a
first step true and, after a first step false, the reward $1$ or $0$ as the second step is true or
false, two candidates at every step earn $51/80$ in the mean, the larger reward of two complete
solutions $59/80$. With scores within $\varepsilon$ of the success probabilities, the guarantee for
$K \ge 1$ and right-or-wrong solutions loses at most $2 \varepsilon K T$. The cost is counted in
candidates: $K$ at every step in both cases; the choice at every step also needs the values or the
scores.

**Not claimed:** the best rule of choice for a given $K$; values learned without a bound on their
error; the cost of computing the values or the scores.

## References

* [M. Chen et al., *Evaluating large language models trained on code*][chen2021evaluating] (not
  read; unverified)
* W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. I, 3rd ed., Wiley
  (1968), Chapter XI (generating functions) (not read; unverified)
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards.BestCandidateAtEachStep

open Finset Cslib.MachineLearning.TokenLevelKL Cslib.MachineLearning.BestOfN
open scoped ENNReal unitInterval

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- **Law of the solutions written with a choice among K candidates at every step.** Let $V$ be a
finite set of steps with a total order $\le$, let $\pi(\cdot \mid h)$ be a probability law on $V$
for every beginning $h \in V^t$, $t \ge 0$, let $K \ge 1$ and let $\sigma_t(h, a)$ be a real score
of the step $a$ after the beginning $h \in V^t$. After a beginning $h \in V^t$, draw $K$ independent
candidates from $\pi(\cdot \mid h)$, keep the one with the largest score $\sigma_t(h, \cdot)$, ties
broken by the largest candidate for $\le$, and go on. This is the law on $V^T$ of the first $T$ kept
steps.

Source: introduced here. -/
noncomputable def stepwiseLaw (π : (t : ℕ) → (Fin t → V) → PMF V)
    (score : (t : ℕ) → (Fin t → V) → V → ℝ) (K : ℕ) [NeZero K] : (T : ℕ) → PMF (Fin T → V) :=
  seqLaw fun t h => bestOfN (π t h) (score t h) K

/-- **Mean reward of the choice at every step.** For the law $P$ on $V^T$ of the solutions written
with a choice among $K$ candidates at every step and a real reward $r$ on $V^T$, the mean
$\sum_{y \in V^T} P(y)\, r(y)$; for the reward $1$ on the right solutions and $0$ on the others, it
is the probability of a right solution.

Source: introduced here. -/
noncomputable def stepwiseValue (π : (t : ℕ) → (Fin t → V) → PMF V)
    (score : (t : ℕ) → (Fin t → V) → V → ℝ) (K : ℕ) [NeZero K] (T : ℕ)
    (r : (Fin T → V) → ℝ) : ℝ :=
  ∑ y, (stepwiseLaw π score K T y).toReal * r y

/-- **Values of the model continuing alone.** Let $\pi(\cdot \mid h)$ be a probability law on a
finite set $V$ for every beginning $h \in V^t$, $t \ge 0$, and let $T \ge 0$. Real numbers $v(h)$,
one for every beginning $h$, are values of the model continuing alone up to $T$ steps when
$v(h) = \sum_{a \in V} \pi(a \mid h)\, v(ha)$ for every beginning $h$ of fewer than $T$ steps, where
$ha$ is $h$ followed by $a$. Then $v(h)$ is the mean of the final values $v(y)$, $y \in V^T$, when
the model writes the steps after $h$ alone.

Source: introduced here. -/
def IsContinuationValue (π : (t : ℕ) → (Fin t → V) → PMF V) (T : ℕ)
    (v : (t : ℕ) → (Fin t → V) → ℝ) : Prop :=
  ∀ t < T, ∀ h : Fin t → V, v t h = ∑ a, (π t h a).toReal * v (t + 1) (Fin.snoc h a)

/-- **Value of a candidate.** For real numbers $v(h)$, one for every beginning $h$, a beginning $h
\in V^t$ and a step $a$, the value $v(ha)$ of $h$ followed by $a$. When $v$ gives the mean rewards
of the model continuing alone, this score ranks candidates by those means.

Source: introduced here. -/
def nextValue (v : (t : ℕ) → (Fin t → V) → ℝ) (t : ℕ) (h : Fin t → V) (a : V) : ℝ :=
  v (t + 1) (Fin.snoc h a)

/-! ### Sums along the autoregressive laws -/

-- The masses of a probability mass function on a finite set sum to one.
private theorem sum_toReal {α : Type*} [Fintype α] (μ : PMF α) : ∑ a, (μ a).toReal = 1 := by
  rw [← ENNReal.toReal_sum fun a _ => PMF.apply_ne_top μ a, ← tsum_fintype (L := .unconditional _),
    μ.tsum_coe, ENNReal.toReal_one]

-- The mass of the best of `K` draws.
private theorem bestOfN_toReal (μ : PMF V) (r : V → ℝ) (K : ℕ) [NeZero K] (y : V) :
    (bestOfN μ r K y).toReal = ∑ ω : Fin K → V with best r ω = y, ∏ i, (μ (ω i)).toReal := by
  rw [bestOfN, PMF.ofFintype_apply, ENNReal.toReal_sum fun ω _ =>
    ENNReal.prod_ne_top fun i _ => PMF.apply_ne_top μ _]
  simp only [ENNReal.toReal_prod]

-- The mean of a function of the best of `K` draws.
private theorem sum_bestOfN_mul (μ : PMF V) (r : V → ℝ) (K : ℕ) [NeZero K] (g : V → ℝ) :
    ∑ y, (bestOfN μ r K y).toReal * g y =
      ∑ ω : Fin K → V, (∏ i, (μ (ω i)).toReal) * g (best r ω) := by
  simp only [bestOfN_toReal, sum_mul]
  rw [← sum_fiberwise univ (best r) fun ω : Fin K → V => (∏ i, (μ (ω i)).toReal) * g (best r ω)]
  refine sum_congr rfl fun y _ => sum_congr rfl fun ω hω => ?_
  rw [(mem_filter.1 hω).2]

-- The mean of a product over `K` independent draws.
omit [LinearOrder V] in
private theorem sum_prod_mul_prod (μ : PMF V) (K : ℕ) (f : V → ℝ) :
    ∑ ω : Fin K → V, (∏ i, (μ (ω i)).toReal) * ∏ i, f (ω i) = (∑ a, (μ a).toReal * f a) ^ K := by
  simp only [← prod_mul_distrib]
  rw [← Fintype.prod_sum fun (_ : Fin K) (a : V) => (μ a).toReal * f a, prod_const, card_univ,
    Fintype.card_fin]

-- One more step of an autoregressive law.
omit [LinearOrder V] in
private theorem sum_seqLaw_succ (ρ : (t : ℕ) → (Fin t → V) → PMF V) (t : ℕ)
    (G : (Fin (t + 1) → V) → ℝ) :
    ∑ h', (seqLaw ρ (t + 1) h').toReal * G h' =
      ∑ h, (seqLaw ρ t h).toReal * ∑ a, (ρ t h a).toReal * G (Fin.snoc h a) := by
  rw [← (Fin.snocEquiv fun _ => V).sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [Fin.snocEquiv_apply, seqLaw_succ_snoc, ENNReal.toReal_mul]
  ring

-- The law of no step.
omit [LinearOrder V] in
private theorem sum_seqLaw_zero (ρ : (t : ℕ) → (Fin t → V) → PMF V) (G : (Fin 0 → V) → ℝ) :
    ∑ h, (seqLaw ρ 0 h).toReal * G h = G Fin.elim0 := by
  rw [Fintype.sum_unique]
  simp only [seqLaw, PMF.pure_apply]
  rw [ite_eq_left (Subsingleton.elim _ _), ENNReal.toReal_one, one_mul]
  exact congrArg G (Subsingleton.elim _ _)

-- A potential that grows by at most `δ` in mean at every step grows by at most `T δ`.
omit [LinearOrder V] in
private theorem sum_seqLaw_le (ρ : (t : ℕ) → (Fin t → V) → PMF V) (T : ℕ)
    (Φ : (t : ℕ) → (Fin t → V) → ℝ) (δ : ℝ)
    (hstep : ∀ t < T, ∀ h, ∑ a, (ρ t h a).toReal * Φ (t + 1) (Fin.snoc h a) ≤ Φ t h + δ) :
    ∑ y, (seqLaw ρ T y).toReal * Φ T y ≤ Φ 0 Fin.elim0 + T * δ := by
  have key : ∀ t ≤ T, ∑ h, (seqLaw ρ t h).toReal * Φ t h ≤ Φ 0 Fin.elim0 + t * δ := by
    intro t
    induction t with
    | zero => intro _; rw [sum_seqLaw_zero]; simp
    | succ t ih =>
      intro ht
      rw [sum_seqLaw_succ]
      calc ∑ h, (seqLaw ρ t h).toReal * ∑ a, (ρ t h a).toReal * Φ (t + 1) (Fin.snoc h a)
          ≤ ∑ h, (seqLaw ρ t h).toReal * (Φ t h + δ) :=
            sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hstep t (by omega) h)
              ENNReal.toReal_nonneg
        _ = ∑ h, (seqLaw ρ t h).toReal * Φ t h + δ := by
            simp only [mul_add, sum_add_distrib, ← sum_mul, sum_toReal, one_mul]
        _ ≤ Φ 0 Fin.elim0 + t * δ + δ := by linarith [ih (by omega)]
        _ = Φ 0 Fin.elim0 + (t + 1 : ℕ) * δ := by push_cast; ring
  exact key T le_rfl

-- The continuation values lie in `[0, 1]` when the final ones do.
omit [LinearOrder V] in
private theorem mem_Icc_of_continuation {π : (t : ℕ) → (Fin t → V) → PMF V} {T : ℕ}
    {v : (t : ℕ) → (Fin t → V) → ℝ} (hv : IsContinuationValue π T v)
    (h01 : ∀ y : Fin T → V, v T y ∈ Set.Icc (0 : ℝ) 1) :
    ∀ t ≤ T, ∀ h : Fin t → V, v t h ∈ Set.Icc (0 : ℝ) 1 := by
  have key : ∀ m t, t + m = T → ∀ h : Fin t → V, v t h ∈ Set.Icc (0 : ℝ) 1 := by
    intro m
    induction m with
    | zero => intro t ht h; subst ht; exact h01 h
    | succ m ih =>
      intro t ht h
      have hle := fun a => ih (t + 1) (by omega) (Fin.snoc h a)
      rw [hv t (by omega) h]
      constructor
      · exact sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg (hle a).1
      · calc ∑ a, (π t h a).toReal * v (t + 1) (Fin.snoc h a) ≤ ∑ a, (π t h a).toReal * 1 :=
              sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hle a).2 ENNReal.toReal_nonneg
          _ = 1 := by simp [sum_toReal]
  intro t ht h
  exact key (T - t) t (by omega) h

-- A final value `0` or `1` lies in `[0, 1]`.
private theorem mem_Icc_of_zero_or_one {x : ℝ} (hx : x = 0 ∨ x = 1) : x ∈ Set.Icc (0 : ℝ) 1 := by
  rcases hx with rfl | rfl <;> norm_num

-- Products of numbers of `[0, 1]`: raising every factor raises the product by at most the sum.
private theorem prod_le_prod_add_sum {ι : Type*} (s : Finset ι) (x y : ι → ℝ)
    (h : ∀ i ∈ s, 0 ≤ y i ∧ y i ≤ x i ∧ x i ≤ 1) :
    ∏ i ∈ s, x i - ∏ i ∈ s, y i ≤ ∑ i ∈ s, (x i - y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hs : ∀ i ∈ s, 0 ≤ y i ∧ y i ≤ x i ∧ x i ≤ 1 := fun i hi => h i (mem_insert_of_mem hi)
    obtain ⟨hy0, hyx, hx1⟩ := h j (mem_insert_self j s)
    rw [prod_insert hj, prod_insert hj, sum_insert hj]
    have hQ0 : 0 ≤ ∏ i ∈ s, y i := prod_nonneg fun i hi => (hs i hi).1
    have hQ1 : ∏ i ∈ s, y i ≤ 1 := prod_le_one₀ (fun i hi => (hs i hi).1)
      fun i hi => (hs i hi).2.1.trans (hs i hi).2.2
    have hPQ : ∏ i ∈ s, y i ≤ ∏ i ∈ s, x i :=
      prod_le_prod₀ (fun i hi => (hs i hi).1) fun i hi => (hs i hi).2.1
    have := ih hs
    nlinarith [mul_le_mul_of_nonneg_left (sub_nonneg.2 hPQ) (hy0.trans hyx)]

-- One step of the choice: a bound on a function of the kept candidate by a product over the
-- candidates gives a bound on its mean.
private theorem step_le (μ : PMF V) (r : V → ℝ) (K : ℕ) [NeZero K] (g f : V → ℝ) (δ : ℝ)
    (hfg : ∀ ω : Fin K → V, g (best r ω) ≤ ∏ i, f (ω i) + δ) :
    ∑ a, (bestOfN μ r K a).toReal * g a ≤ (∑ a, (μ a).toReal * f a) ^ K + δ := by
  rw [sum_bestOfN_mul]
  have h1 : ∑ ω : Fin K → V, (∏ i, (μ (ω i)).toReal) = 1 := by
    have := sum_prod_mul_prod μ K fun _ => 1
    simpa [sum_toReal] using this
  calc ∑ ω : Fin K → V, (∏ i, (μ (ω i)).toReal) * g (best r ω)
      ≤ ∑ ω : Fin K → V, (∏ i, (μ (ω i)).toReal) * (∏ i, f (ω i) + δ) :=
        sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hfg ω)
          (prod_nonneg fun i _ => ENNReal.toReal_nonneg)
    _ = (∑ a, (μ a).toReal * f a) ^ K + δ := by
        simp only [mul_add, sum_add_distrib, sum_prod_mul_prod, ← sum_mul, h1, one_mul]

-- The mean of the continuation values of the next step is the value of the beginning.
omit [LinearOrder V] in
private theorem sum_one_sub {π : (t : ℕ) → (Fin t → V) → PMF V} {T : ℕ}
    {v : (t : ℕ) → (Fin t → V) → ℝ} (hv : IsContinuationValue π T v) {t : ℕ} (ht : t < T)
    (h : Fin t → V) :
    ∑ a, (π t h a).toReal * (1 - v (t + 1) (Fin.snoc h a)) = 1 - v t h := by
  rw [hv t ht h]
  simp only [mul_sub, mul_one, sum_sub_distrib, sum_toReal]

-- The success probability of the stepwise choice, as one minus a mean of failures.
private theorem stepwiseValue_eq (π : (t : ℕ) → (Fin t → V) → PMF V)
    (score : (t : ℕ) → (Fin t → V) → V → ℝ) (K : ℕ) [NeZero K] (T : ℕ) (r : (Fin T → V) → ℝ) :
    stepwiseValue π score K T r = 1 - ∑ y, (stepwiseLaw π score K T y).toReal * (1 - r y) := by
  simp only [stepwiseValue, mul_sub, mul_one, sum_sub_distrib, sum_toReal]
  ring

-- A failure indicator is at most its power.
private theorem failure_le_pow {x : ℝ} (hx : x = 0 ∨ x = 1) (K : ℕ) : 1 - x ≤ (1 - x) ^ K := by
  rcases hx with rfl | rfl
  · simp
  · rcases K with _ | K <;> simp

-- A success indicator is at most its power.
private theorem le_pow {x : ℝ} (hx : x = 0 ∨ x = 1) (K : ℕ) : x ≤ x ^ K := by
  rcases hx with rfl | rfl
  · rcases K with _ | K <;> simp
  · simp

/-- **For K ≥ 1 independent draws from the model given the beginning at every step and
right-or-wrong solutions, keeping a candidate with the largest success probability under the model
alone succeeds with probability at least 1 − (1 − v)^K, where v is the success probability of the
model alone, with equality for one step.** Let $V$ be a finite set of steps with a total order
$\le$, let $\pi(\cdot \mid h)$ be a probability law on $V$ for every beginning $h \in V^t$, $t \ge
0$, and let $T \ge 0$ and $K \ge 1$. Let $v(h)$ be real numbers with $v(h) = \sum_{a \in V} \pi(a
\mid h)\, v(ha)$ for every beginning $h$ of fewer than $T$ steps, where $ha$ is $h$ followed by $a$,
and with $v(y) \in \{0, 1\}$ for every solution $y \in V^T$, $1$ for the right solutions: $v(h)$ is
the probability that the model, continuing alone after $h$, ends with a right solution. Let $s_K$ be
the probability of a right solution when, after every beginning $h$ of $t < T$ steps, $K$
independent candidates are drawn from $\pi(\cdot \mid h)$ and one with the largest value $v(ha)$ is
kept, ties broken by the largest candidate for $\le$. Then

1. $v(\emptyset) = \sum_{y \in V^T} P_T(y)\, v(y)$, where
   $P_T(y) = \prod_{t=1}^{T} \pi(y_t \mid y_1 \dots y_{t-1})$ is the probability of $y$ for the
   model alone: $v(\emptyset)$ is the probability that the model alone writes a right solution;
2. $s_K \ge 1 - (1 - v(\emptyset))^K$, the probability that at least one of $K$ independent complete
   solutions of the model is right;
3. for $T = 1$, $s_K = 1 - (1 - v(\emptyset))^K$.

Source: derived here, except that item 3, for $T = 1$, and the reading of $1 - (1 - v(\emptyset))^K$
in item 2 as the probability that at least one of $K$ solutions is right, with $k = K$ attempts that
each succeed with probability $v(\emptyset)$, are cases of the library's pass@k: [M. Chen et al.,
*Evaluating large language models trained on code*, arXiv:2107.03374, 2021, Section 2.1 (not read;
unverified)][chen2021evaluating], which defines pass@k as the probability that at least one of k
samples is correct; the binomial form is derived in the library. Item 3 also follows from the
probability $1 - (1 - p)^n$ of at least one success among $n$ independent trials, proved in the
library in a module that cites W. Feller, *An Introduction to Probability Theory and Its
Applications*, Vol. I, 3rd ed., Wiley (1968), Chapter XI (generating functions) (not read;
unverified). -/
theorem stepwise_ge_passAtK {π : (t : ℕ) → (Fin t → V) → PMF V} {T K : ℕ} [NeZero K]
    {v : (t : ℕ) → (Fin t → V) → ℝ} (hv : IsContinuationValue π T v)
    (h01 : ∀ y : Fin T → V, v T y = 0 ∨ v T y = 1) :
    v 0 Fin.elim0 = ∑ y, (seqLaw π T y).toReal * v T y ∧
    passAtK K (v 0 Fin.elim0) ≤ stepwiseValue π (nextValue v) K T (v T) ∧
    (T = 1 → stepwiseValue π (nextValue v) K T (v T) = passAtK K (v 0 Fin.elim0)) := by
  have hv01 := mem_Icc_of_continuation hv fun y => mem_Icc_of_zero_or_one (h01 y)
  refine ⟨?_, ?_, ?_⟩
  · have h1 := sum_seqLaw_le π T v 0 fun t ht h => by rw [hv t ht h, add_zero]
    have h2 := sum_seqLaw_le π T (fun t h => -v t h) 0 fun t ht h => by
      show ∑ a, (π t h a).toReal * -v (t + 1) (Fin.snoc h a) ≤ -v t h + 0
      rw [hv t ht h]
      simp only [mul_neg, sum_neg_distrib, add_zero, le_refl]
    simp only [mul_neg, sum_neg_distrib, mul_zero, add_zero] at h1 h2
    linarith
  · have hpot := sum_seqLaw_le (fun t h => bestOfN (π t h) (nextValue v t h) K) T
      (fun t h => (1 - v t h) ^ K) 0 fun t ht h => by
        rw [← sum_one_sub hv ht h]
        refine step_le _ _ K _ _ 0 fun ω => ?_
        obtain ⟨-, hbest, -⟩ := best_spec (nextValue v t h) ω
        have hc := hv01 (t + 1) ht (Fin.snoc h (best (nextValue v t h) ω))
        rw [add_zero, ← Fin.prod_const]
        exact prod_le_prod₀ (fun i _ => by linarith [hc.2])
          fun i _ => by simp only [nextValue] at hbest; linarith [hbest i]
    have hfin : ∑ y, (stepwiseLaw π (nextValue v) K T y).toReal * (1 - v T y) ≤
        ∑ y, (stepwiseLaw π (nextValue v) K T y).toReal * (1 - v T y) ^ K :=
      sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (failure_le_pow (h01 y) K)
        ENNReal.toReal_nonneg
    rw [stepwiseValue_eq, passAtK]
    simp only [stepwiseLaw, mul_zero, add_zero] at hpot hfin ⊢
    linarith
  · intro hT
    subst hT
    have h1 : ∑ ω : Fin K → V, (∏ i, ((π 0 Fin.elim0) (ω i)).toReal) = 1 := by
      have := sum_prod_mul_prod (π 0 Fin.elim0) K fun _ => 1
      simpa [sum_toReal] using this
    have h01' : ∀ a, nextValue v 0 Fin.elim0 a = 0 ∨ nextValue v 0 Fin.elim0 a = 1 :=
      fun a => h01 (Fin.snoc Fin.elim0 a)
    have hpt : ∀ ω : Fin K → V, nextValue v 0 Fin.elim0 (best (nextValue v 0 Fin.elim0) ω) =
        1 - ∏ i, (1 - nextValue v 0 Fin.elim0 (ω i)) := by
      intro ω
      obtain ⟨⟨j, hj⟩, hbest, -⟩ := best_spec (nextValue v 0 Fin.elim0) ω
      by_cases hall : ∀ i, nextValue v 0 Fin.elim0 (ω i) = 0
      · rw [show ∏ i, (1 - nextValue v 0 Fin.elim0 (ω i)) = 1 by simp [hall], sub_self, ← hj]
        exact hall j
      · push Not at hall
        obtain ⟨i, hi⟩ := hall
        have hi1 := (h01' (ω i)).resolve_left hi
        rw [prod_eq_zero (mem_univ i) (by rw [hi1, sub_self]), sub_zero]
        rcases h01' (best (nextValue v 0 Fin.elim0) ω) with h0 | h1'
        · have := hbest i
          rw [h0, hi1] at this
          norm_num at this
        · exact h1'
    have hval : v 0 Fin.elim0 = ∑ a, (π 0 Fin.elim0 a).toReal * nextValue v 0 Fin.elim0 a :=
      hv 0 (by norm_num) Fin.elim0
    have hsub : ∑ a, (π 0 Fin.elim0 a).toReal * (1 - nextValue v 0 Fin.elim0 a) =
        1 - ∑ a, (π 0 Fin.elim0 a).toReal * nextValue v 0 Fin.elim0 a := by
      simp only [mul_sub, mul_one, sum_sub_distrib, sum_toReal]
    rw [stepwiseValue, stepwiseLaw, sum_seqLaw_succ, sum_seqLaw_zero]
    change ∑ a, (bestOfN (π 0 Fin.elim0) (nextValue v 0 Fin.elim0) K a).toReal *
      nextValue v 0 Fin.elim0 a = _
    rw [sum_bestOfN_mul, passAtK, hval, ← hsub, ← sum_prod_mul_prod]
    calc ∑ ω : Fin K → V, (∏ i, ((π 0 Fin.elim0) (ω i)).toReal) *
          nextValue v 0 Fin.elim0 (best (nextValue v 0 Fin.elim0) ω)
        = ∑ ω : Fin K → V, (∏ i, ((π 0 Fin.elim0) (ω i)).toReal) *
            (1 - ∏ i, (1 - nextValue v 0 Fin.elim0 (ω i))) :=
          sum_congr rfl fun ω _ => by rw [hpt ω]
      _ = ∑ ω : Fin K → V, (∏ i, ((π 0 Fin.elim0) (ω i)).toReal) -
            ∑ ω : Fin K → V, (∏ i, ((π 0 Fin.elim0) (ω i)).toReal) *
              ∏ i, (1 - nextValue v 0 Fin.elim0 (ω i)) := by
          simp only [mul_sub, mul_one, sum_sub_distrib]
      _ = _ := by rw [h1]

/-- **For K ≥ 1 independent draws from the model given the beginning at every step and
right-or-wrong solutions, keeping a candidate with the smallest success probability under the model
alone succeeds with probability at most v^K, where v is the success probability of the model
alone.** Let $V$ be a finite set of steps with a total order $\le$, let $\pi(\cdot \mid h)$ be a
probability law on $V$ for every beginning $h \in V^t$, $t \ge 0$, and let $T \ge 0$ and $K \ge 1$.
Let $v(h)$ be real numbers with $v(h) = \sum_{a \in V} \pi(a \mid h)\, v(ha)$ for every beginning
$h$ of fewer than $T$ steps, where $ha$ is $h$ followed by $a$, and with $v(y) \in \{0, 1\}$ for
every solution $y \in V^T$, $1$ for the right solutions: $v(h)$ is the probability that the model,
continuing alone after $h$, ends with a right solution. Let $w_K$ be the probability of a right
solution when, after every beginning $h$ of $t < T$ steps, $K$ independent candidates are drawn from
$\pi(\cdot \mid h)$ and one with the largest value $-v(ha)$, that is, one with the smallest $v(ha)$,
is kept, ties broken by the largest candidate for $\le$. Then $w_K \le v(\emptyset)^K$.

Source: derived here. -/
theorem stepwise_worst_le {π : (t : ℕ) → (Fin t → V) → PMF V} {T K : ℕ} [NeZero K]
    {v : (t : ℕ) → (Fin t → V) → ℝ} (hv : IsContinuationValue π T v)
    (h01 : ∀ y : Fin T → V, v T y = 0 ∨ v T y = 1) :
    stepwiseValue π (fun t h a => -nextValue v t h a) K T (v T) ≤ v 0 Fin.elim0 ^ K := by
  have hv01 := mem_Icc_of_continuation hv fun y => mem_Icc_of_zero_or_one (h01 y)
  have hpot := sum_seqLaw_le (fun t h => bestOfN (π t h) (fun a => -nextValue v t h a) K) T
    (fun t h => v t h ^ K) 0 fun t ht h => by
      rw [hv t ht h]
      refine step_le _ _ K _ _ 0 fun ω => ?_
      obtain ⟨-, hbest, -⟩ := best_spec (fun a => -nextValue v t h a) ω
      have hc := hv01 (t + 1) ht (Fin.snoc h (best (fun a => -nextValue v t h a) ω))
      rw [add_zero, ← Fin.prod_const]
      exact prod_le_prod₀ (fun i _ => hc.1)
        fun i _ => by simp only [nextValue] at hbest ⊢; linarith [hbest i]
  have hfin : ∑ y, (stepwiseLaw π (fun t h a => -nextValue v t h a) K T y).toReal * v T y ≤
      ∑ y, (stepwiseLaw π (fun t h a => -nextValue v t h a) K T y).toReal * v T y ^ K :=
    sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (le_pow (h01 y) K) ENNReal.toReal_nonneg
  rw [stepwiseValue]
  simp only [stepwiseLaw, mul_zero, add_zero] at hpot hfin ⊢
  linarith

/-- **For K ≥ 1 independent draws from the model given the beginning at every step, right-or-wrong
solutions and scores within ε of the success probabilities under the model alone, keeping a
candidate with the largest score succeeds with probability at least 1 − (1 − v)^K − 2εKT for
solutions of T steps, where v is the success probability of the model alone.** Let $V$ be a finite
set of steps with a total order $\le$, let $\pi(\cdot \mid h)$ be a probability law on $V$ for every
beginning $h \in V^t$, $t \ge 0$, and let $T \ge 0$ and $K \ge 1$. Let $v(h)$ be real numbers with
$v(h) = \sum_{a \in V} \pi(a \mid h)\, v(ha)$ for every beginning $h$ of fewer than $T$ steps, where
$ha$ is $h$ followed by $a$, and with $v(y) \in \{0, 1\}$ for every solution $y \in V^T$, $1$ for
the right solutions: $v(h)$ is the probability that the model, continuing alone after $h$, ends with
a right solution. Let $\varepsilon$ be a real number and $\sigma_t(h, a)$ real scores with
$|\sigma_t(h, a) - v(ha)| \le \varepsilon$ for every beginning $h$ of $t < T$ steps and every step
$a$, and let $s$ be the probability of a right solution when, after every beginning $h$ of $t < T$
steps, $K$ independent candidates are drawn from $\pi(\cdot \mid h)$ and one with the largest score
$\sigma_t(h, \cdot)$ is kept, ties broken by the largest candidate for $\le$. Then $s \ge 1 - (1 -
v(\emptyset))^K - 2 \varepsilon K T$.

Source: derived here. -/
theorem stepwise_estimates {π : (t : ℕ) → (Fin t → V) → PMF V} {T K : ℕ} [NeZero K]
    {v : (t : ℕ) → (Fin t → V) → ℝ} (hv : IsContinuationValue π T v)
    (h01 : ∀ y : Fin T → V, v T y = 0 ∨ v T y = 1) {score : (t : ℕ) → (Fin t → V) → V → ℝ}
    {ε : ℝ} (hε : ∀ t < T, ∀ (h : Fin t → V) (a : V), |score t h a - nextValue v t h a| ≤ ε) :
    passAtK K (v 0 Fin.elim0) - 2 * ε * K * T ≤ stepwiseValue π score K T (v T) := by
  have hv01 := mem_Icc_of_continuation hv fun y => mem_Icc_of_zero_or_one (h01 y)
  have hpot := sum_seqLaw_le (fun t h => bestOfN (π t h) (score t h) K) T
    (fun t h => (1 - v t h) ^ K) (2 * ε * K) fun t ht h => by
      rw [← sum_one_sub hv ht h]
      refine step_le _ _ K _ _ _ fun ω => ?_
      obtain ⟨-, hbest, -⟩ := best_spec (score t h) ω
      set c := best (score t h) ω with hc_def
      have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε t ht h c)
      have hc := hv01 (t + 1) ht (Fin.snoc h c)
      have hb : ∀ i, 1 - v (t + 1) (Fin.snoc h c) ≤ 1 - v (t + 1) (Fin.snoc h (ω i)) + 2 * ε :=
        fun i => by
          have h1 := hbest i
          have h2 := abs_le.1 (hε t ht h (ω i))
          have h3 := abs_le.1 (hε t ht h c)
          simp only [nextValue] at h2 h3
          linarith
      set b : Fin K → ℝ := fun i => 1 - v (t + 1) (Fin.snoc h (ω i)) with hb_def
      have hb01 : ∀ i, 0 ≤ b i ∧ b i ≤ 1 := fun i => by
        have := hv01 (t + 1) ht (Fin.snoc h (ω i))
        simp only [hb_def]
        constructor <;> linarith [this.1, this.2]
      calc (1 - v (t + 1) (Fin.snoc h c)) ^ K
          = ∏ _i : Fin K, (1 - v (t + 1) (Fin.snoc h c)) := (Fin.prod_const _ _).symm
        _ ≤ ∏ i, min (b i + 2 * ε) 1 :=
            prod_le_prod₀ (fun i _ => by linarith [hc.2]) fun i _ =>
              le_min (hb i) (by linarith [hc.1])
        _ ≤ ∏ i, b i + ∑ i, (min (b i + 2 * ε) 1 - b i) := by
            have := prod_le_prod_add_sum univ (fun i => min (b i + 2 * ε) 1) b fun i _ =>
              ⟨(hb01 i).1, le_min (by linarith) (hb01 i).2, min_le_right _ _⟩
            linarith
        _ ≤ ∏ i, b i + ∑ _i : Fin K, 2 * ε := by
            gcongr with i
            linarith [min_le_left (b i + 2 * ε) 1]
        _ = ∏ i, b i + 2 * ε * K := by simp [mul_comm]
  have hfin : ∑ y, (stepwiseLaw π score K T y).toReal * (1 - v T y) ≤
      ∑ y, (stepwiseLaw π score K T y).toReal * (1 - v T y) ^ K :=
    sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (failure_le_pow (h01 y) K)
      ENNReal.toReal_nonneg
  rw [stepwiseValue_eq, passAtK]
  simp only [stepwiseLaw] at hpot hfin ⊢
  nlinarith

/-- **A coin as a law of steps.** For $q \in [0, 1]$, the probability law on the two steps true and
false that gives true the probability $q$ and false the probability $1 - q$. It is the Bernoulli law
`CSLibExt.Privacy.Fingerprinting.bernoulliPMF`.

Source: introduced here as notation. -/
noncomputable def stepCoin (q : I) : PMF Bool :=
  CSLibExt.Privacy.Fingerprinting.bernoulliPMF q

-- The probability that the coin shows `true`.
private theorem stepCoin_true (q : I) : (stepCoin q true).toReal = q := by
  rw [stepCoin, CSLibExt.Privacy.Fingerprinting.bernoulliPMF_true, ENNReal.toReal_ofReal q.2.1]

-- The probability that the coin shows `false`.
private theorem stepCoin_false (q : I) : (stepCoin q false).toReal = 1 - q := by
  rw [stepCoin, CSLibExt.Privacy.Fingerprinting.bernoulliPMF_false,
    ENNReal.toReal_ofReal (sub_nonneg.2 q.2.2)]

-- With a score of `true` at least that of `false`, the best of the candidates is `true` exactly
-- when one of them is.
private theorem best_eq_true_iff_of_le {r : Bool → ℝ} (hr : r false ≤ r true) {K : ℕ} [NeZero K]
    (ω : Fin K → Bool) : best r ω = true ↔ ∃ i, ω i = true := by
  rw [best_eq_iff]
  refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
  cases hω : ω i
  · simp only [rank, Prod.Lex.toLex_le_toLex]
    rcases hr.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, by decide⟩
  · exact le_rfl

-- With a score of `true` below that of `false`, the best of the candidates is `true` exactly when
-- all of them are.
private theorem best_eq_true_iff_of_lt {r : Bool → ℝ} (hr : r true < r false) {K : ℕ} [NeZero K]
    (ω : Fin K → Bool) : best r ω = true ↔ ∀ i, ω i = true := by
  rw [best_eq_iff]
  refine ⟨fun h i => ?_, fun h => ⟨fun i => by rw [h i], ⟨0, h 0⟩⟩⟩
  by_contra hne
  have hf : ω i = false := by simpa using hne
  have := h.1 i
  rw [hf] at this
  simp only [rank, Prod.Lex.toLex_le_toLex] at this
  rcases this with h1 | ⟨h1, -⟩ <;> linarith

-- The candidates as a whole have total mass one.
omit [LinearOrder V] in
private theorem sum_prod_toReal (μ : PMF V) (K : ℕ) :
    ∑ ω : Fin K → V, (∏ i, (μ (ω i)).toReal) = 1 := by
  have := sum_prod_mul_prod μ K fun _ => 1
  simpa [sum_toReal] using this

-- The kept candidate is `true` unless all candidates are `false`.
private theorem bestOfN_true_of_le (μ : PMF Bool) {r : Bool → ℝ} (hr : r false ≤ r true) (K : ℕ)
    [NeZero K] : (bestOfN μ r K true).toReal = 1 - (μ false).toReal ^ K := by
  rw [bestOfN_toReal]
  have hsplit := sum_filter_add_sum_filter_not univ (fun ω : Fin K → Bool => best r ω = true)
    fun ω => ∏ i, (μ (ω i)).toReal
  have hnot : univ.filter (fun ω : Fin K → Bool => ¬best r ω = true) = {fun _ => false} := by
    ext ω
    simp only [mem_filter, mem_univ, true_and, mem_singleton, best_eq_true_iff_of_le hr, not_exists,
      Bool.not_eq_true]
    exact ⟨fun h => funext h, fun h i => by rw [h]⟩
  rw [hnot, sum_singleton, sum_prod_toReal, Fin.prod_const] at hsplit
  linarith

-- The kept candidate is `true` only when all candidates are `true`.
private theorem bestOfN_true_of_lt (μ : PMF Bool) {r : Bool → ℝ} (hr : r true < r false) (K : ℕ)
    [NeZero K] : (bestOfN μ r K true).toReal = (μ true).toReal ^ K := by
  rw [bestOfN_toReal]
  have hyes : univ.filter (fun ω : Fin K → Bool => best r ω = true) = {fun _ => true} := by
    ext ω
    simp only [mem_filter, mem_univ, true_and, mem_singleton, best_eq_true_iff_of_lt hr]
    exact ⟨fun h => funext h, fun h i => by rw [h]⟩
  rw [hyes, sum_singleton, Fin.prod_const]

-- The kept candidate is `false` with the complementary probability.
private theorem bestOfN_false (μ : PMF Bool) (r : Bool → ℝ) (K : ℕ) [NeZero K] :
    (bestOfN μ r K false).toReal = 1 - (bestOfN μ r K true).toReal := by
  have := sum_toReal (bestOfN μ r K)
  rw [Fintype.sum_bool] at this
  linarith

-- A beginning followed by one more step is all `true` when both parts are.
private theorem forall_snoc_true {t : ℕ} (h : Fin t → Bool) (a : Bool) :
    (∀ s, (Fin.snoc h a : Fin (t + 1) → Bool) s = true) ↔ (∀ s, h s = true) ∧ a = true := by
  rw [Fin.forall_fin_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- **Success probabilities of a chain of steps that must all be right.** For integers $T$, $t$ and
a real number $q$, the value of a beginning $h \in \{\mathrm{true}, \mathrm{false}\}^t$ is
$q^{T - t}$ if every step of $h$ is true and $0$ otherwise, with $T - t = 0$ for $t \ge T$. For
$t \le T$ and $q \in [0, 1]$ it is the probability that $T - t$ further independent steps, each true
with probability $q$, are all true, if $h$ is all true.

Source: introduced here. -/
noncomputable def chainValue (T : ℕ) (q : ℝ) (t : ℕ) (h : Fin t → Bool) : ℝ :=
  if ∀ s, h s = true then q ^ (T - t) else 0

/-- **For T ≥ 0 independent steps that must all be right, each right with probability q ∈ [0, 1],
and K ≥ 1 independent draws from that law at every step, keeping a candidate with the largest
success probability succeeds with probability (1 − (1 − q)^K)^T; for T = 20, q = 9/10 and K = 4 this
is at least 99/100, while 1 − (1 − q^T)^K is at most 41/100.** Let the steps be true (right) and
false (wrong), every step drawn independently true with probability $q \in [0, 1]$, a solution of
$T$ steps right when all its steps are true, and $v(h) = q^{T - t}$ for an all-true beginning $h$ of
$t \le T$ steps and $v(h) = 0$ for the other beginnings. Then

1. $v(h) = q\, v(h\,\mathrm{true}) + (1 - q)\, v(h\,\mathrm{false})$ for every beginning $h$ of
   fewer than $T$ steps, and $v(y) \in \{0, 1\}$ for every solution $y$ of $T$ steps;
2. $v(\emptyset) = q^T$;
3. when, after every beginning of fewer than $T$ steps, $K$ independent candidates are drawn and one
   with the largest $v$ is kept, ties broken by true, a right solution has the probability
   $(1 - (1 - q)^K)^T$;
4. for $T = 20$, $q = 9/10$ and $K = 4$: $(1 - (1/10)^4)^{20} \ge 99/100$ and
   $1 - (1 - (9/10)^{20})^4 \le 41/100$.

The number $1 - (1 - q^T)^K$ is the probability that at least one of $K$ independent complete
solutions is right.

Source: derived here, except the reading of $1 - (1 - q^T)^K$ as that probability, with $k = K$
attempts that each succeed with probability $q^T$, a case of the library's pass@k: [M. Chen et al.,
*Evaluating large language models trained on code*, arXiv:2107.03374, 2021, Section 2.1 (not read;
unverified)][chen2021evaluating], which defines pass@k as the probability that at least one of k
samples is correct; the binomial form is derived in the library. -/
theorem independent_steps :
    (∀ (T K : ℕ) [NeZero K] (q : I),
      IsContinuationValue (fun _ _ => stepCoin q) T (chainValue T q) ∧
      (∀ y, chainValue T q T y = 0 ∨ chainValue T q T y = 1) ∧
      chainValue T q 0 Fin.elim0 = (q : ℝ) ^ T ∧
      stepwiseValue (fun _ _ => stepCoin q) (nextValue (chainValue T q)) K T (chainValue T q T) =
        (1 - (1 - (q : ℝ)) ^ K) ^ T) ∧
    (99 / 100 : ℝ) ≤ (1 - (1 - 9 / 10) ^ 4) ^ 20 ∧ passAtK 4 ((9 / 10) ^ 20) ≤ 41 / 100 := by
  refine ⟨fun T K _ q => ?_, by norm_num, by norm_num [passAtK]⟩
  have hq0 : (0 : ℝ) ≤ q := q.2.1
  have hnext : ∀ t (h : Fin t → Bool), nextValue (chainValue T q) t h false ≤
      nextValue (chainValue T q) t h true := fun t h => by
    simp only [nextValue, chainValue, forall_snoc_true]
    split_ifs <;> simp_all [pow_nonneg hq0]
  refine ⟨fun t ht h => ?_, fun y => ?_, ?_, ?_⟩
  · rw [Fintype.sum_bool, stepCoin_true, stepCoin_false]
    simp only [chainValue, forall_snoc_true, and_true, Bool.false_eq_true, and_false, ↓reduceIte,
      mul_zero, add_zero]
    split_ifs
    · rw [show T - t = T - (t + 1) + 1 by omega, pow_succ]
      ring
    · simp
  · simp only [chainValue, Nat.sub_self, pow_zero]
    split_ifs <;> simp
  · simp [chainValue]
  · have hy : ∀ y : Fin T → Bool, chainValue T q T y = if y = fun _ => true then 1 else 0 := by
      intro y
      simp only [chainValue, Nat.sub_self, pow_zero, funext_iff]
    simp only [stepwiseValue, hy, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte,
      stepwiseLaw, seqLaw_apply, ENNReal.toReal_prod]
    have hfac : ∀ t : Fin T, (bestOfN (stepCoin q) (nextValue (chainValue T q) t
        (Fin.take t t.isLt.le fun _ => true)) K true).toReal = 1 - (1 - q) ^ K := fun t => by
      rw [bestOfN_true_of_le _ (hnext _ _), stepCoin_false]
    simp only [hfac, Fin.prod_const]

/-- **Two branches with different numbers of random steps.** Laws of steps true and false for
solutions of 41 steps. The first step is true, the long branch, or false, the short branch, each
with probability $1/2$. In the long branch every later step is true with probability $9/10$. In the
short branch the second step is true with probability $3/200$ and every later step is true.

Source: introduced here. -/
noncomputable def twoBranchStep (t : ℕ) (h : Fin t → Bool) : PMF Bool :=
  if ht : t = 0 then stepCoin ⟨1 / 2, by norm_num, by norm_num⟩
  else if h ⟨0, by omega⟩ then stepCoin ⟨9 / 10, by norm_num, by norm_num⟩
  else if t = 1 then stepCoin ⟨3 / 200, by norm_num, by norm_num⟩
  else PMF.pure true

/-- **Success probabilities in the two branches.** A solution of 41 steps true and false is right
when all its steps after the first are true. The value of the empty beginning is
$(9/10)^{40}/2 + 3/400$. A beginning of $t \ge 1$ steps whose steps after the first are all true has
the value $(9/10)^{41 - t}$ if its first step is true, with $41 - t = 0$ for $t \ge 41$; if its
first step is false, the value $3/200$ for $t = 1$ and $1$ for $t \ge 2$. Every other beginning has
the value $0$.

Source: introduced here. -/
noncomputable def twoBranchValue (t : ℕ) (h : Fin t → Bool) : ℝ :=
  if ht : t = 0 then (9 / 10) ^ 40 / 2 + 3 / 400
  else if ∀ s : Fin t, 0 < (s : ℕ) → h s = true then
    (if h ⟨0, by omega⟩ then (9 / 10) ^ (41 - t) else if t = 1 then 3 / 200 else 1)
  else 0

-- The first step of a beginning followed by one more step.
private theorem snoc_zero {t : ℕ} (h : Fin (t + 1) → Bool) (b : Bool) :
    (Fin.snoc h b : Fin (t + 2) → Bool) ⟨0, by omega⟩ = h ⟨0, by omega⟩ :=
  Fin.snoc_castSucc (α := fun _ => Bool) (p := h) (x := b) ⟨0, by omega⟩

-- All steps after the first are `true` after one more step when they were and the new one is.
private theorem forall_snoc_pos {t : ℕ} (h : Fin t → Bool) (b : Bool) :
    (∀ s : Fin (t + 1), 0 < (s : ℕ) → (Fin.snoc h b : Fin (t + 1) → Bool) s = true) ↔
      (∀ s : Fin t, 0 < (s : ℕ) → h s = true) ∧ (0 < t → b = true) := by
  rw [Fin.forall_fin_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]

-- The values of the two-branch tree after at least one step.
private theorem twoBranchValue_succ (t : ℕ) (h : Fin (t + 1) → Bool) :
    twoBranchValue (t + 1) h = if ∀ s : Fin (t + 1), 0 < (s : ℕ) → h s = true then
      (if h ⟨0, by omega⟩ then (9 / 10) ^ (41 - (t + 1)) else if t = 0 then 3 / 200 else 1)
      else 0 := by
  simp [twoBranchValue]

-- The steps of the two-branch tree after at least one step.
private theorem twoBranchStep_succ (t : ℕ) (h : Fin (t + 1) → Bool) :
    twoBranchStep (t + 1) h = if h ⟨0, by omega⟩ then stepCoin ⟨9 / 10, by norm_num, by norm_num⟩
      else if t = 0 then stepCoin ⟨3 / 200, by norm_num, by norm_num⟩ else PMF.pure true := by
  simp [twoBranchStep]
  rfl

-- The kept first step of the two-branch tree is the long branch only when all candidates are.
private theorem kept_zero (h : Fin 0 → Bool) (K : ℕ) [NeZero K] :
    (bestOfN (twoBranchStep 0 h) (nextValue twoBranchValue 0 h) K true).toReal = (1 / 2) ^ K := by
  rw [bestOfN_true_of_lt]
  · simp [twoBranchStep, stepCoin_true]
  · simp only [nextValue, twoBranchValue_succ]
    simp only [Fin.snoc, ↓reduceDIte, Fin.val_eq_zero, lt_self_iff_false, IsEmpty.forall_iff,
      implies_true, ↓reduceIte, cast_eq]
    norm_num

-- Later kept steps of the two-branch tree.
private theorem kept_succ (t : ℕ) (h : Fin (t + 1) → Bool) (K : ℕ) [NeZero K] :
    (bestOfN (twoBranchStep (t + 1) h) (nextValue twoBranchValue (t + 1) h) K true).toReal =
      1 - (if h ⟨0, by omega⟩ then 1 / 10 else if t = 0 then 197 / 200 else 0) ^ K := by
  have hf : nextValue twoBranchValue (t + 1) h false = 0 := by
    rw [nextValue, twoBranchValue_succ, ite_eq_right_iff]
    intro hcond
    exact absurd (((forall_snoc_pos h false).1 hcond).2 (Nat.succ_pos t)) (by decide)
  have ht0 : 0 ≤ nextValue twoBranchValue (t + 1) h true := by
    rw [nextValue, twoBranchValue_succ]
    split_ifs <;> positivity
  rw [bestOfN_true_of_le _ (by linarith)]
  rw [twoBranchStep_succ]
  split_ifs <;> simp only [stepCoin_false, PMF.pure_apply, Bool.false_eq_true, ↓reduceIte,
    ENNReal.toReal_zero] <;> norm_num

/-- **More candidates can be worse: in a tree with a long and a short branch, keeping a candidate
with the largest success probability succeeds with probability above 18/100 for K = 2 and below
11/100 for K = 5.** Take steps true and false and solutions of 41 steps. The first step chooses the
long branch, true, or the short branch, false, with probability $1/2$ each; in the long branch the
next 40 steps are each true with probability $9/10$, independently; in the short branch the second
step is true with probability $3/200$ and the later steps are true. A solution is right when all its
steps after the first are true. Let $v(h)$ be the probability that the model, continuing alone after
the beginning $h$, ends with a right solution. Then

1. $v(h) = \sum_a \pi(a \mid h)\, v(ha)$ for every beginning $h$ of fewer than 41 steps, where
   $\pi(\cdot \mid h)$ is the law of the next step, and $v(y) \in \{0, 1\}$ for every solution $y$;
2. after the first step, $v$ is $(9/10)^{40}$ in the long branch and $3/200$ in the short branch,
   and $(9/10)^{40} < 3/200$;
3. for every $K \ge 1$, when after every beginning of fewer than 41 steps $K$ independent candidates
   are drawn and one with the largest $v$ is kept, ties broken by true, a right solution has the
   probability $(1/2)^K (1 - (1/10)^K)^{40} + (1 - (1/2)^K)(1 - (197/200)^K)$;
4. this probability is above $18/100$ for $K = 2$ and below $11/100$ for $K = 5$.

Source: derived here. -/
theorem more_candidates_worse :
    IsContinuationValue twoBranchStep 41 twoBranchValue ∧
    (∀ y, twoBranchValue 41 y = 0 ∨ twoBranchValue 41 y = 1) ∧
    twoBranchValue 1 ![true] < twoBranchValue 1 ![false] ∧
    (∀ (K : ℕ) [NeZero K], stepwiseValue twoBranchStep (nextValue twoBranchValue) K 41
        (twoBranchValue 41) =
      (1 / 2) ^ K * (1 - (1 / 10) ^ K) ^ 40 + (1 - (1 / 2) ^ K) * (1 - (197 / 200) ^ K)) ∧
    18 / 100 < stepwiseValue twoBranchStep (nextValue twoBranchValue) 2 41 (twoBranchValue 41) ∧
    stepwiseValue twoBranchStep (nextValue twoBranchValue) 5 41 (twoBranchValue 41) < 11 / 100 := by
  have hformula : ∀ (K : ℕ) [NeZero K], stepwiseValue twoBranchStep (nextValue twoBranchValue) K 41
      (twoBranchValue 41) =
        (1 / 2) ^ K * (1 - (1 / 10) ^ K) ^ 40 + (1 - (1 / 2) ^ K) * (1 - (197 / 200) ^ K) := by
    intro K _
    have hleaf : ∀ y : Fin 41 → Bool, twoBranchValue 41 y =
        if ∀ s : Fin 41, 0 < (s : ℕ) → y s = true then 1 else 0 := fun y => by
      rw [twoBranchValue_succ]
      split_ifs <;> simp_all
    have hP : ∀ b : Bool, (stepwiseLaw twoBranchStep (nextValue twoBranchValue) K 41
        (Fin.cons b fun _ => true)).toReal =
          (if b then (1 / 2) ^ K else 1 - (1 / 2) ^ K) * ∏ s : Fin 40,
            (1 - (if b then 1 / 10 else if (s : ℕ) = 0 then 197 / 200 else 0) ^ K) := by
      intro b
      rw [stepwiseLaw, seqLaw_apply, ENNReal.toReal_prod, Fin.prod_univ_succ]
      congr 1
      · simp only [Fin.val_zero, Fin.cons_zero]
        cases b
        · rw [bestOfN_false, kept_zero]; simp
        · rw [kept_zero]; simp
      · refine prod_congr rfl fun s _ => ?_
        simp only [Fin.val_succ, Fin.cons_succ]
        rw [kept_succ]
        simp
    rw [stepwiseValue, ← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool]
    have hz : ∀ (b : Bool) (z : Fin 40 → Bool), twoBranchValue 41 (Fin.cons b z) =
        if z = fun _ => true then 1 else 0 := fun b z => by
      rw [hleaf]
      congr 1
      apply propext
      rw [Fin.forall_fin_succ, funext_iff]
      simp
    simp only [Fin.consEquiv_apply, hz, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
      ↓reduceIte, hP]
    have h0 : (0 : ℝ) ^ K = 0 := zero_pow (NeZero.ne K)
    have hB : ∏ s : Fin 40, (1 - (if false = true then (1 : ℝ) / 10 else
        if (s : ℕ) = 0 then 197 / 200 else 0) ^ K) = 1 - (197 / 200) ^ K := by
      rw [Fin.prod_univ_succ]
      simp [h0]
    rw [hB]
    simp only [Fin.prod_const, ↓reduceIte, Bool.false_eq_true]
  refine ⟨fun t ht h => ?_, fun y => ?_, ?_, hformula, ?_, ?_⟩
  · rcases t with _ | t
    · simp only [twoBranchStep, twoBranchValue_succ, ↓reduceDIte, Fintype.sum_bool, stepCoin_true,
        stepCoin_false]
      simp [Fin.snoc, twoBranchValue]
      norm_num
    · have hpow : (9 / 10 : ℝ) ^ (40 - t) = 9 / 10 * (9 / 10) ^ (39 - t) := by
        rw [show 40 - t = 39 - t + 1 by omega, pow_succ]
        ring
      rw [twoBranchValue_succ, Fintype.sum_bool]
      simp only [twoBranchValue_succ, forall_snoc_pos, snoc_zero, Nat.zero_lt_succ, forall_const,
        and_true, Bool.false_eq_true, and_false, ↓reduceIte, mul_zero, add_zero,
        Nat.add_one_ne_zero]
      rw [twoBranchStep_succ]
      split_ifs <;> simp_all [stepCoin_true]
  · rw [twoBranchValue_succ]
    split_ifs <;> simp_all
  · simp only [twoBranchValue_succ]
    norm_num
  · rw [hformula 2]; norm_num
  · rw [hformula 5]; norm_num

/-- **Mean rewards in an example with graded rewards.** For a beginning $h$ of $t$ steps true and
false: the value $11/20$ for $t = 0$; $3/5$ if the first step is true; $1/2$ if it is false and
$t = 1$; and for $t \ge 2$ with a false first step, $1$ if the second step is true and $0$
otherwise.

Source: introduced here. -/
noncomputable def gradedValue (t : ℕ) (h : Fin t → Bool) : ℝ :=
  if ht : t = 0 then 11 / 20
  else if h ⟨0, by omega⟩ then 3 / 5
  else if ht1 : t = 1 then 1 / 2
  else if h ⟨1, by omega⟩ then 1 else 0

/-- **For graded rewards the comparison can reverse: when a fair first step chooses between a sure
reward 3/5 and an independent fair coin with rewards 0 and 1, keeping the better of two independent
candidates at each step by the mean reward under the model alone earns 51/80 in the mean, the larger
reward of two independent complete solutions 59/80.** Take solutions of two steps, each step true or
false with probability $1/2$, independently. If the first step is true, the reward is $3/5$;
otherwise it is $1$ if the second step is true and $0$ if not. Let $v(h)$ be the mean reward of the
model continuing alone after the beginning $h$: $11/20$ at the start, $3/5$ after true, $1/2$ after
false. Then

1. $v(h) = \frac12 v(h\,\mathrm{true}) + \frac12 v(h\,\mathrm{false})$ for the beginnings of fewer
   than two steps, and the rewards lie in $[0, 1]$;
2. when at each of the two steps two independent candidates are drawn and one with the larger $v$ is
   kept, ties broken by true, the mean reward is $51/80$;
3. the mean of the larger reward of two independent complete solutions is $59/80$.

Source: derived here. -/
theorem graded_rewards :
    IsContinuationValue (fun _ _ => stepCoin ⟨1 / 2, by norm_num, by norm_num⟩) 2 gradedValue ∧
    (∀ y, gradedValue 2 y ∈ Set.Icc (0 : ℝ) 1) ∧
    stepwiseValue (fun _ _ => stepCoin ⟨1 / 2, by norm_num, by norm_num⟩) (nextValue gradedValue)
      2 2 (gradedValue 2) = 51 / 80 ∧
    ∑ y, ∑ z, (seqLaw (fun _ _ => stepCoin ⟨1 / 2, by norm_num, by norm_num⟩) 2 y).toReal *
      (seqLaw (fun _ _ => stepCoin ⟨1 / 2, by norm_num, by norm_num⟩) 2 z).toReal *
        max (gradedValue 2 y) (gradedValue 2 z) = 59 / 80 := by
  set c : PMF Bool := stepCoin ⟨1 / 2, by norm_num, by norm_num⟩ with hc
  have hcb : ∀ b, (c b).toReal = 1 / 2 := fun b => by
    cases b
    · rw [hc, stepCoin_false]; norm_num
    · rw [hc, stepCoin_true]
  have v1 : ∀ b, gradedValue 1 (Fin.snoc Fin.elim0 b) = if b then 3 / 5 else 1 / 2 := fun b => by
    cases b <;> simp [gradedValue, Fin.snoc]
  have v2 : ∀ a b, gradedValue 2 (Fin.snoc (Fin.snoc Fin.elim0 a) b) =
      if a then 3 / 5 else if b then 1 else 0 := fun a b => by
    cases a <;> cases b <;> simp [gradedValue, Fin.snoc]
  have hfirst : ∀ h : Fin 1 → Bool, ∃ a, h = Fin.snoc Fin.elim0 a := fun h =>
    ⟨h 0, funext fun i => by fin_cases i; rfl⟩
  refine ⟨fun t ht h => ?_, fun y => ?_, ?_, ?_⟩
  · interval_cases t
    · obtain rfl : h = Fin.elim0 := Subsingleton.elim _ _
      rw [Fintype.sum_bool]
      change gradedValue 0 Fin.elim0 = (c true).toReal * gradedValue 1 (Fin.snoc Fin.elim0 true) +
        (c false).toReal * gradedValue 1 (Fin.snoc Fin.elim0 false)
      rw [v1, v1, hcb, hcb]
      simp only [gradedValue, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true]
      norm_num
    · obtain ⟨a, rfl⟩ := hfirst h
      rw [Fintype.sum_bool]
      change gradedValue 1 (Fin.snoc Fin.elim0 a) =
        (c true).toReal * gradedValue 2 (Fin.snoc (Fin.snoc Fin.elim0 a) true) +
          (c false).toReal * gradedValue 2 (Fin.snoc (Fin.snoc Fin.elim0 a) false)
      rw [v1, v2, v2, hcb, hcb]
      cases a <;> norm_num
  · simp only [gradedValue]
    split_ifs <;> norm_num
  · have k0 : ∀ b, (bestOfN c (nextValue gradedValue 0 Fin.elim0) 2 b).toReal =
        if b then 3 / 4 else 1 / 4 := fun b => by
      have ht : (bestOfN c (nextValue gradedValue 0 Fin.elim0) 2 true).toReal = 3 / 4 := by
        rw [bestOfN_true_of_le _ (by simp only [nextValue, v1]; norm_num), hcb]
        norm_num
      cases b
      · rw [bestOfN_false, ht]; norm_num
      · rw [ht]; rfl
    have k1 : ∀ a b, (bestOfN c (nextValue gradedValue 1 (Fin.snoc Fin.elim0 a)) 2 b).toReal =
        if b then 3 / 4 else 1 / 4 := fun a b => by
      have ht : (bestOfN c (nextValue gradedValue 1 (Fin.snoc Fin.elim0 a)) 2 true).toReal =
          3 / 4 := by
        rw [bestOfN_true_of_le _ (by simp only [nextValue, v2]; cases a <;> norm_num), hcb]
        norm_num
      cases b
      · rw [bestOfN_false, ht]; norm_num
      · rw [ht]; rfl
    rw [stepwiseValue, stepwiseLaw, sum_seqLaw_succ, sum_seqLaw_succ, sum_seqLaw_zero]
    simp only [Fintype.sum_bool]
    change (bestOfN c (nextValue gradedValue 0 Fin.elim0) 2 true).toReal *
        ((bestOfN c (nextValue gradedValue 1 (Fin.snoc Fin.elim0 true)) 2 true).toReal *
            gradedValue 2 (Fin.snoc (Fin.snoc Fin.elim0 true) true) +
          (bestOfN c (nextValue gradedValue 1 (Fin.snoc Fin.elim0 true)) 2 false).toReal *
            gradedValue 2 (Fin.snoc (Fin.snoc Fin.elim0 true) false)) +
      (bestOfN c (nextValue gradedValue 0 Fin.elim0) 2 false).toReal *
        ((bestOfN c (nextValue gradedValue 1 (Fin.snoc Fin.elim0 false)) 2 true).toReal *
            gradedValue 2 (Fin.snoc (Fin.snoc Fin.elim0 false) true) +
          (bestOfN c (nextValue gradedValue 1 (Fin.snoc Fin.elim0 false)) 2 false).toReal *
            gradedValue 2 (Fin.snoc (Fin.snoc Fin.elim0 false) false)) = _
    simp only [k0, k1, v2, ↓reduceIte, Bool.false_eq_true]
    norm_num
  · have hP : ∀ y : Fin 2 → Bool, (seqLaw (fun _ _ => c) 2 y).toReal = 1 / 4 := fun y => by
      rw [seqLaw_apply, ENNReal.toReal_prod, Fin.prod_univ_two, hcb, hcb]
      norm_num
    have hsum : ∀ f : (Fin 2 → Bool) → ℝ, ∑ y, f y =
        ∑ a : Bool, ∑ b : Bool, f ((piFinTwoEquiv fun _ => Bool).symm (a, b)) := fun f => by
      rw [← (piFinTwoEquiv fun _ => Bool).symm.sum_comp, Fintype.sum_prod_type]
    simp only [hP, hsum, Fintype.sum_bool, piFinTwoEquiv_symm_apply, gradedValue]
    norm_num

end Cslib.MachineLearning.VerifiableRewards.BestCandidateAtEachStep
