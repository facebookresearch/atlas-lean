/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.BellmanRank
import MathlibExt.Probability.FiniteProbability
import Mathlib.Tactic

/-!
# Bellman rank of tabular and low-rank processes

Fix a contextual decision process with horizon $H$ on contexts $\mathcal X$ and actions
$\mathcal A$, and a class $\mathcal F$ of value functions, each with a policy. Its Bellman rank
with norm parameter $\zeta$ is the least number of coordinates of a factorization
$\mathcal E(f, \pi_{f'}, h) = \langle \nu_h(f'), \xi_h(f) \rangle$ of the average Bellman errors
with $\lVert \nu_h(f') \rVert_2 \lVert \xi_h(f) \rVert_2 \le \zeta$. Which processes have a small
one?

* `contextBellmanError`, `bellmanError_eq_sum`: with finitely many contexts, the average Bellman
  error at a step is the sum over the contexts of the probability of reaching the context under
  the roll-in policy times the Bellman error at that context.
* `bellmanRank_le_card_of_sum`: if for every step $h < H$ the average Bellman errors are
  $\sum_{l} w_{f'}(l)\, e_f(l)$ over a finite index type $L$, with
  $\sqrt{\sum_l w_{f'}(l)^2} \sqrt{\sum_l e_f(l)^2} \le \zeta$, the Bellman rank with norm
  parameter $\zeta$ is at most the cardinality of $L$.
* `bellmanRank_le_card_of_mixture`: with finitely many contexts, if for every step $h < H$ the law
  of the context under every roll-in policy of the class is a mixture
  $\sum_{l} w_{f'}(h, l)\, Z_{h,l}$ of laws $Z_{h,l}$ of the step alone, indexed by a finite type
  $L$, with nonnegative weights summing to $1$, and every value function of the class satisfies
  $|f| \le C$, then the Bellman rank with norm parameter $\zeta \ge (2C+1)\sqrt{|L|}$ is at most
  the cardinality of $L$.
* `bellmanRank_le_card`: with finitely many contexts and $|f| \le C$ on the class, the Bellman
  rank with norm parameter $\zeta \ge (2C+1)\sqrt{|\mathcal X|}$ is at most the number of
  contexts.
* `bellmanRank_le_of_lowRank`: with finitely many contexts, if the transition laws factor as
  $P(x' \mid x, a) = \langle \varphi(x,a), \mu(x') \rangle$ with $d \ge 1$ coordinates,
  $\sqrt{\sum_i \varphi(x,a)_i^2} \le B$ and $\sum_{x'} \sqrt{\sum_i \mu(x')_i^2} \le B'$, and
  $|f| \le C$ on the class, then the Bellman rank with norm parameter
  $\zeta \ge \max(2C+1, B B' (2C+1))$ is at most $d$.

**Reading.** In each case the average Bellman error is the mean of a quantity of the evaluated
function over a quantity of the roll-in policy — the law of the context, the mean feature vector
or the law of the latent state — which is exactly a factorization with as many coordinates as that
quantity has.

## Conventions

Steps are numbered from $0$: step $h$ here is level $h+1$ in the numbering $1, \dots, H$ of the
source. Each bound names the norm parameter for which it holds, since the Bellman rank is defined
with one.

## References

* [N. Jiang, A. Krishnamurthy, A. Agarwal, J. Langford and R. E. Schapire, *Contextual Decision
  Processes with Low Bellman Rank are PAC-Learnable* (Section 3)][jiang2016contextual],
  arXiv:1610.09512v2.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

namespace ContextualDecisionProcess

open Finset MeasureTheory Matrix

variable {X A : Type*} {H : ℕ} {level : X → Fin (H + 1)} [MeasurableSpace X]
  [MeasurableSingletonClass X]

/-- **Bellman error at one context.** Let $M$ be a model of a contextual decision process with
horizon $H$ on contexts $\mathcal X$, whose singletons are measurable, and actions $\mathcal A$,
let $f : \mathcal X \times \mathcal A \to \mathbb R$ be a value function, $\pi$ a deterministic
policy, $h$ a step and $x$ a context. The Bellman error of $f$ at $x$ is

$$
\mathcal E_x(f, \pi, h) = f(x, \pi(x)) - \mathbb E\big[r + f(x', \pi(x'))\big],
$$

the reward $r$ and the next context $x'$ drawn at $(x, \pi(x))$, with the term $f(x', \pi(x'))$
replaced by $0$ when $H \le h + 1$. The average Bellman error at step $h$ is its mean over the
context reached after $h$ steps.

Source: derived here, as the integrand of the average Bellman error of
[N. Jiang, A. Krishnamurthy, A. Agarwal, J. Langford and R. E. Schapire, *Contextual Decision
Processes with Low Bellman Rank are PAC-Learnable* (Definition 2)][jiang2016contextual]. -/
noncomputable def contextBellmanError (M : ContextualDecisionProcess X A level)
    (f : X → A → ℝ) (π : X → A) (h : ℕ) (x : X) : ℝ :=
  f x (π x) - ∫ z, (z.1 + if h + 1 < H then f z.2 (π z.2) else 0) ∂M.stepLaw x (π x)

-- The Bellman error at a context is bounded when the value function is.
private theorem abs_contextBellmanError_le [Countable X]
    {M : ContextualDecisionProcess X A level} {f : X → A → ℝ} {C : ℝ} (hf : ∀ x a, |f x a| ≤ C)
    (π : X → A) (h : ℕ) (x : X) : |M.contextBellmanError f π h x| ≤ 2 * C + 1 := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hf x (π x))
  have hV : ∀ x', |if h + 1 < H then f x' (π x') else 0| ≤ C := fun x' ↦ by
    split_ifs with hH
    · exact hf _ _
    · simpa using hC
  rw [contextBellmanError, M.integral_stepLaw_add x (π x) hV]
  have hr := M.meanReward_mem_Icc x (π x)
  have hint : |∫ x', (if h + 1 < H then f x' (π x') else 0) ∂(M.trans x (π x)).toMeasure| ≤ C := by
    have h := norm_integral_le_of_norm_le_const (μ := (M.trans x (π x)).toMeasure) (C := C)
      (f := fun x' ↦ if h + 1 < H then f x' (π x') else 0)
      (Filter.Eventually.of_forall fun x' ↦ by simpa [Real.norm_eq_abs] using hV x')
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h
  have h1 := hf x (π x)
  rw [abs_le] at h1 hint ⊢
  exact ⟨by linarith [hr.2], by linarith [hr.1]⟩

/-- **The average Bellman error as a sum over the contexts.** Let $M$ be a model of a contextual
decision process with horizon $H$ on finitely many contexts $\mathcal X$, whose singletons are
measurable, and actions $\mathcal A$, let $f$ be a value function, $\pi$ and $\pi'$ deterministic
policies and $h$ a step. Then

$$
\mathcal E(f, \pi, h) = \sum_{x \in \mathcal X} \mathbb P^\pi(x_h = x)\,\mathcal E_x(f, \pi', h),
$$

with $\mathbb P^\pi(x_h = x)$ the probability that the roll-in policy $\pi$ reaches $x$ after $h$
steps and $\mathcal E_x(f, \pi', h)$ the Bellman error of $f$ at the context $x$.

Source: derived here. -/
theorem bellmanError_eq_sum [Fintype X] (M : ContextualDecisionProcess X A level)
    (f : X → A → ℝ) (π π' : X → A) (h : ℕ) :
    M.bellmanError f π π' h =
      ∑ x, (M.contextLaw π h x).toReal * M.contextBellmanError f π' h x := by
  rw [bellmanError, PMF.integral_eq_sum]
  exact sum_congr rfl fun x _ ↦ by rw [smul_eq_mul, contextBellmanError]

-- The Euclidean norm of a vector as the square root of the sum of the squares.
private theorem sqrt_sum_sq_eq_norm {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    Real.sqrt (∑ i, v i ^ 2) = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ := by
  rw [EuclideanSpace.norm_eq]
  exact congrArg Real.sqrt (sum_congr rfl fun i _ ↦ by
    simp [Real.norm_eq_abs, sq_abs])

/-- **A factorization over a finite index type bounds the Bellman rank.** Let $M$ be a model of a
contextual decision process with horizon $H$ on contexts $\mathcal X$, whose singletons are
measurable, and actions $\mathcal A$, let $\mathcal F$ be a class of value functions, each with a
policy $\pi_f$, let $L$ be a finite type and $\zeta$ a real number. Suppose that for every step
$h < H$ and all $f, f' \in \mathcal F$ there are real numbers $w_{f'}(h, l)$ and $e_f(h, l)$,
indexed by $l \in L$, with

$$
\mathcal E(f, \pi_{f'}, h) = \sum_{l \in L} w_{f'}(h, l)\, e_f(h, l)
$$

and

$$
\sqrt{\sum_{l} w_{f'}(h, l)^2} \ \sqrt{\sum_{l} e_f(h, l)^2} \le \zeta .
$$

Then the Bellman rank of $M$ and $\mathcal F$ with norm parameter $\zeta$ is at most the
cardinality of $L$.

Source: derived here. -/
theorem bellmanRank_le_card_of_sum {L : Type*} [Fintype L]
    (M : ContextualDecisionProcess X A level) (pol : (X → A → ℝ) → X → A) (𝓕 : Set (X → A → ℝ))
    (ζ : ℝ) {w e : (X → A → ℝ) → ℕ → L → ℝ}
    (hfac : ∀ h < H, ∀ f' ∈ 𝓕, ∀ f ∈ 𝓕,
      M.bellmanError f (pol f') (pol f) h = ∑ l, w f' h l * e f h l)
    (hnorm : ∀ h < H, ∀ f' ∈ 𝓕, ∀ f ∈ 𝓕,
      Real.sqrt (∑ l, w f' h l ^ 2) * Real.sqrt (∑ l, e f h l ^ 2) ≤ ζ) :
    M.bellmanRank pol 𝓕 ζ ≤ Fintype.card L := by
  classical
  refine M.bellmanRank_le pol 𝓕 ζ fun h hh ↦ ?_
  set σ := (Fintype.equivFin L).symm with hσ
  refine ⟨Matrix.of fun f' i ↦ w f'.1 h (σ i), Matrix.of fun f i ↦ e f.1 h (σ i), ?_, ?_⟩
  · ext f' f
    rw [bellmanErrorMatrix, hfac h hh f'.1 f'.2 f.1 f.2, Matrix.mul_apply]
    exact (Equiv.sum_comp σ fun l ↦ w f'.1 h l * e f.1 h l).symm
  · intro f' f
    rw [← sqrt_sum_sq_eq_norm, ← sqrt_sum_sq_eq_norm]
    simp only [Matrix.of_apply]
    rw [Equiv.sum_comp σ fun l ↦ w f'.1 h l ^ 2, Equiv.sum_comp σ fun l ↦ e f.1 h l ^ 2]
    exact hnorm h hh f'.1 f'.2 f.1 f.2

-- The square root of the sum of the squares of finitely many reals bounded by `b ≥ 0` is at most
-- `b` times the square root of the cardinality.
private theorem sqrt_sum_sq_le {ι : Type*} [Fintype ι] {v : ι → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hv : ∀ i, |v i| ≤ b) : Real.sqrt (∑ i, v i ^ 2) ≤ b * Real.sqrt (Fintype.card ι) := by
  have hsum : ∑ i, v i ^ 2 ≤ Fintype.card ι * b ^ 2 := by
    calc ∑ i, v i ^ 2 ≤ ∑ _i : ι, b ^ 2 :=
          sum_le_sum fun i _ ↦ by nlinarith [sq_abs (v i), abs_nonneg (v i), hv i]
      _ = Fintype.card ι * b ^ 2 := by rw [sum_const, card_univ, nsmul_eq_mul]
  calc Real.sqrt (∑ i, v i ^ 2) ≤ Real.sqrt (Fintype.card ι * b ^ 2) := Real.sqrt_le_sqrt hsum
    _ = b * Real.sqrt (Fintype.card ι) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hb, mul_comm]

-- The square root of the sum of the squares of finitely many nonnegative reals summing to one is
-- at most one.
private theorem sqrt_sum_sq_le_one {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i)
    (hsum : ∑ i, v i = 1) : Real.sqrt (∑ i, v i ^ 2) ≤ 1 := by
  have hle : ∀ i, v i ≤ 1 := fun i ↦ by
    rw [← hsum]
    exact single_le_sum (fun j _ ↦ hv j) (mem_univ i)
  have : ∑ i, v i ^ 2 ≤ 1 := by
    calc ∑ i, v i ^ 2 ≤ ∑ i, v i := sum_le_sum fun i _ ↦ by
          rw [sq]
          exact mul_le_of_le_one_right (hv i) (hle i)
      _ = 1 := hsum
  calc Real.sqrt (∑ i, v i ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt this
    _ = 1 := Real.sqrt_one

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
-- A contextual decision process has a nonempty context space: its initial law is a probability
-- mass function.
private theorem nonempty_of_cdp (M : ContextualDecisionProcess X A level) : Nonempty X := by
  by_contra hX
  rw [not_nonempty_iff] at hX
  simpa using M.init.tsum_coe

-- The Euclidean norm of a linear combination is at most the combination of the norms.
private theorem sqrt_sum_sq_comb_le {ι κ : Type*} [Fintype ι] [Fintype κ] (c : κ → ℝ)
    (v : κ → ι → ℝ) : Real.sqrt (∑ i, (∑ k, c k * v k i) ^ 2) ≤
      ∑ k, |c k| * Real.sqrt (∑ i, v k i ^ 2) := by
  rw [sqrt_sum_sq_eq_norm]
  have hlin : (WithLp.toLp 2 (fun i ↦ ∑ k, c k * v k i) : EuclideanSpace ℝ ι)
      = ∑ k, c k • (WithLp.toLp 2 (v k) : EuclideanSpace ℝ ι) := by
    ext i
    simp [Finset.sum_apply]
  rw [hlin]
  calc ‖∑ k, c k • (WithLp.toLp 2 (v k) : EuclideanSpace ℝ ι)‖
      ≤ ∑ k, ‖c k • (WithLp.toLp 2 (v k) : EuclideanSpace ℝ ι)‖ := norm_sum_le _ _
    _ = ∑ k, |c k| * Real.sqrt (∑ i, v k i ^ 2) := by
        simp [norm_smul, Real.norm_eq_abs, sqrt_sum_sq_eq_norm]

/-- **A mixture of fixed laws of the context bounds the Bellman rank.** Let $M$ be a model of a
contextual decision process with horizon $H$ on finitely many contexts $\mathcal X$, whose
singletons are measurable, and actions $\mathcal A$, and let $\mathcal F$ be a class of value
functions, each with a policy $\pi_f$ and with $|f(x, a)| \le C$ for all $x$ and $a$. Let $L$ be a
finite type and $Z_{h,l}$, for a step $h$ and $l \in L$, laws of the context that do not depend on
the policy. Suppose that for every step $h < H$ and every $f' \in \mathcal F$ there are
nonnegative weights $w_{f'}(h, l)$ summing to $1$ with

$$
\mathbb P^{\pi_{f'}}(x_h = x) = \sum_{l \in L} w_{f'}(h, l)\, Z_{h,l}(x) \qquad
\text{for every context } x .
$$

Then for every $\zeta \ge (2C+1)\sqrt{|L|}$ the Bellman rank of $M$ and $\mathcal F$ with norm
parameter $\zeta$ is at most the cardinality of $L$.

Source: derived here; the mixture is the form of the law of the observations in the reactive
partially observable processes of [N. Jiang, A. Krishnamurthy, A. Agarwal, J. Langford and
R. E. Schapire, *Contextual Decision Processes with Low Bellman Rank are PAC-Learnable*
(Section 3)][jiang2016contextual]. -/
theorem bellmanRank_le_card_of_mixture [Finite X] {L : Type*} [Fintype L]
    (M : ContextualDecisionProcess X A level) (pol : (X → A → ℝ) → X → A) (𝓕 : Set (X → A → ℝ))
    {C ζ : ℝ} (Z : ℕ → L → PMF X) {w : (X → A → ℝ) → ℕ → L → ℝ}
    (hw : ∀ h < H, ∀ f' ∈ 𝓕, ∀ l, 0 ≤ w f' h l)
    (hw1 : ∀ h < H, ∀ f' ∈ 𝓕, ∑ l, w f' h l = 1)
    (hmix : ∀ h < H, ∀ f' ∈ 𝓕, ∀ x,
      (M.contextLaw (pol f') h x).toReal = ∑ l, w f' h l * (Z h l x).toReal)
    (hC : ∀ f ∈ 𝓕, ∀ x a, |f x a| ≤ C)
    (hζ : (2 * C + 1) * Real.sqrt (Fintype.card L) ≤ ζ) :
    M.bellmanRank pol 𝓕 ζ ≤ Fintype.card L := by
  have := Fintype.ofFinite X
  set e : (X → A → ℝ) → ℕ → L → ℝ := fun f h l ↦
    ∑ x, (Z h l x).toReal * M.contextBellmanError f (pol f) h x with he
  have habs : ∀ f ∈ 𝓕, ∀ h l, |e f h l| ≤ 2 * C + 1 := by
    intro f hf h l
    have hb : ∀ x, |M.contextBellmanError f (pol f) h x| ≤ 2 * C + 1 := fun x ↦
      abs_contextBellmanError_le (hC f hf) (pol f) h x
    calc |e f h l| ≤ ∑ x, |(Z h l x).toReal * M.contextBellmanError f (pol f) h x| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ x, (Z h l x).toReal * (2 * C + 1) := by
          refine sum_le_sum fun x _ ↦ ?_
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_mul_of_nonneg_left (hb x) ENNReal.toReal_nonneg
      _ = 2 * C + 1 := by
          rw [← sum_mul, MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one, one_mul]
  refine bellmanRank_le_card_of_sum M pol 𝓕 ζ (w := w) (e := e) (fun h hh f' hf' f hf ↦ ?_)
    (fun h hh f' hf' f hf ↦ ?_)
  · rw [M.bellmanError_eq_sum f (pol f') (pol f) h]
    have hterm : ∀ x, (M.contextLaw (pol f') h x).toReal * M.contextBellmanError f (pol f) h x =
        ∑ l, w f' h l * ((Z h l x).toReal * M.contextBellmanError f (pol f) h x) := fun x ↦ by
      rw [hmix h hh f' hf' x, sum_mul]
      exact sum_congr rfl fun l _ ↦ by ring
    rw [sum_congr rfl fun x _ ↦ hterm x, Finset.sum_comm]
    exact sum_congr rfl fun l _ ↦ by rw [he, mul_sum]
  · have h1 := sqrt_sum_sq_le_one (hw h hh f' hf') (hw1 h hh f' hf')
    obtain ⟨x₀⟩ := M.nonempty_of_cdp
    have hC0 : 0 ≤ C := (abs_nonneg (f x₀ (pol f x₀))).trans (hC f hf x₀ (pol f x₀))
    have h2 := sqrt_sum_sq_le (b := 2 * C + 1) (by linarith) (habs f hf h)
    calc Real.sqrt (∑ l, w f' h l ^ 2) * Real.sqrt (∑ l, e f h l ^ 2)
        ≤ 1 * ((2 * C + 1) * Real.sqrt (Fintype.card L)) :=
          mul_le_mul h1 h2 (Real.sqrt_nonneg _) zero_le_one
      _ ≤ ζ := by rw [one_mul]; exact hζ

/-- **Finitely many contexts bound the Bellman rank.** Let $M$ be a model of a contextual decision
process with horizon $H$ on finitely many contexts $\mathcal X$, whose singletons are measurable,
and actions $\mathcal A$, and let $\mathcal F$ be a class of value functions, each with a policy
$\pi_f$ and with $|f(x, a)| \le C$ for all $x$ and $a$. Then for every
$\zeta \ge (2C+1)\sqrt{|\mathcal X|}$ the Bellman rank of $M$ and $\mathcal F$ with norm parameter
$\zeta$ is at most the number of contexts. In an episodic process with finitely many states whose
contexts are the pairs of a level and a state, this number is $H + 1$ times the number of states.

Source: [N. Jiang, A. Krishnamurthy, A. Agarwal, J. Langford and R. E. Schapire, *Contextual
Decision Processes with Low Bellman Rank are PAC-Learnable* (Section 3)][jiang2016contextual], in
substance. -/
theorem bellmanRank_le_card [Fintype X] (M : ContextualDecisionProcess X A level)
    (pol : (X → A → ℝ) → X → A) (𝓕 : Set (X → A → ℝ)) {C ζ : ℝ}
    (hC : ∀ f ∈ 𝓕, ∀ x a, |f x a| ≤ C)
    (hζ : (2 * C + 1) * Real.sqrt (Fintype.card X) ≤ ζ) :
    M.bellmanRank pol 𝓕 ζ ≤ Fintype.card X := by
  classical
  refine bellmanRank_le_card_of_mixture M pol 𝓕 (fun _ x ↦ PMF.pure x)
    (w := fun f' h x ↦ (M.contextLaw (pol f') h x).toReal) (fun h hh f' hf' l ↦
      ENNReal.toReal_nonneg) (fun h hh f' hf' ↦ ?_) (fun h hh f' hf' x ↦ ?_) hC hζ
  · exact MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one _
  · rw [sum_eq_single x]
    · simp
    · intro l _ hne
      rw [PMF.pure_apply, ite_eq_right (fun hx ↦ hne hx.symm)]
      simp
    · simp

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
-- With finitely many contexts, a factorization of the transition laws factors the law of the
-- context after one step.
private theorem contextLaw_succ_toReal_eq [Fintype X] {d : ℕ}
    {M : ContextualDecisionProcess X A level} {φ : X → A → Fin d → ℝ} {μ : X → Fin d → ℝ}
    (hlr : ∀ x a x', ((M.trans x a) x').toReal = ∑ i, φ x a i * μ x' i) (π : X → A) (k : ℕ)
    (x' : X) :
    (M.contextLaw π (k + 1) x').toReal =
      ∑ i, (∑ x, (M.contextLaw π k x).toReal * φ x (π x) i) * μ x' i := by
  rw [contextLaw, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun x _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  rw [sum_congr rfl fun x _ ↦ by rw [ENNReal.toReal_mul, hlr x (π x) x', mul_sum],
    sum_comm]
  exact sum_congr rfl fun i _ ↦ by rw [sum_mul]; exact sum_congr rfl fun x _ ↦ by ring

/-- **Factorized transition laws bound the Bellman rank by the number of coordinates.** Let $M$ be
a model of a contextual decision process with horizon $H$ on finitely many contexts $\mathcal X$,
whose singletons are measurable, and actions $\mathcal A$, and let $\mathcal F$ be a class of
value functions, each with a policy $\pi_f$ and with $|f(x, a)| \le C$ for all $x$ and $a$.
Suppose that the transition laws factor through $d \ge 1$ coordinates: there are
$\varphi : \mathcal X \times \mathcal A \to \mathbb R^d$ and
$\mu : \mathcal X \to \mathbb R^d$ with

$$
P(x' \mid x, a) = \langle \varphi(x, a), \mu(x') \rangle \qquad \text{for all } x, a, x' ,
$$

with $\lVert \varphi(x, a) \rVert_2 \le B$ for all $x$ and $a$ and
$\sum_{x'} \lVert \mu(x') \rVert_2 \le B'$. Then for every $\zeta \ge 2C+1$ with
$\zeta \ge B B' (2C+1)$ the Bellman rank of $M$ and $\mathcal F$ with norm parameter $\zeta$ is at
most $d$.

Source: [N. Jiang, A. Krishnamurthy, A. Agarwal, J. Langford and R. E. Schapire, *Contextual
Decision Processes with Low Bellman Rank are PAC-Learnable* (Section 3)][jiang2016contextual], in
substance. -/
theorem bellmanRank_le_of_lowRank [Fintype X] {d : ℕ} (hd : 0 < d)
    (M : ContextualDecisionProcess X A level) (pol : (X → A → ℝ) → X → A) (𝓕 : Set (X → A → ℝ))
    {B B' C ζ : ℝ} {φ : X → A → Fin d → ℝ} {μ : X → Fin d → ℝ}
    (hlr : ∀ x a x', ((M.trans x a) x').toReal = ∑ i, φ x a i * μ x' i)
    (hφ : ∀ x a, Real.sqrt (∑ i, φ x a i ^ 2) ≤ B)
    (hμ : ∑ x', Real.sqrt (∑ i, μ x' i ^ 2) ≤ B')
    (hC : ∀ f ∈ 𝓕, ∀ x a, |f x a| ≤ C)
    (hζ : 2 * C + 1 ≤ ζ) (hζ' : B * B' * (2 * C + 1) ≤ ζ) :
    M.bellmanRank pol 𝓕 ζ ≤ d := by
  classical
  obtain ⟨x₀⟩ := M.nonempty_of_cdp
  set i₀ : Fin d := ⟨0, hd⟩ with hi₀
  set ν : (X → A → ℝ) → ℕ → Fin d → ℝ := fun f' h i ↦
    if h = 0 then (if i = i₀ then 1 else 0)
    else ∑ x, (M.contextLaw (pol f') (h - 1) x).toReal * φ x (pol f' x) i with hν
  set ξ : (X → A → ℝ) → ℕ → Fin d → ℝ := fun f h i ↦
    if h = 0 then
      (if i = i₀ then ∑ x, (M.init x).toReal * M.contextBellmanError f (pol f) 0 x else 0)
    else ∑ x', μ x' i * M.contextBellmanError f (pol f) h x' with hξ
  have hcard : M.bellmanRank pol 𝓕 ζ ≤ Fintype.card (Fin d) → M.bellmanRank pol 𝓕 ζ ≤ d := by
    simp
  refine hcard (bellmanRank_le_card_of_sum M pol 𝓕 ζ (w := ν) (e := ξ)
    (fun h hh f' hf' f hf ↦ ?_) (fun h hh f' hf' f hf ↦ ?_))
  · rcases Nat.eq_zero_or_pos h with rfl | hpos
    · rw [M.bellmanError_eq_sum f (pol f') (pol f) 0, sum_eq_single i₀, hν, hξ]
      · simp [contextLaw]
      · intro i _ hne
        simp [hν, hξ, hne]
      · simp
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      simp only [hν, hξ, Nat.succ_eq_add_one, Nat.succ_sub_one, Nat.add_one_ne_zero, ite_false]
      rw [M.bellmanError_eq_sum f (pol f') (pol f) (k + 1)]
      have hterm : ∀ x' : X, (M.contextLaw (pol f') (k + 1) x').toReal *
          M.contextBellmanError f (pol f) (k + 1) x' =
          ∑ i, (∑ x, (M.contextLaw (pol f') k x).toReal * φ x (pol f' x) i) *
            (μ x' i * M.contextBellmanError f (pol f) (k + 1) x') := fun x' ↦ by
        rw [contextLaw_succ_toReal_eq hlr (pol f') k x', sum_mul]
        exact sum_congr rfl fun i _ ↦ by ring
      rw [sum_congr rfl fun x' _ ↦ hterm x', Finset.sum_comm]
      exact sum_congr rfl fun i _ ↦ by rw [mul_sum]
  · have hC0 : 0 ≤ C := (abs_nonneg (f x₀ (pol f x₀))).trans (hC f hf x₀ (pol f x₀))
    have hcbe : ∀ x, |M.contextBellmanError f (pol f) h x| ≤ 2 * C + 1 := fun x ↦
      abs_contextBellmanError_le (hC f hf) (pol f) h x
    rcases Nat.eq_zero_or_pos h with rfl | hpos
    · have hν0 : ∑ i, ν f' 0 i ^ 2 = 1 := by
        rw [sum_eq_single i₀]
        · simp [hν]
        · intro i _ hne
          simp [hν, hne]
        · simp
      have hξ0 : ∑ i, ξ f 0 i ^ 2 =
          (∑ x, (M.init x).toReal * M.contextBellmanError f (pol f) 0 x) ^ 2 := by
        rw [sum_eq_single i₀]
        · simp [hξ]
        · intro i _ hne
          simp [hξ, hne]
        · simp
      have hc : |∑ x, (M.init x).toReal * M.contextBellmanError f (pol f) 0 x| ≤ 2 * C + 1 := by
        calc |∑ x, (M.init x).toReal * M.contextBellmanError f (pol f) 0 x|
            ≤ ∑ x, |(M.init x).toReal * M.contextBellmanError f (pol f) 0 x| :=
              abs_sum_le_sum_abs _ _
          _ ≤ ∑ x, (M.init x).toReal * (2 * C + 1) := by
              refine sum_le_sum fun x _ ↦ ?_
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
              exact mul_le_mul_of_nonneg_left (hcbe x) ENNReal.toReal_nonneg
          _ = 2 * C + 1 := by
              rw [← sum_mul, MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one, one_mul]
      rw [hν0, hξ0, Real.sqrt_one, one_mul, Real.sqrt_sq_eq_abs]
      exact hc.trans hζ
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      simp only [hν, hξ, Nat.succ_eq_add_one, Nat.succ_sub_one, Nat.add_one_ne_zero, ite_false]
      have hB : 0 ≤ B := (Real.sqrt_nonneg _).trans (hφ x₀ (pol f' x₀))
      have hnu : Real.sqrt (∑ i, (∑ x, (M.contextLaw (pol f') k x).toReal *
          φ x (pol f' x) i) ^ 2) ≤ B := by
        refine (sqrt_sum_sq_comb_le (fun x ↦ (M.contextLaw (pol f') k x).toReal)
          (fun x ↦ φ x (pol f' x))).trans ?_
        calc ∑ x, |(M.contextLaw (pol f') k x).toReal| * Real.sqrt (∑ i, φ x (pol f' x) i ^ 2)
            ≤ ∑ x, (M.contextLaw (pol f') k x).toReal * B := by
              refine sum_le_sum fun x _ ↦ ?_
              rw [abs_of_nonneg ENNReal.toReal_nonneg]
              exact mul_le_mul_of_nonneg_left (hφ x (pol f' x)) ENNReal.toReal_nonneg
          _ = B := by
              rw [← sum_mul, MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one, one_mul]
      have hxi : Real.sqrt (∑ i, (∑ x', μ x' i *
          M.contextBellmanError f (pol f) (k + 1) x') ^ 2) ≤ (2 * C + 1) * B' := by
        have hcomb := sqrt_sum_sq_comb_le (ι := Fin d) (κ := X)
          (fun x' ↦ M.contextBellmanError f (pol f) (k + 1) x') (fun x' i ↦ μ x' i)
        have hswap : ∀ i, (∑ x', μ x' i * M.contextBellmanError f (pol f) (k + 1) x') =
            ∑ x', M.contextBellmanError f (pol f) (k + 1) x' * μ x' i := fun i ↦
          sum_congr rfl fun x' _ ↦ by ring
        rw [sum_congr rfl fun i _ ↦ by rw [hswap i]]
        refine hcomb.trans ?_
        calc ∑ x', |M.contextBellmanError f (pol f) (k + 1) x'| * Real.sqrt (∑ i, μ x' i ^ 2)
            ≤ ∑ x', (2 * C + 1) * Real.sqrt (∑ i, μ x' i ^ 2) :=
              sum_le_sum fun x' _ ↦ mul_le_mul_of_nonneg_right (hcbe x') (Real.sqrt_nonneg _)
          _ = (2 * C + 1) * ∑ x', Real.sqrt (∑ i, μ x' i ^ 2) := by rw [mul_sum]
          _ ≤ (2 * C + 1) * B' := mul_le_mul_of_nonneg_left hμ (by linarith)
      calc Real.sqrt (∑ i, (∑ x, (M.contextLaw (pol f') k x).toReal * φ x (pol f' x) i) ^ 2) *
            Real.sqrt (∑ i, (∑ x', μ x' i * M.contextBellmanError f (pol f) (k + 1) x') ^ 2)
          ≤ B * ((2 * C + 1) * B') :=
            mul_le_mul hnu hxi (Real.sqrt_nonneg _) hB
        _ = B * B' * (2 * C + 1) := by ring
        _ ≤ ζ := hζ'

end ContextualDecisionProcess

end Cslib.Algorithms.Lean.MarkovDecision
