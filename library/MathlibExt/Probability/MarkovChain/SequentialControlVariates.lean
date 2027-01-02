/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.RewardPathLaw
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration

/-!
# Sequential control variates for Monte Carlo value estimates

For a finite Markov chain with a reward on the states and a discount factor $\gamma$, a table $W$ of
approximate values serves as a control variate: the corrected return of a path over $h$ steps is an
unbiased estimate of the value over $h$ steps with terminal value $W_0$, with a variance that
depends on the table only through its errors (`correctedReturn_mean_variance`). For $0 \le \gamma <
1$ and $M \ge 1$, re-estimating one table at every state by averages of $M$ corrected returns over
$h$ steps on fresh independent paths multiplies the expected squared Euclidean error by at most
$\rho = |S| (\gamma^{2h} + 4\gamma^2 / ((1 - \gamma^2) M))$ per round (`sqError_newTable_le`). This
gives a contraction when $\rho < 1$.

## Implementation notes

The chain is the path law `RewardPathLaw.pathLaw` (`P s' s` is the probability of a move from `s` to
`s'`); its transition rewards are not used. The first theorem is proved by induction on the horizon
along `integral_pathLaw_succ`; the second uses `ProbabilityTheory.iIndepFun_pi` for the average of a
round and Tonelli's theorem for the iteration. The law of each new table is the image of the product
of the current table law and the round law, modeling a round independent of the current table.

## References

* R. Munos, *Geometric Variance Reduction in Markov Chains: Application to Value Function and
  Gradient Estimation*, Journal of Machine Learning Research 7, 413–427, 2006 (not read;
  unverified): corrected returns with an approximate value as a control variate, and the geometric
  convergence of the iterated estimates.
* C. Jin, Z. Allen-Zhu, S. Bubeck and M. I. Jordan, *Is Q-learning Provably Efficient?*, full
  version, arXiv:1807.03765v1, Appendix C (not read; unverified), and M. G. Azar, I. Osband and
  R. Munos, *Minimax Regret Bounds for Reinforcement Learning*, ICML 2017, PMLR 70;
  arXiv:1703.05449v2, Section 5 and Eq. (26) (not read; unverified): the variance of the return of
  an episode as an expected sum of variances of the next value.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace MathlibExt.Probability.MarkovChain.SequentialControlVariates

open MathlibExt.Probability.MarkovChain.RewardPathLaw

variable {S : Type*} [Fintype S]

/-- **Value over $h$ steps with a terminal value.** Let $S$ be a finite set of states, $P(s', s)$
real weights, $r$ a real reward on the states and $\gamma$ a real number. When the weights are
nonnegative and each column sums to $1$, $P(s', s)$ is the probability of a move from $s$ to $s'$. A
table $W$ gives a real function $W_j$ on the states for each $j \ge 0$. The value over $h$ steps
with terminal value $W_0$ is defined by $V_0 = W_0$ and $V_{h+1}(s) = r(s) + \gamma \sum_{s'} P(s',
s) V_h(s')$; only $W_0$ enters.

Source: introduced here. -/
def value (P : Matrix S S ℝ) (r : S → ℝ) (γ : ℝ) (W : ℕ → S → ℝ) : ℕ → S → ℝ
  | 0, s => W 0 s
  | h + 1, s => r s + γ * ∑ s', P s' s * value P r γ W h s'

/-- **Corrected return of a path.** Let $S$ be a finite set of states, $P(s', s)$ real weights, $r$
a real reward on the states and $\gamma$ a real number. For a table $W$, giving a real function
$W_j$ on the states for each $j \ge 0$, and states $x_0, \dots, x_h$ of a path, the corrected return
over $h$ steps is $$W_h(x_0) + \sum_{t<h} \gamma^t \Bigl(r(x_t) + \gamma \sum_{s'} P(s', x_t)
W_{h-t-1}(s') - W_{h-t}(x_t)\Bigr).$$

Source: R. Munos, *Geometric Variance Reduction in Markov Chains: Application to Value Function and
Gradient Estimation*, Journal of Machine Learning Research 7, 413–427, 2006 (not read; unverified),
for the return of a path corrected by an approximate value used as a control variate; adapted: here
with a function $W_j$ for each number $j$ of steps to go. -/
def correctedReturn (P : Matrix S S ℝ) (r : S → ℝ) (γ : ℝ) (W : ℕ → S → ℝ) (h : ℕ)
    (x : Fin (h + 1) → S) : ℝ :=
  W h (x 0) + ∑ t : Fin h, γ ^ (t : ℕ) * (r (x t.castSucc) +
    γ * ∑ s', P s' (x t.castSucc) * W (h - t - 1) s' - W (h - t) (x t.castSucc))

/-- **Next-state error variance for transition probabilities and its extension to real weights.**
Let $S$ be a finite set of states, $P(s', s)$ real weights, $r$ a real reward on the states and
$\gamma$ a real number. For real functions $W_j$ on the states indexed by $j \ge 0$, let $D_j =
V_j-W_j$, where $V_0 = W_0$ and $V_{j+1}(s) = r(s) + \gamma \sum_{s'} P(s',s)V_j(s')$. Define
$$\sigma^2_j(s) = \sum_{s'} P(s', s) \Bigl(D_j(s') - \sum_{s''} P(s'', s) D_j(s'')\Bigr)^2.$$ When
the weights in column $s$ are nonnegative and sum to $1$, this is the variance of $D_j$ at the next
state given the current state $s$.

Source: introduced here. -/
def nextVariance (P : Matrix S S ℝ) (r : S → ℝ) (γ : ℝ) (W : ℕ → S → ℝ) (j : ℕ) (s : S) : ℝ :=
  ∑ s', P s' s * ((value P r γ W j s' - W j s') -
    ∑ s'', P s'' s * (value P r γ W j s'' - W j s'')) ^ 2

section Algebra

variable {P : Matrix S S ℝ} {r : S → ℝ} {γ : ℝ} {W : ℕ → S → ℝ}

-- Splitting off the first term of a discounted sum.
private theorem sum_pow_mul_succ {h : ℕ} (a : ℝ) (f : Fin (h + 1) → ℝ) :
    ∑ t : Fin (h + 1), a ^ (t : ℕ) * f t = f 0 + a * ∑ t : Fin h, a ^ (t : ℕ) * f t.succ := by
  rw [Fin.sum_univ_succ, mul_sum]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ]
  exact congrArg _ (sum_congr rfl fun _ _ => by ring)

-- The corrected return after a first step from `s`.
private theorem correctedReturn_cons (h : ℕ) (s : S) (x : Fin (h + 1) → S) :
    correctedReturn P r γ W (h + 1) (Fin.cons s x) =
      r s + γ * ∑ s', P s' s * W h s' + γ * (correctedReturn P r γ W h x - W h (x 0)) := by
  rw [correctedReturn, sum_pow_mul_succ, correctedReturn]
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.val_zero, ← Fin.succ_castSucc, Fin.cons_succ,
    Fin.val_succ, Nat.add_sub_add_right, tsub_zero, Nat.add_sub_cancel]
  ring

-- The error `D_h = V_h - W_h` of the table and the discounted sum of next-state variances.
private def dErr (P : Matrix S S ℝ) (r : S → ℝ) (γ : ℝ) (W : ℕ → S → ℝ) (h : ℕ) (y : S) : ℝ :=
  value P r γ W h y - W h y

private def sumVar (P : Matrix S S ℝ) (r : S → ℝ) (γ : ℝ) (W : ℕ → S → ℝ) (h : ℕ)
    (x : Fin (h + 1) → S) : ℝ :=
  ∑ t : Fin h, (γ ^ 2) ^ ((t : ℕ) + 1) * nextVariance P r γ W (h - t - 1) (x t.castSucc)

-- The error of the corrected return, measured from the value at the first state.
private def errAt (P : Matrix S S ℝ) (r : S → ℝ) (γ : ℝ) (W : ℕ → S → ℝ) (h : ℕ)
    (x : Fin (h + 1) → S) : ℝ :=
  correctedReturn P r γ W h x - value P r γ W h (x 0)

private theorem errAt_cons (h : ℕ) (s : S) (x : Fin (h + 1) → S) :
    errAt P r γ W (h + 1) (Fin.cons s x) = γ * (errAt P r γ W h x +
      (dErr P r γ W h (x 0) - ∑ s', P s' s * dErr P r γ W h s')) := by
  rw [errAt, errAt, correctedReturn_cons, Fin.cons_zero, value]
  simp only [dErr, mul_sub, sum_sub_distrib]
  ring

-- The discounted sum of next-state variances along a path after a first step from `s`.
private theorem sumVar_cons (h : ℕ) (s : S) (x : Fin (h + 1) → S) :
    sumVar P r γ W (h + 1) (Fin.cons s x) =
      γ ^ 2 * (nextVariance P r γ W h s + sumVar P r γ W h x) := by
  rw [sumVar, sumVar, Fin.sum_univ_succ, mul_add, mul_sum]
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.val_zero, ← Fin.succ_castSucc, Fin.cons_succ,
    Fin.val_succ, Nat.add_sub_add_right, tsub_zero, Nat.add_sub_cancel, zero_add, pow_one]
  exact congrArg _ (sum_congr rfl fun _ _ => by ring)

-- A variance at the next state is at most the largest square.
private theorem nextVariance_le (hP : ∀ i j, 0 ≤ P i j) (hcol : ∀ j, ∑ i, P i j = 1) (j : ℕ)
    (s : S) : nextVariance P r γ W j s ≤ ⨆ y, (value P r γ W j y - W j y) ^ 2 := by
  set D := fun y => value P r γ W j y - W j y
  set c := ∑ s', P s' s * D s'
  have hb : BddAbove (Set.range fun y => D y ^ 2) := (Set.finite_range _).bddAbove
  have e : nextVariance P r γ W j s = ∑ s', P s' s * D s' ^ 2 - c ^ 2 := by
    calc nextVariance P r γ W j s
        = ∑ s', (P s' s * D s' ^ 2 - 2 * c * (P s' s * D s') + c ^ 2 * P s' s) :=
          sum_congr rfl fun s' _ => by simp only [D, c]; ring
      _ = ∑ s', P s' s * D s' ^ 2 - 2 * c * c + c ^ 2 * ∑ s', P s' s := by
          rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
      _ = ∑ s', P s' s * D s' ^ 2 - c ^ 2 := by rw [hcol]; ring
  have hle : ∑ s', P s' s * D s' ^ 2 ≤ ∑ s', P s' s * ⨆ y, D y ^ 2 :=
    sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (le_ciSup hb s') (hP s' s)
  rw [← sum_mul, hcol, one_mul] at hle
  rw [e]
  nlinarith [sq_nonneg c]

end Algebra

variable [MeasurableSpace S] [DiscreteMeasurableSpace S] {P : Matrix S S ℝ}
  {q : S → S → Measure ℝ}

-- A function of finitely many values of a measurable map is integrable for a finite measure.
private theorem integrable_comp_finite {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Finite β] [MeasurableSingletonClass β] {μ : Measure α} [IsFiniteMeasure μ] {π : α → β}
    (hπ : Measurable π) (g : β → ℝ) : Integrable (fun a => g (π a)) μ := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun b => |g b|).bddAbove
  exact Integrable.of_bound ((measurable_of_finite g).comp hπ).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun a => by rw [Real.norm_eq_abs]; exact hC ⟨π a, rfl⟩)

private theorem integrable_states [∀ i j, IsFiniteMeasure (q i j)] {n : ℕ}
    (g : (Fin (n + 1) → S) → ℝ) (s : S) :
    Integrable (fun z : (Fin (n + 1) → S) × (Fin n → ℝ) => g z.1) (pathLaw P q n s) :=
  integrable_comp_finite measurable_fst g

/-- **First-step formula for the path measure, for a function of the states.** Let $S$ be a finite
set of states with the discrete σ-algebra, $P(s', s) \ge 0$ for all states, the weight of a move
from $s$ to $s'$, and $q(s', s)$ probability measures on $\mathbb{R}$, the laws of the rewards of
the transitions. Under the path measure for $n + 1$ steps from $s$, the integral of a real function
$g$ of the states $X_0, \dots, X_{n+1}$ is $$\sum_{s'} P(s', s) \int g(s, X'_0, \dots, X'_n),$$
where the integral in each summand is against the path measure for $n$ steps from $s'$. The weights
need not sum to $1$.

Source: derived here. -/
theorem integral_states_succ [∀ i j, IsProbabilityMeasure (q i j)]
    (hP : ∀ i j, 0 ≤ P i j) {n : ℕ} (g : (Fin (n + 2) → S) → ℝ) (s : S) :
    ∫ z, g z.1 ∂pathLaw P q (n + 1) s =
      ∑ s', P s' s * ∫ z, g (Fin.cons s z.1) ∂pathLaw P q n s' := by
  rw [integral_pathLaw_succ (F := fun z => g z.1) hP n s
    ((measurable_of_finite g).comp measurable_fst)
    fun s' => integrable_comp_finite (measurable_fst.comp (measurable_consStep s n)) g]
  refine sum_congr rfl fun s' _ => ?_
  congr 1
  exact (integral_fun_snd (μ := q s' s) (ν := pathLaw P q n s')
    fun z => g (Fin.cons s z.1)).trans (by simp)

/-- **The law of a path of zero steps, for a function of the states.** Let $S$ be a finite set of
states with the discrete σ-algebra, $P(s', s)$ real numbers and $q(s', s)$ measures on $\mathbb{R}$.
Under the law of $0$ steps of the chain started at $s$, the path is the single state $s$: the
integral of a real function $g$ of the state $X_0$ is $g(s)$.

Source: derived here. -/
theorem integral_states_zero (g : (Fin 1 → S) → ℝ) (s : S) :
    ∫ z, g z.1 ∂pathLaw P q 0 s = g fun _ => s := by
  rw [pathLaw, integral_dirac]

-- Under the law of the paths from `s`, the first state is `s`.
private theorem integral_start [∀ i j, IsProbabilityMeasure (q i j)] (hP : ∀ i j, 0 ≤ P i j)
    {h : ℕ} (F : S → (Fin (h + 1) → S) → ℝ) (s : S) :
    ∫ z, F (z.1 0) z.1 ∂pathLaw P q h s = ∫ z, F s z.1 ∂pathLaw P q h s := by
  cases h with
  | zero => rw [integral_states_zero (fun x => F (x 0) x), integral_states_zero (F s)]
  | succ h =>
    rw [integral_states_succ hP (fun x => F (x 0) x), integral_states_succ hP (F s)]
    simp only [Fin.cons_zero]

-- Integrals of an integrable function plus a constant, and of its square, for a probability
-- measure.
private theorem integral_add_const' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Integrable f μ) (k : ℝ) :
    ∫ a, (f a + k) ∂μ = ∫ a, f a ∂μ + k := by
  rw [integral_add hf (integrable_const k), integral_const, probReal_univ, one_smul]

private theorem integral_add_const_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Integrable f μ)
    (hf2 : Integrable (fun a => f a ^ 2) μ) (k : ℝ) :
    ∫ a, (f a + k) ^ 2 ∂μ = ∫ a, f a ^ 2 ∂μ + 2 * k * ∫ a, f a ∂μ + k ^ 2 := by
  have e : (fun a => (f a + k) ^ 2) = fun a => (f a ^ 2 + 2 * k * f a) + k ^ 2 :=
    funext fun a => by ring
  rw [e, integral_add (by exact hf2.add (hf.const_mul _) :
      Integrable (fun a => f a ^ 2 + 2 * k * f a) μ) (integrable_const _),
    integral_add hf2 (hf.const_mul _), integral_const_mul, integral_const, probReal_univ,
    one_smul]

/-- **Mean and variance of a corrected return.** Let $S$ be a finite set of states, with the
discrete σ-algebra, $P(s', s) \ge 0$ the probability of a move from $s$ to $s'$, with
$\sum_{s'} P(s', s) = 1$ for every $s$, $r$ a real reward on the states and $\gamma$ a real number.
A table $W$ gives a real function $W_j$ on the states for each $j \ge 0$. The value over $j$ steps
with terminal value $W_0$ is $V_0 = W_0$ and
$V_{j+1}(s) = r(s) + \gamma \sum_{s'} P(s', s) V_j(s')$; write $D_j = V_j - W_j$ and
$(P g)(s) = \sum_{s'} P(s', s) g(s')$. Along the states $X_0, \dots, X_h$ of a path, the corrected
return over $h$ steps is
$$Y = W_h(X_0) + \sum_{t<h} \gamma^t
  \bigl(r(X_t) + \gamma (P W_{h-t-1})(X_t) - W_{h-t}(X_t)\bigr).$$
Under the law of $h$ steps of the chain started at $x$, which also records rewards of the
transitions with any probability laws (they play no role here):

1. the mean of $Y$ is $V_h(x)$;
2. the mean of $(Y - V_h(x))^2$ is the mean of $\sum_{t<h} \gamma^{2(t+1)} \sigma^2_{h-t-1}(X_t)$,
   where $\sigma^2_j(s) = \sum_{s'} P(s', s) \bigl(D_j(s') - (P D_j)(s)\bigr)^2$ is the variance of
   $D_j$ at the state after $s$;
3. the mean of $(Y - V_h(x))^2$ is at most $\sum_{j<h} \gamma^{2(h-j)} \sup_y D_j(y)^2$.

Source: derived here, except for the following cases. R. Munos, *Geometric Variance Reduction in
Markov Chains: Application to Value Function and Gradient Estimation*, Journal of Machine Learning
Research 7, 413–427, 2006 (not read; unverified), uses the corrected return with one approximate
value as a control variate: it is an unbiased estimate, which is item 1 when $W_j = W$ for every
$j$, and its variance depends on the approximation only through its errors, which item 2 states in
exact form. For $W = 0$ and $\gamma = 1$, item 2 is also, after an affine change of the reward into
$[0, 1]$ that scales both sides by the same factor, the case with one action and the same
transitions at every stage of the identity between the variance of the return of an episode and the
expected sum of the variances of the next value (not formalized): C. Jin, Z. Allen-Zhu, S. Bubeck
and M. I. Jordan, *Is Q-learning Provably Efficient?*, full version, arXiv:1807.03765v1, Appendix C:
the variance operator in its Notation and the first display of the proof of Lemma C.5, which state,
for an episodic Markov decision process with stage-dependent transitions, a fixed policy and an
initial state, and with the stages numbered $1, \dots, H$, this identity and the bound $H^2$ (not
read; unverified); M. G. Azar, I. Osband and R. Munos, *Minimax Regret Bounds for Reinforcement
Learning*, ICML 2017, PMLR 70 (published version, not read); arXiv:1703.05449v2: Section 5, Step
3'-b, which states the identity and the bound $H^2$, and Eq. (26) of the appendix, which states the
identity from a stage $h$ on; both are for transitions that do not depend on the stage and refer to
other works for the proof (not read; unverified). Derived here: items 1 and 2 with a function $W_j$
for each number of steps to go, the exact form of item 2, item 3, and the proofs. -/
theorem correctedReturn_mean_variance [∀ i j, IsProbabilityMeasure (q i j)]
    (hP : ∀ i j, 0 ≤ P i j) (hcol : ∀ j, ∑ i, P i j = 1) (r : S → ℝ) (γ : ℝ)
    (W : ℕ → S → ℝ) (h : ℕ) (x : S) :
    ∫ z, correctedReturn P r γ W h z.1 ∂pathLaw P q h x = value P r γ W h x ∧
    ∫ z, (correctedReturn P r γ W h z.1 - value P r γ W h x) ^ 2 ∂pathLaw P q h x =
      ∫ z, ∑ t : Fin h, (γ ^ 2) ^ ((t : ℕ) + 1) *
        nextVariance P r γ W (h - t - 1) (z.1 t.castSucc) ∂pathLaw P q h x ∧
    ∫ z, (correctedReturn P r γ W h z.1 - value P r γ W h x) ^ 2 ∂pathLaw P q h x ≤
      ∑ j ∈ range h, (γ ^ 2) ^ (h - j) * ⨆ y, (value P r γ W j y - W j y) ^ 2 := by
  have hprob := isProbabilityMeasure_pathLaw (q := q) hP hcol
  have herr0 : ∀ x : Fin 1 → S, errAt P r γ W 0 x = 0 := fun x => by
    simp [errAt, correctedReturn, value]
  -- the error has mean zero
  have hmean : ∀ h s, ∫ z, errAt P r γ W h z.1 ∂pathLaw P q h s = 0 := by
    intro h
    induction h with
    | zero => intro s; simp [herr0]
    | succ h ih =>
      intro s
      rw [integral_states_succ hP]
      simp_rw [errAt_cons]
      have hstep : ∀ s', ∫ z, γ * (errAt P r γ W h z.1 + (dErr P r γ W h (z.1 0) -
          ∑ s'', P s'' s * dErr P r γ W h s'')) ∂pathLaw P q h s' =
            γ * (dErr P r γ W h s' - ∑ s'', P s'' s * dErr P r γ W h s'') := by
        intro s'
        rw [integral_const_mul, integral_start hP (fun y x => errAt P r γ W h x +
          (dErr P r γ W h y - ∑ s'', P s'' s * dErr P r γ W h s'')),
          integral_add_const' (integrable_states _ _), ih s', zero_add]
      simp only [hstep]
      simp only [mul_left_comm _ γ, ← mul_sum, mul_sub, sum_sub_distrib, ← sum_mul, hcol,
        one_mul]
      ring
  -- the mean square error satisfies the recursion of the sums of next-state variances
  have hsq : ∀ h s, ∫ z, errAt P r γ W h z.1 ^ 2 ∂pathLaw P q h s =
      ∫ z, sumVar P r γ W h z.1 ∂pathLaw P q h s := by
    intro h
    induction h with
    | zero => intro s; simp [herr0, sumVar]
    | succ h ih =>
      intro s
      rw [integral_states_succ hP (fun x => errAt P r γ W (h + 1) x ^ 2),
        integral_states_succ hP (sumVar P r γ W (h + 1))]
      simp_rw [errAt_cons, sumVar_cons, mul_pow]
      have hL : ∀ s', ∫ z, γ ^ 2 * (errAt P r γ W h z.1 + (dErr P r γ W h (z.1 0) -
          ∑ s'', P s'' s * dErr P r γ W h s'')) ^ 2 ∂pathLaw P q h s' =
            γ ^ 2 * (∫ z, sumVar P r γ W h z.1 ∂pathLaw P q h s' +
              (dErr P r γ W h s' - ∑ s'', P s'' s * dErr P r γ W h s'') ^ 2) := by
        intro s'
        rw [integral_const_mul, integral_start hP (fun y x => (errAt P r γ W h x +
            (dErr P r γ W h y - ∑ s'', P s'' s * dErr P r γ W h s'')) ^ 2),
          integral_add_const_sq (integrable_states _ _)
            (integrable_states (fun x => errAt P r γ W h x ^ 2) s'), hmean, ih s', mul_zero,
          add_zero]
      have hR : ∀ s', ∫ z, γ ^ 2 * (nextVariance P r γ W h s + sumVar P r γ W h z.1)
          ∂pathLaw P q h s' = γ ^ 2 * (∫ z, sumVar P r γ W h z.1 ∂pathLaw P q h s' +
            nextVariance P r γ W h s) := by
        intro s'
        simp_rw [integral_const_mul, add_comm (nextVariance P r γ W h s)]
        rw [integral_add_const' (integrable_states (P := P) (q := q) (sumVar P r γ W h) s')]
      simp only [hL, hR]
      simp only [mul_left_comm _ (γ ^ 2), ← mul_sum, mul_add, sum_add_distrib]
      congr 2
      rw [← sum_mul, hcol, one_mul, nextVariance]
      rfl
  have hY : ∀ z : (Fin (h + 1) → S) × (Fin h → ℝ),
      correctedReturn P r γ W h z.1 = errAt P r γ W h z.1 + value P r γ W h (z.1 0) :=
    fun z => by simp [errAt]
  have hvar : ∫ z, (correctedReturn P r γ W h z.1 - value P r γ W h x) ^ 2 ∂pathLaw P q h x =
      ∫ z, errAt P r γ W h z.1 ^ 2 ∂pathLaw P q h x :=
    (integral_start hP (fun y v => (correctedReturn P r γ W h v - value P r γ W h y) ^ 2) x).symm
  refine ⟨?_, hvar.trans (hsq h x), ?_⟩
  · simp_rw [hY]
    rw [integral_add (integrable_states _ _)
      (integrable_states (fun v => value P r γ W h (v 0)) x), hmean, zero_add,
      integral_start hP (fun y _ => value P r γ W h y), integral_const, probReal_univ, one_smul]
  · -- every next-state variance is at most the largest squared error
    rw [hvar, hsq h x]
    have hle : ∀ v : Fin (h + 1) → S, sumVar P r γ W h v ≤
          ∑ j ∈ range h, (γ ^ 2) ^ (h - j) * ⨆ y, (value P r γ W j y - W j y) ^ 2 := fun v => by
      rw [sumVar, ← sum_range_reflect, ← Fin.sum_univ_eq_sum_range]
      refine sum_le_sum fun t _ => ?_
      have ht : h - (h - 1 - (t : ℕ)) = (t : ℕ) + 1 := by omega
      rw [ht]
      exact mul_le_mul_of_nonneg_left ((nextVariance_le hP hcol _ _).trans_eq (by
        congr 1; funext y; congr 3 <;> omega)) (pow_nonneg (sq_nonneg γ) _)
    calc ∫ z, sumVar P r γ W h z.1 ∂pathLaw P q h x
        ≤ ∫ _z, ∑ j ∈ range h, (γ ^ 2) ^ (h - j) * ⨆ y, (value P r γ W j y - W j y) ^ 2
            ∂pathLaw P q h x :=
          integral_mono (integrable_states (sumVar P r γ W h) x) (integrable_const _)
            fun z => hle z.1
      _ = _ := by rw [integral_const, probReal_univ, one_smul]

/-! ### Rounds of independent corrected returns -/

/-- **Paths of one round.** For a set $S$ of states and natural numbers $M$ and $h$, a round is a
family, indexed by a state $x$ and a copy $m < M$, of paths of $h$ steps, each made of states
$x_0, \dots, x_h$ and of $h$ real rewards of the transitions.

Source: introduced here. -/
abbrev Round (S : Type*) (M h : ℕ) : Type _ := S × Fin M → (Fin (h + 1) → S) × (Fin h → ℝ)

/-- **Product measure for the paths of one round.** Let $S$ be a finite set of states with the
discrete σ-algebra, $P(s', s)$ real weights and $q(s', s)$ measures on $\mathbb{R}$ for the
transition rewards. For natural numbers $M$ and $h$, the round measure is the product, over $x \in
S$ and $m < M$, of the path measures for $h$ steps from $x$. When $P$ has nonnegative entries and
columns summing to $1$ and every $q(s', s)$ is a probability measure, this is the law of independent
paths with transition probabilities $P(s', s)$ and transition reward laws $q(s', s)$.

Source: introduced here. -/
noncomputable def roundLaw (P : Matrix S S ℝ) (q : S → S → Measure ℝ) (M h : ℕ) :
    Measure (Round S M h) :=
  Measure.pi fun i => pathLaw P q h i.1

/-- **Table re-estimated from one round.** Let $S$ be a finite set of states, $P(s', s)$ real
weights, $r$ a real reward on the states and $\gamma$ a real number. For natural numbers $M$ and
$h$, a function $W$ on the states and a round of paths, the new table at a state $x$ is
$$\frac{1}{M} \sum_{m < M} Y_{x, m},$$ where $Y_{x, m}$ is the corrected return over $h$ steps,
computed with $W_j = W$ for every $j$, of the path of the round indexed by $(x, m)$. The new table
is identically $0$ when $M = 0$.

Source: R. Munos, *Geometric Variance Reduction in Markov Chains: Application to Value Function and
Gradient Estimation*, Journal of Machine Learning Research 7, 413–427, 2006 (not read; unverified),
for re-estimating an approximate value by Monte Carlo averages of returns corrected with the current
approximation; adapted: here one average of $M$ corrected returns at each state of a finite set. -/
noncomputable def newTable (P : Matrix S S ℝ) (r : S → ℝ) (γ : ℝ) (M h : ℕ) (W : S → ℝ)
    (ω : Round S M h) : S → ℝ :=
  fun x => (M : ℝ)⁻¹ * ∑ m : Fin M, correctedReturn P r γ (fun _ => W) h (ω (x, m)).1

/-- **Squared Euclidean distance between two functions on the states.** For a finite set $S$ and
real functions $V$ and $W$ on $S$, the squared Euclidean distance is $\lVert V - W \rVert_2^2 =
\sum_{x \in S} (V(x) - W(x))^2$.

Source: introduced here. -/
def sqError (V W : S → ℝ) : ℝ := ∑ x, (V x - W x) ^ 2

/-- **Measures on the successive tables.** Let $S$ be a finite set of states, $P(s', s)$ real
weights, $r$ a real reward on the states and $\gamma$ a real number. Let $q(s', s)$ be measures on
$\mathbb{R}$ for the transition rewards, $M$ and $h$ natural numbers and $W^0$ a real function on
the states. The initial measure is the point mass at $W^0$. The measure at round $n+1$ is the image
of the product of the measure at round $n$ and the round measure under the map that builds a new
table from a table and a round. When $P$ has nonnegative entries and columns summing to $1$ and
every $q(s', s)$ is a probability measure, these are the laws of successive tables updated using
fresh paths independent of the current table.

Source: R. Munos, *Geometric Variance Reduction in Markov Chains: Application to Value Function and
Gradient Estimation*, Journal of Machine Learning Research 7, 413–427, 2006 (not read; unverified),
for iterating the re-estimation with fresh paths; adapted: here as the laws of tables on a finite
set of states. -/
noncomputable def tableLaw (P : Matrix S S ℝ) (q : S → S → Measure ℝ) (r : S → ℝ) (γ : ℝ)
    (M h : ℕ) (W₀ : S → ℝ) : ℕ → Measure (S → ℝ)
  | 0 => Measure.dirac W₀
  | n + 1 => ((tableLaw P q r γ M h W₀ n).prod (roundLaw P q M h)).map
      fun p => newTable P r γ M h p.1 p.2

omit [Fintype S] [DiscreteMeasurableSpace S] in
-- The states of a round, through which the new table depends on the round.
private theorem measurable_roundStates {M h : ℕ} :
    Measurable fun (ω : Round S M h) (i : S × Fin M) => (ω i).1 :=
  measurable_pi_iff.2 fun i => measurable_fst.comp (measurable_pi_apply i)

omit [DiscreteMeasurableSpace S] in
private theorem isProbabilityMeasure_roundLaw [∀ i j, IsProbabilityMeasure (q i j)]
    (hP : ∀ i j, 0 ≤ P i j) (hcol : ∀ j, ∑ i, P i j = 1) (M h : ℕ) :
    IsProbabilityMeasure (roundLaw P q M h) := by
  have := isProbabilityMeasure_pathLaw (q := q) hP hcol
  unfold roundLaw
  infer_instance

-- The error of the corrected return from `i.1`.
private def entryErr (P : Matrix S S ℝ) (r : S → ℝ) (γ : ℝ) (W : S → ℝ) (M h : ℕ)
    (i : S × Fin M) (v : Fin (h + 1) → S) : ℝ :=
  correctedReturn P r γ (fun _ => W) h v - value P r γ (fun _ => W) h i.1

-- One entry of the new table: its mean square distance to the mean `μ` of one corrected return
-- is `1 / M` times the variance, and its mean is `μ`.
private theorem integral_entry [∀ i j, IsProbabilityMeasure (q i j)] (hP : ∀ i j, 0 ≤ P i j)
    (hcol : ∀ j, ∑ i, P i j = 1) (r : S → ℝ) (γ : ℝ) (W : S → ℝ) {M : ℕ} (hM : 0 < M) (h : ℕ)
    (x : S) :
    ∫ ω, (value P r γ (fun _ => W) h x - newTable P r γ M h W ω x) ∂roundLaw P q M h = 0 ∧
    ∫ ω, (value P r γ (fun _ => W) h x - newTable P r γ M h W ω x) ^ 2 ∂roundLaw P q M h =
      (M : ℝ)⁻¹ * ∫ z, (correctedReturn P r γ (fun _ => W) h z.1 -
        value P r γ (fun _ => W) h x) ^ 2 ∂pathLaw P q h x := by
  have hprob := isProbabilityMeasure_pathLaw (q := q) hP hcol
  have := isProbabilityMeasure_roundLaw (q := q) hP hcol M h
  let Xs := entryErr P r γ W M h
  have hXm : ∀ i, Measurable fun z : (Fin (h + 1) → S) × (Fin h → ℝ) => Xs i z.1 :=
    fun i => (measurable_of_finite (Xs i)).comp measurable_fst
  have hind : iIndepFun (fun i ω => Xs i (ω i).1) (roundLaw P q M h) := by
    have := iIndepFun_pi (Ω := fun _ : S × Fin M => (Fin (h + 1) → S) × (Fin h → ℝ))
      (μ := fun i => pathLaw P q h i.1) (X := fun i z => Xs i z.1)
      fun i => (hXm i).aemeasurable
    exact this
  have hint : ∀ i, Integrable (fun ω : Round S M h => Xs i (ω i).1) (roundLaw P q M h) :=
    fun i => integrable_comp_finite (measurable_fst.comp (measurable_pi_apply i)) (Xs i)
  have hmean : ∀ i, ∫ ω, Xs i (ω i).1 ∂roundLaw P q M h = 0 := fun i => by
    refine (integral_comp_eval (μ := fun i => pathLaw P q h i.1) (i := i)
      (f := fun z => Xs i z.1) (hXm i).aestronglyMeasurable).trans ?_
    simp only [Xs, entryErr]
    rw [integral_sub (integrable_states _ _) (integrable_const _), integral_const, probReal_univ,
      one_smul, (correctedReturn_mean_variance (q := q) hP hcol r γ _ _ _).1]
    ring
  let i : Fin M → S × Fin M := fun m => (x, m)
  have hcross : ∀ m m', ∫ ω, Xs (i m) (ω (i m)).1 * Xs (i m') (ω (i m')).1 ∂roundLaw P q M h =
      if m = m' then ∫ z, (correctedReturn P r γ (fun _ => W) h z.1 -
        value P r γ (fun _ => W) h x) ^ 2 ∂pathLaw P q h x else 0 := by
    intro m m'
    split_ifs with hmm
    · subst hmm
      simp_rw [← sq]
      exact integral_comp_eval (μ := fun i => pathLaw P q h i.1) (i := i m)
        (f := fun z : (Fin (h + 1) → S) × (Fin h → ℝ) => Xs (i m) z.1 ^ 2)
        ((measurable_of_finite (fun v => Xs (i m) v ^ 2)).comp measurable_fst).aestronglyMeasurable
    · have hne : i m ≠ i m' := fun h => hmm (by simpa [i] using h)
      refine ((hind.indepFun hne).integral_mul_eq_mul_integral
        ((hXm _).comp (measurable_pi_apply _)).aestronglyMeasurable
        ((hXm _).comp (measurable_pi_apply _)).aestronglyMeasurable).trans ?_
      rw [hmean, zero_mul]
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have e : ∀ ω, value P r γ (fun _ => W) h x - newTable P r γ M h W ω x =
      -(M : ℝ)⁻¹ * ∑ m, Xs (i m) (ω (i m)).1 := fun ω => by
    simp only [newTable, Xs, i, entryErr, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    ring
  have hint2 : ∀ m m', Integrable (fun ω : Round S M h =>
      Xs (i m) (ω (i m)).1 * Xs (i m') (ω (i m')).1) (roundLaw P q M h) := fun m m' =>
    integrable_comp_finite measurable_roundStates fun v => Xs (i m) (v (i m)) * Xs (i m') (v (i m'))
  refine ⟨?_, ?_⟩
  · simp_rw [e]
    rw [integral_const_mul, integral_finsetSum _ fun m _ => hint (i m)]
    simp only [hmean, sum_const_zero, mul_zero]
  · simp_rw [e, mul_pow, neg_sq, sq (∑ m, _), sum_mul_sum]
    rw [integral_const_mul, integral_finsetSum _ fun m _ => integrable_finsetSum _ fun m' _ =>
      hint2 m m']
    simp_rw [integral_finsetSum _ fun m' _ => hint2 _ m', hcross, sum_ite_eq, mem_univ, ite_true,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
-- With `W` used at every horizon, the value over `j` steps is within `γ ^ j m` of a fixed point
-- `V`, when `W` is within `m` of `V`.
private theorem abs_value_sub_le (hP : ∀ i j, 0 ≤ P i j) (hcol : ∀ j, ∑ i, P i j = 1)
    {r : S → ℝ} {γ : ℝ} (hγ0 : 0 ≤ γ) {V W : S → ℝ} (hV : ∀ s, V s = r s + γ * ∑ s', P s' s * V s')
    {m : ℝ} (hm : ∀ y, |W y - V y| ≤ m) (j : ℕ) (y : S) :
    |value P r γ (fun _ => W) j y - V y| ≤ γ ^ j * m := by
  induction j generalizing y with
  | zero => simpa [value] using hm y
  | succ j ih =>
    calc |value P r γ (fun _ => W) (j + 1) y - V y|
        = |γ * ∑ s', P s' y * (value P r γ (fun _ => W) j s' - V s')| := by
          rw [value, hV y]
          congr 1
          simp only [mul_sub, sum_sub_distrib]
          ring
      _ ≤ γ * ∑ s', P s' y * (γ ^ j * m) := by
          rw [abs_mul, abs_of_nonneg hγ0]
          refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun s' _ => ?_)) hγ0
          rw [abs_mul, abs_of_nonneg (hP s' y)]
          exact mul_le_mul_of_nonneg_left (ih s') (hP s' y)
      _ = γ ^ (j + 1) * m := by rw [← sum_mul, hcol, one_mul, pow_succ]; ring

-- One round multiplies the squared error by at most `ρ` in expectation.
private theorem integral_sqError_le [∀ i j, IsProbabilityMeasure (q i j)] (hP : ∀ i j, 0 ≤ P i j)
    (hcol : ∀ j, ∑ i, P i j = 1) (r : S → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {V : S → ℝ}
    (hV : ∀ s, V s = r s + γ * ∑ s', P s' s * V s') {M : ℕ} (hM : 0 < M) (h : ℕ) (W : S → ℝ) :
    ∫ ω, sqError V (newTable P r γ M h W ω) ∂roundLaw P q M h ≤
      Fintype.card S * (γ ^ (2 * h) + 4 * γ ^ 2 / ((1 - γ ^ 2) * M)) * sqError V W := by
  have := isProbabilityMeasure_roundLaw (q := q) hP hcol M h
  set ε := sqError V W
  have hε : 0 ≤ ε := sum_nonneg fun _ _ => sq_nonneg _
  set m := Real.sqrt ε
  have hm : ∀ y, |W y - V y| ≤ m := fun y => Real.abs_le_sqrt (by
    rw [show (W y - V y) ^ 2 = (V y - W y) ^ 2 by ring]
    exact single_le_sum (fun x _ => sq_nonneg (V x - W x)) (mem_univ y))
  have hm2 : m ^ 2 = ε := Real.sq_sqrt hε
  have hm0 : 0 ≤ m := Real.sqrt_nonneg ε
  have hγ2 : γ ^ 2 < 1 := by nlinarith
  -- the squared errors of the values over `j` steps relative to the table
  have hD : ∀ j, ⨆ y, (value P r γ (fun _ => W) j y - W y) ^ 2 ≤ 4 * ε := fun j =>
    Real.iSup_le (fun y => by
      obtain ⟨a1, a2⟩ := abs_le.1 (abs_value_sub_le hP hcol hγ0 hV hm j y)
      obtain ⟨b1, b2⟩ := abs_le.1 (hm y)
      have h2 : γ ^ j * m ≤ m := mul_le_of_le_one_left hm0 (pow_le_one₀ hγ0 hγ1.le)
      nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * m - (value P r γ (fun _ => W) j y - W y))
        (by linarith : 0 ≤ 2 * m + (value P r γ (fun _ => W) j y - W y))]) (by positivity)
  have hgeom : ∑ j ∈ range h, (γ ^ 2) ^ (h - j) ≤ γ ^ 2 / (1 - γ ^ 2) := by
    rw [← sum_range_reflect]
    calc ∑ j ∈ range h, (γ ^ 2) ^ (h - (h - 1 - j))
        = ∑ j ∈ Ico 1 (h + 1), (γ ^ 2) ^ j := by
          rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel]
          exact sum_congr rfl fun j hj => by
            rw [mem_range] at hj; congr 1; omega
      _ ≤ (γ ^ 2) ^ 1 / (1 - γ ^ 2) := geom_sum_Ico_le_of_lt_one (sq_nonneg γ) hγ2
      _ = γ ^ 2 / (1 - γ ^ 2) := by rw [pow_one]
  -- each entry
  have hx : ∀ x, ∫ ω, (V x - newTable P r γ M h W ω x) ^ 2 ∂roundLaw P q M h ≤
      γ ^ (2 * h) * ε + (M : ℝ)⁻¹ * (4 * ε * (γ ^ 2 / (1 - γ ^ 2))) := fun x => by
    obtain ⟨h1, h2⟩ := integral_entry (q := q) hP hcol r γ W hM h x
    set μY := value P r γ (fun _ => W) h x
    have hf : Integrable (fun ω => μY - newTable P r γ M h W ω x) (roundLaw P q M h) :=
      integrable_comp_finite measurable_roundStates fun v => μY - newTable P r γ M h W
        (fun i => (v i, 0)) x
    have hf2 : Integrable (fun ω => (μY - newTable P r γ M h W ω x) ^ 2) (roundLaw P q M h) :=
      integrable_comp_finite measurable_roundStates fun v => (μY - newTable P r γ M h W
        (fun i => (v i, 0)) x) ^ 2
    have e : (fun ω => (V x - newTable P r γ M h W ω x) ^ 2) =
        fun ω => ((μY - newTable P r γ M h W ω x) + (V x - μY)) ^ 2 := funext fun ω => by ring
    rw [e, integral_add_const_sq hf hf2, h1, h2, mul_zero, add_zero]
    have hvar := (correctedReturn_mean_variance (q := q) hP hcol r γ (fun _ => W) h x).2.2
    have hvar' : ∫ z, (correctedReturn P r γ (fun _ => W) h z.1 - μY) ^ 2 ∂pathLaw P q h x ≤
        4 * ε * (γ ^ 2 / (1 - γ ^ 2)) :=
      hvar.trans ((sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hD j)
        (pow_nonneg (sq_nonneg γ) _)).trans (by
          rw [← sum_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left hgeom (by positivity)))
    have hbias : (V x - μY) ^ 2 ≤ γ ^ (2 * h) * ε := by
      have hb : |μY - V x| ≤ γ ^ h * m := abs_value_sub_le hP hcol hγ0 hV hm h x
      obtain ⟨a1, a2⟩ := abs_le.1 hb
      rw [← hm2, mul_comm 2 h, pow_mul, ← mul_pow]
      nlinarith [mul_nonneg (by linarith : 0 ≤ γ ^ h * m - (μY - V x))
        (by linarith : 0 ≤ γ ^ h * m + (μY - V x))]
    have hMinv : (0 : ℝ) ≤ (M : ℝ)⁻¹ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hvar' hMinv]
  calc ∫ ω, sqError V (newTable P r γ M h W ω) ∂roundLaw P q M h
      = ∑ x, ∫ ω, (V x - newTable P r γ M h W ω x) ^ 2 ∂roundLaw P q M h :=
        integral_finsetSum _ fun x _ => integrable_comp_finite measurable_roundStates
          fun v => (V x - newTable P r γ M h W (fun i => (v i, 0)) x) ^ 2
    _ ≤ ∑ _x : S, (γ ^ (2 * h) * ε + (M : ℝ)⁻¹ * (4 * ε * (γ ^ 2 / (1 - γ ^ 2)))) :=
        sum_le_sum fun x _ => hx x
    _ = _ := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        have : (1 - γ ^ 2) ≠ 0 := by linarith
        have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
        field_simp

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
private theorem measurable_sqError (V : S → ℝ) : Measurable fun W : S → ℝ => sqError V W :=
  Finset.measurable_sum _ fun x _ => by fun_prop

-- The new table is measurable in the table and the round together.
private theorem measurable_newTable (r : S → ℝ) (γ : ℝ) (M h : ℕ) :
    Measurable fun p : (S → ℝ) × Round S M h => newTable P r γ M h p.1 p.2 := by
  have hv : ∀ v : S × Fin M → Fin (h + 1) → S,
      Measurable fun W : S → ℝ => newTable P r γ M h W (fun i => (v i, 0)) := fun v =>
    measurable_pi_iff.2 fun x => (Finset.measurable_sum _ fun m _ => by
      simp only [correctedReturn]
      fun_prop).const_mul _
  exact (measurable_from_prod_countable_left (f := fun p : (S → ℝ) × (S × Fin M → Fin (h + 1) → S)
      => newTable P r γ M h p.1 (fun i => (p.2 i, 0))) fun v => hv v).comp
    (measurable_fst.prodMk (measurable_roundStates.comp measurable_snd))

/-- **Expected squared error of Monte Carlo evaluation with sequential control variates and
geometric decay when $\rho < 1$.** Let $S$ be a finite set of states, with the discrete σ-algebra,
$P(s', s) \ge 0$ the probability of a move from $s$ to $s'$, with $\sum_{s'} P(s', s) = 1$ for every
$s$, $r$ a real reward on the states, $0 \le \gamma < 1$ a discount factor and $V$ a function on the
states with $V(s) = r(s) + \gamma \sum_{s'} P(s', s) V(s')$. For a table $W$ on the states and a
path with states $X_0, \dots, X_h$, the corrected return over $h$ steps is $$Y = W(X_0) + \sum_{t<h}
\gamma^t \bigl(r(X_t) + \gamma \sum_{s'} P(s', X_t) W(s')
  {} - W(X_t)\bigr).$$
Fix $h \ge 0$ and $M \ge 1$. A round consists of independent paths of $h$ steps of the chain, $M$ of
them started at each state $x$ (the law of a path also records rewards of the transitions with any
probability laws, which play no role). The new table $W'$ sets $W'(x)$ to the average of the $M$
corrected returns, computed with $W$, of the paths from $x$. Write
$\lVert f \rVert^2 = \sum_x f(x)^2$ and
$\rho = |S| \bigl(\gamma^{2h} + 4 \gamma^2 / ((1 - \gamma^2) M)\bigr)$. Then:

1. for every table $W$, the mean of $\lVert V - W' \rVert^2$ over the round is at most
   $\rho \lVert V - W \rVert^2$;
2. if $W^0$ is a table and the law of $W^{n+1}$ is that of the new table built from $W^n$ and a
   round independent of $W^n$, then the mean of $\lVert V - W^n \rVert^2$ is at most
   $\rho^n \lVert V - W^0 \rVert^2$ for every $n$, which tends to $0$ geometrically if $\rho < 1$.

Source: R. Munos, *Geometric Variance Reduction in Markov Chains: Application to Value Function and
Gradient Estimation*, Journal of Machine Learning Research 7, 413–427, 2006 (not read; unverified),
studies geometric convergence of iterated Monte Carlo value estimates that use the current estimate
as a control variate. Item 2 gives a bound of this kind when $\rho < 1$. Derived here: the factor
$\rho$, the one-round and iterated bounds for the stated finite-horizon update, the formulation with
laws of tables, and the proofs. -/
theorem sqError_newTable_le [∀ i j, IsProbabilityMeasure (q i j)] (hP : ∀ i j, 0 ≤ P i j)
    (hcol : ∀ j, ∑ i, P i j = 1) (r : S → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {V : S → ℝ}
    (hV : ∀ s, V s = r s + γ * ∑ s', P s' s * V s') {M : ℕ} (hM : 0 < M) (h : ℕ) :
    (∀ W : S → ℝ, ∫ ω, sqError V (newTable P r γ M h W ω) ∂roundLaw P q M h ≤
      Fintype.card S * (γ ^ (2 * h) + 4 * γ ^ 2 / ((1 - γ ^ 2) * M)) * sqError V W) ∧
    ∀ (W₀ : S → ℝ) (n : ℕ),
      ∫⁻ W, ENNReal.ofReal (sqError V W) ∂tableLaw P q r γ M h W₀ n ≤
        ENNReal.ofReal ((Fintype.card S * (γ ^ (2 * h) + 4 * γ ^ 2 / ((1 - γ ^ 2) * M))) ^ n *
          sqError V W₀) := by
  set ρ := Fintype.card S * (γ ^ (2 * h) + 4 * γ ^ 2 / ((1 - γ ^ 2) * M))
  have hstep := integral_sqError_le (q := q) hP hcol r hγ0 hγ1 hV hM h
  refine ⟨hstep, fun W₀ n => ?_⟩
  have := isProbabilityMeasure_roundLaw (q := q) hP hcol M h
  have hsq : Measurable fun W => ENNReal.ofReal (sqError V W) :=
    ENNReal.measurable_ofReal.comp (measurable_sqError V)
  have hγ2 : γ ^ 2 < 1 := by nlinarith
  have hc : (0 : ℝ) ≤ ρ := by
    have : 0 < 1 - γ ^ 2 := by linarith
    positivity
  induction n with
  | zero => rw [tableLaw, lintegral_dirac' _ hsq, pow_zero, one_mul]
  | succ n ih =>
    rw [tableLaw, lintegral_map hsq (measurable_newTable r γ M h),
      lintegral_prod (fun p => ENNReal.ofReal (sqError V (newTable P r γ M h p.1 p.2)))
        (hsq.comp (measurable_newTable r γ M h)).aemeasurable]
    calc ∫⁻ W, ∫⁻ ω, ENNReal.ofReal (sqError V (newTable P r γ M h W ω)) ∂roundLaw P q M h
          ∂tableLaw P q r γ M h W₀ n
        ≤ ∫⁻ W, ENNReal.ofReal ρ * ENNReal.ofReal (sqError V W) ∂tableLaw P q r γ M h W₀ n := by
          refine lintegral_mono fun W => ?_
          have hiW : Integrable (fun ω => sqError V (newTable P r γ M h W ω))
              (roundLaw P q M h) := integrable_comp_finite measurable_roundStates
            fun v => sqError V (newTable P r γ M h W (fun i => (v i, 0)))
          rw [← ofReal_integral_eq_lintegral_ofReal hiW
              (Filter.Eventually.of_forall fun ω => sum_nonneg fun _ _ => sq_nonneg _),
            ← ENNReal.ofReal_mul hc]
          exact ENNReal.ofReal_le_ofReal (hstep W)
      _ ≤ ENNReal.ofReal (ρ ^ (n + 1) * sqError V W₀) := by
          rw [lintegral_const_mul _ hsq, pow_succ, mul_comm _ ρ, mul_assoc, ENNReal.ofReal_mul hc]
          gcongr

end MathlibExt.Probability.MarkovChain.SequentialControlVariates
