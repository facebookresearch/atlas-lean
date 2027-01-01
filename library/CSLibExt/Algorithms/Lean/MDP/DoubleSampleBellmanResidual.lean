/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.BellmanResidualBound
public import CSLibExt.MachineLearning.GeneralizationBounds.FiniteClass
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Bellman residual minimisation from double samples

Fix a deterministic policy `σ` of a finite discounted Markov decision process, with Bellman
operator `T_σ`, and a law `μ` on the states. Draw `N` independent triples `(Xᵢ, Yᵢ, Y'ᵢ)`, where
`Xᵢ` has law `μ` and, given `Xᵢ = x`, the next states `Yᵢ` and `Y'ᵢ` are independent with law
`p(x, σ x, ·)` (a generative model called twice). For a function `f` on the states, the product
`Z_f = (r + γ f(Y) - f(X)) (r + γ f(Y') - f(X))` is an unbiased estimate of the squared Bellman
residual `‖T_σ f - f‖²_{2,μ}`, as Maillard, Munos, Lazaric and Ghavamzadeh show (see the
references). For a finite class of functions, Hoeffding's inequality and a
union bound show that a minimiser of the empirical mean of `Z_f` nearly minimises the true
residual, and the value of `σ` is close to it when `μ` dominates the discounted state
distributions from a second law `ν`.

## Implementation notes

The triples are maps `Fin N → Ω → S × S × S` on a probability space, independent, with the point
masses of their common law given explicitly. The class is indexed by a finite type. The event of
the theorem does not depend on the choice of minimiser. With `N = 0` the probability bound is
`1 - 2 |J| ≤ 0` for a nonempty class, so the statement says nothing more than the existence of a
measurable event; for an empty class the conclusion about minimisers is vacuous.

The value bound of item 3 comes from `sum_mul_policyValue_sub_sq_le`: `V^σ - g` is `(1 - γ)⁻¹`
times the average of the residual `T_σ g - g` under the discounted state visitation, and
`sum_mul_sq_sum_mul_le_of_le_mul` bounds the `ν`-weighted squares of such averages by `C` times
the `μ`-weighted squares, by the Cauchy–Schwarz inequality in each row.

## References

* O.-A. Maillard, R. Munos, A. Lazaric and M. Ghavamzadeh, *Finite-sample Analysis of Bellman
  Residual Minimization*, Proceedings of the 2nd Asian Conference on Machine Learning, PMLR 13,
  299–314, 2010, Section 3.2, p. 303, and Eq. (4).
* L. Baird, *Residual Algorithms: Reinforcement Learning with Function Approximation*,
  Proceedings of the Twelfth International Conference on Machine Learning, 30–37, 1995,
  Section 6.
* R. Munos, *Error Bounds for Approximate Policy Iteration*, Proceedings of the 20th
  International Conference on Machine Learning (ICML 2003).
* R. Munos, *Performance Bounds in $L_p$-norm for Approximate Value Iteration*, SIAM Journal on
  Control and Optimization 46 (2007).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open MeasureTheory ProbabilityTheory Real Simplex

variable {S A : Type*} [Fintype S] [DecidableEq S] {M : MDP S A ℝ} {γ : ℝ}

omit [DecidableEq S] in
-- Summing a product of two factors against the law of a double sample gives a square.
private theorem sum_law_mul (μ : S → ℝ) (p u : S → S → ℝ) :
    ∑ z : S × S × S, μ z.1 * p z.1 z.2.1 * p z.1 z.2.2 * (u z.1 z.2.1 * u z.1 z.2.2) =
      ∑ x, μ x * (∑ y, p x y * u x y) ^ 2 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type, sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y' _ => by ring

omit [DecidableEq S] in
-- One transition of `σ` averages `r + γ g(y) - g(x)` to the Bellman residual of `g` at `x`.
private theorem sum_prob_mul_residual (hM : M.Stochastic) (σ : S → A) (g : S → ℝ) (x : S) :
    ∑ y, M.prob x (σ x) y * (M.reward x (σ x) + γ * g y - g x) =
      policyBellman M γ σ g x - g x := by
  simp only [policyBellman, qValue]
  calc _ = (M.reward x (σ x) - g x) * ∑ y, M.prob x (σ x) y +
        γ * ∑ y, M.prob x (σ x) y * g y := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ => by ring
    _ = _ := by rw [hM.2 x (σ x)]; ring

-- The product of two numbers within `B` of zero and within `c` of each other lies in
-- `[-c² / 4, B²]`.
private theorem mul_mem_Icc {u v B c : ℝ} (hu : |u| ≤ B) (hv : |v| ≤ B) (huv : |u - v| ≤ c) :
    -(c ^ 2 / 4) ≤ u * v ∧ u * v ≤ B ^ 2 := by
  have hB : 0 ≤ B := (abs_nonneg _).trans hu
  have hc : 0 ≤ c := (abs_nonneg _).trans huv
  refine ⟨?_, ?_⟩
  · have h1 : (u - v) ^ 2 ≤ c ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) huv 2
    nlinarith [sq_nonneg (u + v)]
  · calc u * v ≤ |u * v| := le_abs_self _
      _ = |u| * |v| := abs_mul u v
      _ ≤ B * B := mul_le_mul hu hv (abs_nonneg _) hB
      _ = B ^ 2 := (sq B).symm

/-- **For rows of nonnegative weights summing to $1$ and weights $\nu \ge 0$ with
$\sum_s \nu(s) D(s, x) \le C \mu(x)$, the $\nu$-weighted squares of the row averages of a function
are at most $C$ times its $\mu$-weighted squares.** Let $I$ and $X$ be finite sets, let
$D(s, x) \ge 0$ for $s \in I$ and $x \in X$ with $\sum_x D(s, x) = 1$ for every $s$, let
$\nu \ge 0$ be a function on $I$, and let $\mu$ be a real function on $X$ and $C$ a real number
with $\sum_s \nu(s) D(s, x) \le C \mu(x)$ for every $x$. Then for every real function $h$ on $X$,
$$\sum_s \nu(s) \Bigl(\sum_x D(s, x) h(x)\Bigr)^2 \le C \sum_x \mu(x) h(x)^2.$$

Source: in substance, the step of the analyses of approximate dynamic programming in weighted $L_p$
norms under a concentrability coefficient (Jensen's inequality in each row of a stochastic matrix,
then the domination of the averaged distribution), as in R. Munos, *Performance Bounds in $L_p$-norm
for Approximate Value Iteration*, SIAM Journal on Control and Optimization 46 (2007). Derived here:
this form, with rectangular weights, two weightings and no sign condition on $\mu$ or $C$, with its
proof by the Cauchy–Schwarz inequality. -/
theorem sum_mul_sq_sum_mul_le_of_le_mul {I X : Type*} [Fintype I] [Fintype X] {D : I → X → ℝ}
    (hD0 : ∀ s x, 0 ≤ D s x) (hD1 : ∀ s, ∑ x, D s x = 1) {ν : I → ℝ} {μ : X → ℝ} {C : ℝ}
    (hν : ∀ s, 0 ≤ ν s) (hC : ∀ x, ∑ s, ν s * D s x ≤ C * μ x) (h : X → ℝ) :
    ∑ s, ν s * (∑ x, D s x * h x) ^ 2 ≤ C * ∑ x, μ x * h x ^ 2 := by
  -- each row: `(∑ D h)² ≤ (∑ D) (∑ D h²) = ∑ D h²`
  have hrow : ∀ s, (∑ x, D s x * h x) ^ 2 ≤ ∑ x, D s x * h x ^ 2 := fun s => by
    have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ (r := fun x => D s x * h x)
      (f := D s) (g := fun x => D s x * h x ^ 2) (fun x _ => hD0 s x)
      (fun x _ => mul_nonneg (hD0 s x) (sq_nonneg _)) (fun x _ => le_of_eq (by ring))
    rwa [hD1 s, one_mul] at hcs
  calc ∑ s, ν s * (∑ x, D s x * h x) ^ 2 ≤ ∑ s, ∑ x, ν s * D s x * h x ^ 2 := by
        refine Finset.sum_le_sum fun s _ => ?_
        simp only [mul_assoc, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hrow s) (hν s)
    _ = ∑ x, (∑ s, ν s * D s x) * h x ^ 2 := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
    _ ≤ ∑ x, C * μ x * h x ^ 2 :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hC x) (sq_nonneg _)
    _ = C * ∑ x, μ x * h x ^ 2 := by
        simp only [Finset.mul_sum, mul_assoc]

/-- **For a finite Markov decision process, $0 \le \gamma < 1$, and weights $\nu \ge 0$ whose
discounted state distributions under a deterministic policy are at most $C \mu$, the $\nu$-weighted
squared value error of a function is at most $C/(1 - \gamma)^2$ times its $\mu$-weighted squared
Bellman residual.** Let $M$ be a Markov decision process with finitely many states, real rewards
$r(s, a)$ and transition probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$,
let $0 \le \gamma < 1$ and let $\sigma$ be a deterministic policy, with Bellman operator
$(T_\sigma g)(x) = r(x, \sigma(x)) + \gamma \sum_y P(x, \sigma(x), y) g(y)$ and value $V^\sigma$.
Let $\nu \ge 0$ and $\mu$ be real functions on the states and $C$ a real number such that
$(1 - \gamma) \sum_{t \ge 0} \gamma^t \bigl(\nu (P^\sigma)^t\bigr)(x) \le C \mu(x)$ for every state
$x$, where $P^\sigma(s, s') = P(s, \sigma(s), s')$. Then for every real function $g$ on the states,
$$\sum_s \nu(s) \bigl(V^\sigma(s) - g(s)\bigr)^2 \le \frac{C}{(1 - \gamma)^2} \sum_x \mu(x)
\bigl((T_\sigma g)(x) - g(x)\bigr)^2.$$

Source: in substance, the route of the bounds in weighted quadratic norms through the discounted
future-state distribution of the policy and a concentrability coefficient of R. Munos, *Error Bounds
for Approximate Policy Iteration*, Proceedings of the 20th International Conference on Machine
Learning (ICML 2003). Derived here: this form, for a deterministic policy, two weightings and the
entrywise domination by $C \mu$, with its proof. -/
theorem sum_mul_policyValue_sub_sq_le (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (σ : S → A) {μ ν : S → ℝ} {C : ℝ} (hν : ∀ s, 0 ≤ ν s)
    (hC : ∀ x, ∑ s, ν s * visitation (transitionMatrix_mem_rowStochastic hM σ) hγ0 hγ1 s x ≤
      C * μ x) (g : S → ℝ) :
    ∑ s, ν s * (policyValue M γ hM hγ0 hγ1 σ s - g s) ^ 2 ≤
      C / (1 - γ) ^ 2 * ∑ x, μ x * (policyBellman M γ σ g x - g x) ^ 2 := by
  set hP := transitionMatrix_mem_rowStochastic hM σ
  have hne : (1 - γ) ≠ 0 := by linarith
  -- `V^σ - g` is `(1 - γ)⁻¹` times the visitation average of the residual
  have hdiff : ∀ s, policyValue M γ hM hγ0 hγ1 σ s - g s =
      (1 - γ)⁻¹ * ∑ x, visitation hP hγ0 hγ1 s x * (policyBellman M γ σ g x - g x) := fun s => by
    rw [sum_visitation_mul hP hγ0 hγ1 (fun x => policyBellman M γ σ g x - g x) s, ← mul_assoc,
      inv_mul_cancel₀ hne, one_mul]
    exact congrFun (policyValue_sub_eq_mrpValue_residual hM hγ0 hγ1 σ g) s
  have hJ := sum_mul_sq_sum_mul_le_of_le_mul (visitation_nonneg hP hγ0 hγ1)
    (sum_visitation hP hγ0 hγ1) hν hC (fun x => policyBellman M γ σ g x - g x)
  have hc : 0 ≤ ((1 - γ) ^ 2)⁻¹ := by positivity
  calc ∑ s, ν s * (policyValue M γ hM hγ0 hγ1 σ s - g s) ^ 2
      = ((1 - γ) ^ 2)⁻¹ * ∑ s, ν s *
          (∑ x, visitation hP hγ0 hγ1 s x * (policyBellman M γ σ g x - g x)) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [hdiff, mul_pow, inv_pow]
        ring
    _ ≤ ((1 - γ) ^ 2)⁻¹ * (C * ∑ x, μ x * (policyBellman M γ σ g x - g x) ^ 2) :=
        mul_le_mul_of_nonneg_left hJ hc
    _ = _ := by ring

/-- **Bellman residual minimisation from double samples.** Let $M$ be a Markov decision process
with finitely many states, real rewards $r(s, a)$ and transition probabilities $P(s, a, s')$ that
are nonnegative and sum to $1$ over $s'$, let $0 \le \gamma < 1$ and let $\sigma$ be a
deterministic policy, with Bellman operator
$(T_\sigma g)(x) = r(x, \sigma(x)) + \gamma \sum_y P(x, \sigma(x), y) g(y)$ and value $V^\sigma$.
Let $\mu$ be a real function on the states and $(f_j)_{j \in J}$ a finite family of real
functions on the states, and write
$\rho(g) = \sum_x \mu(x) \bigl((T_\sigma g)(x) - g(x)\bigr)^2$ and
$$Z_j(x, y, y') = \bigl(r(x, \sigma(x)) + \gamma f_j(y) - f_j(x)\bigr)
\bigl(r(x, \sigma(x)) + \gamma f_j(y') - f_j(x)\bigr).$$
Let $B$ and $R$ be real numbers with $|r(x, \sigma(x)) + \gamma f_j(y) - f_j(x)| \le B$ and
$f_j(x) - f_j(y) \le R$ for all $j$, $x$ and $y$. Let $(X_i, Y_i, Y'_i)$, $i = 1, \dots, N$, be
independent random triples of states with
$\Pr(X_i = x, Y_i = y, Y'_i = y') = \mu(x) P(x, \sigma(x), y) P(x, \sigma(x), y')$. Then:

1. $\mathbb{E}\, Z_j(X_i, Y_i, Y'_i) = \rho(f_j)$ for all $i$ and $j$;
2. $-\gamma^2 R^2 / 4 \le Z_j(x, y, y') \le B^2$ for all $j$, $x$, $y$ and $y'$;
3. for every $\varepsilon \ge 0$ there is a measurable event of probability at least $1 - 2 |J|
   \exp\bigl(-2 N \varepsilon^2 / (B^2 + \gamma^2 R^2 / 4)^2\bigr)$, read as $1 - 2|J|$ when $B^2 +
   \gamma^2 R^2 / 4 = 0$, on which every $k$ minimising $\frac1N \sum_i Z_k(X_i, Y_i, Y'_i)$ over
   $J$ satisfies, for every $j$, $\rho(f_k) \le \rho(f_j) + 2\varepsilon$, and moreover, for every
   nonnegative function $\nu$ on the states and real number $C$ such that $(1 - \gamma) \sum_{t \ge
   0} \gamma^t \bigl(\nu (P^\sigma)^t\bigr)(x) \le C \mu(x)$ for every state $x$, where $P^\sigma(s,
   s') = P(s, \sigma(s), s')$, $$\Bigl(\sum_s \nu(s) \bigl(V^\sigma(s) - f_k(s)\bigr)^2\Bigr)^{1/2}
   \le \frac{\sqrt C}{1 - \gamma} \bigl(\rho(f_j) + 2\varepsilon\bigr)^{1/2}.$$

Source: item 1 is O.-A. Maillard, R. Munos, A. Lazaric and M. Ghavamzadeh, *Finite-sample Analysis
of Bellman Residual Minimization*, Proceedings of the 2nd Asian Conference on Machine Learning, PMLR
13, 299–314, 2010, Section 3.2, p. 303, for the product of their Eq. (4), which is $Z_j$ with both
factors negated; the double sample itself is in L. Baird, *Residual Algorithms: Reinforcement
Learning with Function Approximation*, Proceedings of the Twelfth International Conference on
Machine Learning, 30–37, 1995, Section 6. Derived here: item 2, the bound of item 3 for a finite
class by Hoeffding's inequality and a union bound, its value bound in the norm of $\nu$ under the
domination by $C \mu$, and the proofs of items 2 and 3. -/
theorem doubleSampleBellmanResidual_spec [MeasurableSpace S] [MeasurableSingletonClass S]
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (σ : S → A) (μ : S → ℝ) {J : Type*}
    [Fintype J] (f : J → S → ℝ) {B R : ℝ}
    (hB : ∀ j x y, |M.reward x (σ x) + γ * f j y - f j x| ≤ B)
    (hR : ∀ j x y, f j x - f j y ≤ R) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {T : Fin N → Ω → S × S × S} (hT : ∀ i, Measurable (T i)) (hind : iIndepFun T P)
    (hlaw : ∀ i x y y', P.real (T i ⁻¹' {(x, y, y')}) =
      μ x * M.prob x (σ x) y * M.prob x (σ x) y') :
    let Z := fun (j : J) (z : S × S × S) => (M.reward z.1 (σ z.1) + γ * f j z.2.1 - f j z.1) *
      (M.reward z.1 (σ z.1) + γ * f j z.2.2 - f j z.1)
    let ρ := fun (g : S → ℝ) => ∑ x, μ x * (policyBellman M γ σ g x - g x) ^ 2
    (∀ i j, ∫ ω, Z j (T i ω) ∂P = ρ (f j)) ∧
    (∀ j z, -(γ ^ 2 * R ^ 2 / 4) ≤ Z j z ∧ Z j z ≤ B ^ 2) ∧
    ∀ ε : ℝ, 0 ≤ ε → ∃ E : Set Ω, MeasurableSet E ∧
      1 - 2 * Fintype.card J * exp (-2 * N * ε ^ 2 / (B ^ 2 + γ ^ 2 * R ^ 2 / 4) ^ 2) ≤
        P.real E ∧
      ∀ ω ∈ E, ∀ k, (∀ j, (1 / N : ℝ) * ∑ i, Z k (T i ω) ≤ (1 / N : ℝ) * ∑ i, Z j (T i ω)) →
        ∀ j, ρ (f k) ≤ ρ (f j) + 2 * ε ∧
          ∀ (ν : S → ℝ) (C : ℝ), (∀ s, 0 ≤ ν s) →
            (∀ x, ∑ s, ν s * visitation (transitionMatrix_mem_rowStochastic hM σ) hγ0 hγ1 s x ≤
              C * μ x) →
            √(∑ s, ν s * (policyValue M γ hM hγ0 hγ1 σ s - f k s) ^ 2) ≤
              √C / (1 - γ) * √(ρ (f j) + 2 * ε) := by
  intro Z ρ
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  -- the expectation
  have hmean : ∀ i j, ∫ ω, Z j (T i ω) ∂P = ρ (f j) := fun i j => by
    -- the triple takes finitely many values: sum over the point masses of its law
    rw [← integral_map (hT i).aemeasurable Measurable.of_discrete.aestronglyMeasurable,
      integral_fintype Integrable.of_finite]
    simp only [map_measureReal_apply (hT i) (measurableSet_singleton _), smul_eq_mul]
    have h := sum_law_mul μ (fun x y => M.prob x (σ x) y)
      (fun x y => M.reward x (σ x) + γ * f j y - f j x)
    simp only [sum_prob_mul_residual hM σ (f j)] at h
    change _ = ∑ x, μ x * (policyBellman M γ σ (f j) x - f j x) ^ 2
    rw [← h]
    exact Finset.sum_congr rfl fun z _ => by rw [hlaw i z.1 z.2.1 z.2.2]
  -- the range
  have hrange : ∀ j z, -(γ ^ 2 * R ^ 2 / 4) ≤ Z j z ∧ Z j z ≤ B ^ 2 := fun j z => by
    have huv : |(M.reward z.1 (σ z.1) + γ * f j z.2.1 - f j z.1) -
        (M.reward z.1 (σ z.1) + γ * f j z.2.2 - f j z.1)| ≤ γ * R := by
      rw [show (M.reward z.1 (σ z.1) + γ * f j z.2.1 - f j z.1) -
          (M.reward z.1 (σ z.1) + γ * f j z.2.2 - f j z.1) = γ * (f j z.2.1 - f j z.2.2) by ring,
        abs_mul, abs_of_nonneg hγ0]
      exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [hR j z.2.2 z.2.1], hR j _ _⟩) hγ0
    have h := mul_mem_Icc (hB j z.1 z.2.1) (hB j z.1 z.2.2) huv
    refine ⟨le_trans (le_of_eq (by ring)) h.1, h.2⟩
  refine ⟨hmean, hrange, fun ε hε => ?_⟩
  -- the event
  set E : Set Ω := {ω | ∀ j, 0 < N ∧ |(1 / N : ℝ) * ∑ i, Z j (T i ω) - ρ (f j)| < ε} with hE
  have hZm : ∀ j, Measurable fun ω => (1 / N : ℝ) * ∑ i, Z j (T i ω) := fun j =>
    (Finset.measurable_sum (f := fun i ω => Z j (T i ω)) Finset.univ
      fun i _ => (Measurable.of_discrete (f := Z j)).comp (hT i)).const_mul _
  have hEm : MeasurableSet E := by
    have : E = ⋂ j, ({_ω | 0 < N} ∩ {ω | |(1 / N : ℝ) * ∑ i, Z j (T i ω) - ρ (f j)| < ε}) := by
      ext ω; simp [hE]
    rw [this]
    exact MeasurableSet.iInter fun j => (MeasurableSet.const _).inter
      (measurableSet_lt (continuous_abs.measurable.comp ((hZm j).sub_const _)) measurable_const)
  refine ⟨E, hEm, ?_, fun ω hω k hk j => ?_⟩
  · -- the probability of the event
    rcases isEmpty_or_nonempty J with hJ | hJ
    · have hEu : E = Set.univ := by ext ω; simp [hE]
      rw [hEu, probReal_univ, Fintype.card_eq_zero, Nat.cast_zero]
      simp
    rcases Nat.eq_zero_or_pos N with hN | hN
    · have hcard : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos
      rw [hN]
      simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, exp_zero, mul_one]
      linarith [measureReal_nonneg (μ := P) (s := E)]
    set ℓ := B ^ 2 + γ ^ 2 * R ^ 2 / 4 with hℓ
    have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    have hone : ∀ j, P.real {ω | ε ≤ |(1 / N : ℝ) * ∑ i, Z j (T i ω) - ρ (f j)|} ≤
        2 * exp (-2 * N * ε ^ 2 / ℓ ^ 2) := by
      intro j
      let L : S × S × S → ℝ := fun z => Z j z + γ ^ 2 * R ^ 2 / 4
      have hind' : iIndepFun (fun i ω => L (T i ω)) P :=
        hind.comp (fun _ => L) (fun _ => Measurable.of_discrete)
      have hb : ∀ i, ∀ᵐ ω ∂P, L (T i ω) ∈ Set.Icc 0 ℓ := fun i =>
        Filter.Eventually.of_forall fun ω => by
          simp only [L, Set.mem_Icc]
          constructor <;> linarith [(hrange j (T i ω)).1, (hrange j (T i ω)).2]
      have h := MathlibExt.Probability.HoeffdingBounded.measureReal_abs_avg_sub_ge_le hind'
        (fun i => ((Measurable.of_discrete (f := L)).comp (hT i)).aemeasurable) hb hε
      have hLm : ∀ i, ∫ ω, L (T i ω) ∂P = ρ (f j) + γ ^ 2 * R ^ 2 / 4 := fun i => by
        have hi : Integrable (fun ω => Z j (T i ω)) P :=
          (Integrable.of_finite (f := Z j) (μ := P.map (T i))).comp_measurable (hT i)
        simp only [L]
        rw [integral_add hi (integrable_const _),
          hmean i j, integral_const, probReal_univ, one_smul]
      have hset : {ω | ε ≤ |(1 / N : ℝ) * ∑ i, L (T i ω) - (1 / N : ℝ) * ∑ i, ∫ ω, L (T i ω) ∂P|}
          = {ω | ε ≤ |(1 / N : ℝ) * ∑ i, Z j (T i ω) - ρ (f j)|} := by
        ext ω
        simp only [Set.mem_ofPred_eq, hLm, L, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        congr! 2
        field_simp
        ring
      rw [hset, sub_zero] at h
      exact h
    have hcompl : Eᶜ = ⋃ j, {ω | ε ≤ |(1 / N : ℝ) * ∑ i, Z j (T i ω) - ρ (f j)|} := by
      ext ω; simp [hE, hN]
    have hc : P.real Eᶜ ≤ 2 * Fintype.card J * exp (-2 * N * ε ^ 2 / ℓ ^ 2) := by
      rw [hcompl]
      calc _ ≤ ∑ j, P.real {ω | ε ≤ |(1 / N : ℝ) * ∑ i, Z j (T i ω) - ρ (f j)|} :=
            measureReal_iUnion_fintype_le _
        _ ≤ ∑ _j : J, 2 * exp (-2 * N * ε ^ 2 / ℓ ^ 2) := Finset.sum_le_sum fun j _ => hone j
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    rw [measureReal_compl hEm, probReal_univ] at hc
    linarith
  · -- the minimiser
    have hN : 0 < N := (hω j).1
    have hdev : ∀ j, |(1 / N : ℝ) * ∑ i, Z j (T i ω) - ρ (f j)| ≤ ε := fun j => (hω j).2.le
    have hres :=
      CSLibExt.MachineLearning.GeneralizationBounds.risk_le_add_two_mul_of_forall_abs_sub_le
      (R := fun j => ρ (f j)) (Rhat := fun j => (1 / N : ℝ) * ∑ i, Z j (T i ω)) hk hdev
    refine ⟨hres j, fun ν C hν hC => ?_⟩
    -- `μ` is nonnegative, being the law of the first coordinate
    have hμ : ∀ x, 0 ≤ μ x := fun x => by
      have h : ∑ y, ∑ y', P.real (T ⟨0, hN⟩ ⁻¹' {(x, y, y')}) = μ x := by
        simp only [hlaw, mul_assoc, ← Finset.mul_sum, hM.2 x (σ x), mul_one]
      rw [← h]
      exact Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun y' _ => measureReal_nonneg
    have h1γ : 0 < 1 - γ := by linarith
    have hρ : 0 ≤ ρ (f k) := Finset.sum_nonneg fun x _ => mul_nonneg (hμ x) (sq_nonneg _)
    have hsq := Real.sqrt_le_sqrt (sum_mul_policyValue_sub_sq_le hM hγ0 hγ1 σ hν hC (f k))
    rw [Real.sqrt_mul' _ hρ, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq h1γ.le] at hsq
    exact hsq.trans (by gcongr; exact hres j)

end Cslib.Algorithms.Lean.MarkovDecision
