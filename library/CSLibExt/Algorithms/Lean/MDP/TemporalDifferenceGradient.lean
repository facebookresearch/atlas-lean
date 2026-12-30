/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Stationary
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import MathlibExt.Probability.PoincareMixing
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.LinearCombination

/-!
# For nonzero discount, TD is a gradient for every parametrization iff detailed balance holds

Let $S$ be a finite set, $P$ a real $S \times S$ matrix, $\mu, r : S \to \mathbb{R}$ and $\gamma$ a
real number. For $v : S \to \mathbb{R}$, write $\delta_v(s) = r(s) + \gamma \sum_{s'} P(s, s')
v(s')-v(s)$; for stochastic $P$ this is the expected temporal-difference error. For values
$v_\theta$ that depend on a parameter $\theta$ in a real normed space, define the linear form
$g(\theta) = \sum_s \mu(s)\, \delta_{v_\theta}(s)\, D v_\theta(s)$ wherever every component of the
parametrization is differentiable. For stochastic $P$ and a probability law $\mu$, this is the
expected TD(0) update averaged over states drawn from $\mu$.

* For $\gamma \ne 0$, the update is the derivative of a function of the parameter for every
  parametrization exactly when $\mu(s) P(s, s') = \mu(s') P(s', s)$ for all $s, s'$, and already
  the tabular update $v_\theta = \theta$ decides it; no sign or normalization condition is needed.
* Under this detailed balance and $V = r + \gamma P V$, the update is minus the derivative of
  $\theta \mapsto \mathcal{E}(v_\theta - V)$ wherever every component of the parametrization is
  differentiable, where $\mathcal{E}(f) = \frac12 \sum_s \mu(s) f(s) \bigl(f(s) - \gamma (P
  f)(s)\bigr)$. In a real inner product space this energy does not increase along any differentiable
  flow satisfying $\langle \theta'(t), h \rangle = g(\theta(t))(h)$ for every $t$ and $h$, with the
  parametrization differentiable along the flow. When the rows of $P$ sum to $1$, $\mathcal{E}(f) =
  \frac12 (1 - \gamma) \sum_s \mu(s) f(s)^2 + \frac14 \gamma \sum_{s, s'} \mu(s) P(s, s') (f(s') -
  f(s))^2$.

## Implementation notes

The parameter spaces of the characterization are taken in the universe of $S$, so that they
include the tabular case $\mathbb{R}^S$.

## References

* Y. Ollivier, *Approximate Temporal Difference Learning is a Gradient Descent for Reversible
  Policies*, arXiv:1805.00869, 2018, Theorem 1, equation (17), p. 6, proof pp. 7–8, Dirichlet norm
  equation (11), p. 5 (not read; unverified).
* Y. Tang and R. Munos, *Towards a Better Understanding of Representation Dynamics under
  TD-learning*, arXiv:2305.18491, 2023 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.TemporalDifferenceGradient

open Finset ProbabilityTheory

universe u w

variable {S : Type u} [Fintype S]

/-- **Expected temporal-difference error at a state.** Let $S$ be a finite set of states, $r : S \to
\mathbb{R}$ rewards, $P$ a real $S \times S$ matrix, $\gamma$ a real number and $v : S \to
\mathbb{R}$. The error at $s$ is $r(s) + \gamma \sum_{s'} P(s, s') v(s') - v(s)$. For a stochastic
$P$ it is the expected temporal-difference error of one step from $s$.

Source: introduced here as notation. -/
def tdError (r : S → ℝ) (P : Matrix S S ℝ) (γ : ℝ) (v : S → ℝ) (s : S) : ℝ :=
  r s + γ * ∑ s', P s s' * v s' - v s

/-- **Energy of a value error.** Let $S$ be a finite set, $\mu : S \to \mathbb{R}$ weights, $P$ a
real $S \times S$ matrix and $\gamma$ a real number. The energy of $f : S \to \mathbb{R}$ is
$$\frac12 \sum_s \mu(s) f(s) \Bigl( f(s) - \gamma \sum_{s'} P(s, s') f(s') \Bigr).$$

Source: Y. Ollivier, *Approximate Temporal Difference Learning is a Gradient Descent for Reversible
Policies*, arXiv:1805.00869, 2018, Theorem 1, equation (17), p. 6 (not read; unverified), there for
a stochastic matrix $P$, a stationary law $\mu$ and $0 \le \gamma < 1$; the definition here drops
these hypotheses. -/
noncomputable def tdEnergy (μ : S → ℝ) (P : Matrix S S ℝ) (γ : ℝ) (f : S → ℝ) : ℝ :=
  1 / 2 * ∑ s, μ s * f s * (f s - γ * ∑ s', P s s' * f s')

-- The potential `∑ μ r v - ½ ∑ μ v² + ½ γ ∑∑ μ P v v'` of the tabular update.
private noncomputable def potential (μ r : S → ℝ) (P : Matrix S S ℝ) (γ : ℝ) (v : S → ℝ) : ℝ :=
  ∑ s, μ s * r s * v s - 1 / 2 * ∑ s, μ s * (v s * v s) +
    1 / 2 * γ * ∑ s, ∑ s', μ s * P s s' * (v s * v s')

-- The coordinate projection `f ↦ f s` on `S → ℝ`.
private abbrev pr (s : S) : (S → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) s

-- Under detailed balance, the two cross terms of a double sum agree.
private theorem sum_sum_swap {μ : S → ℝ} {P : Matrix S S ℝ} (hP : IsDetailedBalance μ P)
    (f h : S → ℝ) :
    ∑ s, ∑ s', μ s * P s s' * (f s * h s') = ∑ s, ∑ s', μ s * P s s' * (f s' * h s) := by
  rw [Finset.sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [hP x y]

-- A function on `S → ℝ` with derivative `∑ s, c s • pr s`, composed with a family `θ ↦ v θ`.
private theorem hasFDerivAt_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ψ : (S → ℝ) → ℝ} {c : S → ℝ} {v : E → S → ℝ} {θ : E}
    (hΨ : HasFDerivAt Ψ (∑ s, c s • pr s) (v θ))
    (hv : ∀ s, DifferentiableAt ℝ (fun θ => v θ s) θ) :
    HasFDerivAt (fun θ => Ψ (v θ)) (∑ s, c s • fderiv ℝ (fun θ => v θ s) θ) θ := by
  have hvec : HasFDerivAt v (ContinuousLinearMap.pi fun s => fderiv ℝ (fun θ => v θ s) θ) θ :=
    (hasFDerivAt_pi (φ := fun s θ => v θ s)).2 fun s => (hv s).hasFDerivAt
  refine (hΨ.comp θ hvec).congr_fderiv ?_
  ext h
  simp only [ContinuousLinearMap.comp_apply, _root_.sum_apply, _root_.smul_apply, pr,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.pi_apply, smul_eq_mul]

-- Under detailed balance, the tabular update is the derivative of the potential.
private theorem hasFDerivAt_potential (μ r : S → ℝ) (P : Matrix S S ℝ) (γ : ℝ)
    (hP : IsDetailedBalance μ P) (v : S → ℝ) :
    HasFDerivAt (potential μ r P γ) (∑ s, (μ s * tdError r P γ v s) • pr s) v := by
  have hp : ∀ s, HasFDerivAt (fun v : S → ℝ => v s) (pr s) v := fun s => hasFDerivAt_apply s v
  have h1 := HasFDerivAt.fun_sum (u := univ) fun s _ => (hp s).const_mul (μ s * r s)
  have h2 := HasFDerivAt.fun_sum (u := univ) fun s _ => ((hp s).fun_mul (hp s)).const_mul (μ s)
  have h3 := HasFDerivAt.fun_sum (u := univ) fun s _ => HasFDerivAt.fun_sum (u := univ)
    fun s' _ => ((hp s).fun_mul (hp s')).const_mul (μ s * P s s')
  refine ((h1.sub (h2.const_mul (1 / 2))).add (h3.const_mul (1 / 2 * γ))).congr_fderiv ?_
  ext h
  simp only [pr, _root_.add_apply, _root_.sub_apply, _root_.sum_apply, _root_.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, tdError]
  have k1 : ∑ s, ∑ s', μ s * P s s' * (v s * h s' + v s' * h s) =
      2 * ∑ s, μ s * (∑ s', P s s' * v s') * h s := by
    simp only [mul_add, Finset.sum_add_distrib]
    rw [sum_sum_swap hP, ← two_mul]
    congr 1
    exact sum_congr rfl fun s _ => by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact sum_congr rfl fun s' _ => by ring
  have k2 : ∑ s, μ s * (v s * h s + v s * h s) = 2 * ∑ s, μ s * v s * h s := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun s _ => by ring
  have k3 : ∑ s, μ s * (r s + γ * ∑ s', P s s' * v s' - v s) * h s =
      ∑ s, μ s * r s * h s + γ * ∑ s, μ s * (∑ s', P s s' * v s') * h s -
        ∑ s, μ s * v s * h s := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact sum_congr rfl fun s _ => by ring
  rw [k1, k2, k3]
  ring

-- The energy is minus the potential with zero reward.
private theorem tdEnergy_eq_neg_potential (μ : S → ℝ) (P : Matrix S S ℝ) (γ : ℝ) (f : S → ℝ) :
    tdEnergy μ P γ f = -potential μ 0 P γ f := by
  have h : ∑ s, μ s * f s * (f s - γ * ∑ s', P s s' * f s') = ∑ s, μ s * (f s * f s) -
      γ * ∑ s, ∑ s', μ s * P s s' * (f s * f s') := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine sum_congr rfl fun s _ => ?_
    have e : ∑ s', μ s * P s s' * (f s * f s') = μ s * f s * ∑ s', P s s' * f s' := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun s' _ => by ring
    rw [e]
    ring
  simp only [tdEnergy, potential, Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero,
    zero_sub]
  rw [h]
  ring

-- Under detailed balance and unit row sums, the energy is a weighted sum of squared values and
-- squared increments, by the identity for the Dirichlet form of a reversible matrix.
private theorem tdEnergy_eq {μ : S → ℝ} {P : Matrix S S ℝ} (γ : ℝ) (hP : IsDetailedBalance μ P)
    (hrow : ∀ s, ∑ s', P s s' = 1) (f : S → ℝ) :
    tdEnergy μ P γ f = 1 / 2 * (1 - γ) * ∑ s, μ s * f s ^ 2 +
      1 / 4 * γ * ∑ s, ∑ s', μ s * P s s' * (f s' - f s) ^ 2 := by
  have h1 : ∑ s, μ s * f s * (f s - γ * ∑ s', P s s' * f s') =
      (1 - γ) * ∑ s, μ s * f s ^ 2 + γ * ∑ s, μ s * f s * (f s - (P.mulVec f) s) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    simp only [Matrix.mulVec, dotProduct]
    ring
  have h2 : ∑ s, ∑ s', (f s - f s') ^ 2 * (μ s * P s s') =
      ∑ s, ∑ s', μ s * P s s' * (f s' - f s) ^ 2 :=
    sum_congr rfl fun s _ => sum_congr rfl fun s' _ => by ring
  rw [tdEnergy, h1, MathlibExt.Probability.PoincareMixing.sum_mul_sub_mulVec_eq hrow hP, h2]
  ring

-- The derivative of `w ↦ ℰ(w - V)` is minus the tabular update.
private theorem hasFDerivAt_tdEnergy_sub (μ r : S → ℝ) (P : Matrix S S ℝ) (γ : ℝ)
    (hP : IsDetailedBalance μ P) {V : S → ℝ} (hV : ∀ s, tdError r P γ V s = 0) (w : S → ℝ) :
    HasFDerivAt (fun w : S → ℝ => tdEnergy μ P γ fun s => w s - V s)
      (∑ s, (-(μ s * tdError r P γ w s)) • pr s) w := by
  have hδ : ∀ s, tdError r P γ w s = tdError 0 P γ (fun s => w s - V s) s := by
    intro s
    have h0 := hV s
    simp only [tdError, Pi.zero_apply, zero_add, mul_sub, Finset.sum_sub_distrib] at h0 ⊢
    linarith
  simp only [tdEnergy_eq_neg_potential, hδ]
  refine ((hasFDerivAt_potential μ 0 P γ hP _).comp w ((hasFDerivAt_id w).sub_const V)).neg
    |>.congr_fderiv ?_
  rw [ContinuousLinearMap.comp_id, ← Finset.sum_neg_distrib]
  exact sum_congr rfl fun s _ => (neg_smul _ _).symm

/-- **For a nonzero discount, the expected temporal-difference update is a gradient for every
parametrization exactly for reversible chains.** Let
$S$ be a finite set, $P$ a real $S \times S$ matrix, $\mu, r : S \to \mathbb{R}$ and $\gamma$ a
real number, and for $v : S \to \mathbb{R}$ let
$\delta_v(s) = r(s) + \gamma \sum_{s' \in S} P(s, s')\, v(s') - v(s)$. For a real normed space $E$
and a map $\theta \mapsto v_\theta$ from $E$ to $\mathbb{R}^S$, the expected temporal-difference
update at $\theta \in E$ is the continuous linear form
$$g(\theta) = \sum_{s \in S} \mu(s)\, \delta_{v_\theta}(s)\, D v_\theta(s)$$
on $E$, where $D v_\theta(s)$ is the derivative at $\theta$ of $\theta' \mapsto v_{\theta'}(s)$.
Consider the statements:

* (a) $\mu(s) P(s, s') = \mu(s') P(s', s)$ for all $s, s' \in S$;
* (b) for every real normed space $E$ whose type lies in the universe of the type $S$ and every
  map $\theta \mapsto v_\theta$ from $E$ to
  $\mathbb{R}^S$, there is $F : E \to \mathbb{R}$ whose derivative is $g(\theta)$ at every
  $\theta$ at which each $\theta' \mapsto v_{\theta'}(s)$ is differentiable;
* (c) there is $F : \mathbb{R}^S \to \mathbb{R}$ whose derivative at every $\theta$ is the tabular
  update $h \mapsto \sum_s \mu(s)\, \delta_\theta(s)\, h(s)$.

Then (a) implies (b) and (b) implies (c), for every real $\gamma$; if $\gamma \ne 0$, (c) implies
(a), so the three statements are equivalent. No sign, row-sum or normalization condition on $\mu$,
$P$ or $r$ is assumed.

Source: the implication from (a) to (b) is Y. Ollivier, *Approximate Temporal Difference Learning is
a Gradient Descent for Reversible Policies*, arXiv:1805.00869, 2018, Theorem 1, equation (17), p. 6,
proof pp. 7–8 (not read; unverified), there for a stochastic matrix $P$, a stationary law $\mu$ and
$0 \le \gamma < 1$; the statement here drops these hypotheses. That (b) implies (c) is the tabular
case. Derived here: the form without these hypotheses, and the converse from (c) to (a) for $\gamma
\ne 0$. Y. Tang and R. Munos, *Towards a Better Understanding of Representation Dynamics under
TD-learning*, arXiv:2305.18491, 2023 (not read; unverified), study the dynamics of representations
under temporal-difference learning. -/
theorem tdUpdate_isGradient_spec (μ r : S → ℝ) (P : Matrix S S ℝ) (γ : ℝ) :
    (IsDetailedBalance μ P →
      ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E → S → ℝ),
        ∃ F : E → ℝ, ∀ θ, (∀ s, DifferentiableAt ℝ (fun θ => v θ s) θ) →
          HasFDerivAt F (∑ s, (μ s * tdError r P γ (v θ) s) • fderiv ℝ (fun θ => v θ s) θ) θ) ∧
    ((∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E → S → ℝ),
        ∃ F : E → ℝ, ∀ θ, (∀ s, DifferentiableAt ℝ (fun θ => v θ s) θ) →
          HasFDerivAt F (∑ s, (μ s * tdError r P γ (v θ) s) • fderiv ℝ (fun θ => v θ s) θ) θ) →
      ∃ F : (S → ℝ) → ℝ, ∀ θ, HasFDerivAt F (∑ s, (μ s * tdError r P γ θ s) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) s) θ) ∧
    (γ ≠ 0 → (∃ F : (S → ℝ) → ℝ, ∀ θ, HasFDerivAt F (∑ s, (μ s * tdError r P γ θ s) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) s) θ) → IsDetailedBalance μ P) := by
  refine ⟨fun hP E _ _ v => ⟨fun θ => potential μ r P γ (v θ), fun θ hv =>
    hasFDerivAt_comp (hasFDerivAt_potential μ r P γ hP (v θ)) hv⟩, fun hb => ?_,
    fun hγ ⟨F, hF⟩ => ?_⟩
  · obtain ⟨F, hF⟩ := hb (S → ℝ) fun θ => θ
    refine ⟨F, fun θ => ?_⟩
    have hp : ∀ s, HasFDerivAt (fun v : S → ℝ => v s) (pr s) θ := fun s => hasFDerivAt_apply s θ
    have e : ∀ s, fderiv ℝ (fun θ : S → ℝ => θ s) θ = pr s := fun s => (hp s).fderiv
    simpa only [e] using hF θ fun s => (hp s).differentiableAt
  · -- The derivative of the update is symmetric.
    classical
    have hp : ∀ s, HasFDerivAt (fun v : S → ℝ => v s) (pr s) 0 := fun s => hasFDerivAt_apply s 0
    have hc := fun s => ((((hasFDerivAt_const (r s) (0 : S → ℝ)).add
      ((HasFDerivAt.fun_sum (u := univ) fun s' _ => (hp s').const_mul (P s s')).const_mul
        γ)).sub (hp s)).const_mul (μ s))
    have hG := HasFDerivAt.fun_sum (u := univ) fun s _ => (hc s).smul_const (pr s)
    intro i j
    have hsym := second_derivative_symmetric (f := F)
      (f' := fun θ => ∑ s, (μ s * tdError r P γ θ s) • pr s) hF hG (Pi.single i 1) (Pi.single j 1)
    simp only [pr, _root_.sum_apply, ContinuousLinearMap.smulRight_apply, _root_.smul_apply,
      _root_.sub_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, zero_add, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsym
    by_cases hij : i = j
    · subst hij
      rfl
    · simp only [hij, Ne.symm hij, ite_false, sub_zero] at hsym
      exact mul_left_cancel₀ hγ (by linear_combination -hsym)

/-- **Under detailed balance, the energy of the value error is nonincreasing along the expected
temporal-difference flow.** Let $S$ be a finite set, $P$ a real $S \times S$ matrix, $\mu, r : S \to
\mathbb{R}$ and $\gamma$ a real number, with $\mu(s) P(s, s') = \mu(s') P(s', s)$ for all $s, s'$.
For $v : S \to \mathbb{R}$ let $\delta_v(s) = r(s) + \gamma \sum_{s'} P(s, s')\, v(s') - v(s)$, and
for $f : S \to \mathbb{R}$ let $$\mathcal{E}(f) = \frac12 \sum_{s \in S} \mu(s)\, f(s) \Bigl(f(s) -
\gamma \sum_{s' \in S} P(s, s')\, f(s')\Bigr).$$ For a real normed space $E$ and a map $\theta
\mapsto v_\theta$ from $E$ to $\mathbb{R}^S$, let $g(\theta) = \sum_s \mu(s)\,
\delta_{v_\theta}(s)\, D v_\theta(s)$ be the expected temporal-difference update, where $D
v_\theta(s)$ is the derivative at $\theta$ of $\theta' \mapsto v_{\theta'}(s)$.

1. Suppose that $V : S \to \mathbb{R}$ satisfies $\delta_V = 0$, that is $V = r + \gamma P V$. Then:
   * for every real normed space $E$, every map $\theta \mapsto v_\theta$ and every $\theta \in E$
     at which each $\theta' \mapsto v_{\theta'}(s)$ is differentiable,
     $\theta' \mapsto \mathcal{E}(v_{\theta'} - V)$ has the derivative $-g(\theta)$ at $\theta$;
   * for every real inner product space $E$, every map $\theta \mapsto v_\theta$ and every curve
     $t \mapsto \theta(t)$ in $E$ with derivative $\theta'(t)$ at every $t$, such that each
     $\theta \mapsto v_\theta(s)$ is differentiable at every $\theta(t)$ and
     $\langle \theta'(t), h \rangle = g(\theta(t))(h)$ for every $t$ and $h \in E$, the function
     $t \mapsto \mathcal{E}(v_{\theta(t)} - V)$ is nonincreasing.
2. If $\sum_{s'} P(s, s') = 1$ for every $s$, then for every $f$
   $$\mathcal{E}(f) = \frac12 (1 - \gamma) \sum_{s \in S} \mu(s)\, f(s)^2
   {} + \frac14 \gamma \sum_{s, s' \in S} \mu(s)\, P(s, s') \bigl(f(s') - f(s)\bigr)^2 ;$$
   if moreover $\mu(s) \ge 0$ and $P(s, s') \ge 0$ for all $s, s'$ and $\gamma \ge 0$, then
   $\mathcal{E}(f) \ge \frac12 (1 - \gamma) \sum_s \mu(s)\, f(s)^2$.

Source: the derivative in item 1 and the identity of item 2 are Y. Ollivier, *Approximate Temporal
Difference Learning is a Gradient Descent for Reversible Policies*, arXiv:1805.00869, 2018, Theorem
1, equation (17), p. 6, proof pp. 7–8, with the Dirichlet norm of equation (11), p. 5 (not read;
unverified), there for a stochastic matrix $P$, a stationary law $\mu$ and $0 \le \gamma < 1$; the
statement here drops these hypotheses, except unit row sums in item 2. With unit row sums, the
identity of item 2 also follows from the identity behind the variational characterisation (5) of A.
Sinclair, *Combin. Probab. Comput.* 1 (1992) (not read; unverified). The lower bound of item 2
follows by dropping the second sum, which is nonnegative when $\mu$, $P$ and $\gamma$ are
nonnegative. Derived here: the form without these hypotheses, and that the energy does not increase
along the gradient flow in item 1. Y. Tang and R. Munos, *Towards a Better Understanding of
Representation Dynamics under TD-learning*, arXiv:2305.18491, 2023 (not read; unverified), study the
dynamics of representations under temporal-difference learning. -/
theorem tdEnergy_spec (μ r : S → ℝ) (P : Matrix S S ℝ) (γ : ℝ) (V : S → ℝ)
    (hDB : IsDetailedBalance μ P) :
    ((∀ s, tdError r P γ V s = 0) →
      (∀ (E : Type w) [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E → S → ℝ) (θ : E),
        (∀ s, DifferentiableAt ℝ (fun θ => v θ s) θ) →
        HasFDerivAt (fun θ => tdEnergy μ P γ fun s => v θ s - V s)
          (-∑ s, (μ s * tdError r P γ (v θ) s) • fderiv ℝ (fun θ => v θ s) θ) θ) ∧
      ∀ (E : Type w) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : E → S → ℝ)
        (θ θ' : ℝ → E), (∀ t, HasDerivAt θ (θ' t) t) →
        (∀ t s, DifferentiableAt ℝ (fun θ => v θ s) (θ t)) →
        (∀ t h, inner ℝ (θ' t) h =
          (∑ s, (μ s * tdError r P γ (v (θ t)) s) • fderiv ℝ (fun θ => v θ s) (θ t)) h) →
        Antitone fun t => tdEnergy μ P γ fun s => v (θ t) s - V s) ∧
    ((∀ s, ∑ s', P s s' = 1) → ∀ f : S → ℝ,
      tdEnergy μ P γ f = 1 / 2 * (1 - γ) * ∑ s, μ s * f s ^ 2 +
        1 / 4 * γ * ∑ s, ∑ s', μ s * P s s' * (f s' - f s) ^ 2 ∧
      ((∀ s, 0 ≤ μ s) → (∀ s s', 0 ≤ P s s') → 0 ≤ γ →
        1 / 2 * (1 - γ) * ∑ s, μ s * f s ^ 2 ≤ tdEnergy μ P γ f)) := by
  refine ⟨fun hV => ?_, fun hrow f => ⟨tdEnergy_eq γ hDB hrow f, fun hμ hP hγ => ?_⟩⟩
  · have hd : ∀ (E : Type w) [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E → S → ℝ) (θ : E),
        (∀ s, DifferentiableAt ℝ (fun θ => v θ s) θ) →
        HasFDerivAt (fun θ => tdEnergy μ P γ fun s => v θ s - V s)
          (-∑ s, (μ s * tdError r P γ (v θ) s) • fderiv ℝ (fun θ => v θ s) θ) θ := by
      intro E _ _ v θ hv
      refine (hasFDerivAt_comp (hasFDerivAt_tdEnergy_sub μ r P γ hDB hV _) hv).congr_fderiv ?_
      simp only [neg_smul, Finset.sum_neg_distrib]
    refine ⟨hd, fun E _ _ v θ θ' hθ hv hflow => ?_⟩
    refine antitone_of_hasDerivAt_nonpos (fun t => (hd E v (θ t) (hv t)).comp_hasDerivAt t (hθ t))
      fun t => ?_
    simp only [Pi.zero_apply, neg_apply, neg_nonpos, ← hflow]
    exact real_inner_self_nonneg
  · rw [tdEnergy_eq γ hDB hrow f]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sum_nonneg fun s _ =>
      sum_nonneg fun s' _ => mul_nonneg (mul_nonneg (hμ s) (hP s s')) (sq_nonneg _)))

end Cslib.Algorithms.Lean.MarkovDecision.TemporalDifferenceGradient
