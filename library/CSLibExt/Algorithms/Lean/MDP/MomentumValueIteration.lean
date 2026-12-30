/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess
public import MathlibExt.Probability.MarkovChain.AbsoluteSpectralGap
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Stationary
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation

import MathlibExt.Probability.DirichletForm.Finite
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Value iteration with momentum

Value iteration for one policy, $V \leftarrow r + \gamma P V$, reaches the value at the rate
$\gamma^k$, which is slow when the discount $\gamma$ is close to $1$. Does a momentum term, as in
the heavy-ball method, make it faster, and does it always converge?

Let $P$ be a row-stochastic matrix on a finite set of states, $r$ a reward vector and
$0 < \gamma < 1$ a discount; the value $V$ is the unique solution of $V = r + \gamma P V$.
Momentum value iteration with step $\alpha$ and momentum $\beta$ starts from two vectors $V_0$ and
$V_1$ and sets
$$V_{k+2} = V_{k+1} + \alpha (r + \gamma P V_{k+1} - V_{k+1}) + \beta (V_{k+1} - V_k).$$
The theorems take $\alpha = 2/(1 + \sqrt{1 - \gamma^2})$ and $\beta = \alpha - 1$, and write
$\rho = (1 - \sqrt{1 - \gamma^2})/\gamma$. A matrix is in detailed balance with a vector $\pi \ge 0$
when $\pi_i P_{ij} = \pi_j P_{ji}$ for all states $i, j$; the cycle of $n$ states is the matrix with
$P_{ij} = 1$ when $j = i + 1$ modulo $n$ and $0$ otherwise.

* `momentumVI`: the iterates $V_k$ of momentum value iteration.
* `step`, `rate`: the step $\alpha$ and the number $\rho$.
* `energy`: the quadratic form
  $\sum_i \pi_i u_i^2 - 2 \sum_i \pi_i u_i (P v)_i + \sum_i \pi_i v_i^2$.
* `wnorm`: the weighted norm $\|u\|_\pi = (\sum_i \pi_i u_i^2)^{1/2}$.
* `step_and_rate`: $0 < \rho < \gamma$, $\alpha - 1 = \rho^2$, $\alpha \gamma = 2 \rho$,
  $\gamma^2 \le 2\rho + \rho^2$, and the thresholds $2\rho + \rho^2 < 1$ exactly when
  $\gamma < 1/\sqrt 2$ and $\rho (1 + \sqrt 2) > 1$ exactly when $\gamma > 1/\sqrt 2$.
* `reversible_error_le`: for $P$ in detailed balance with $\pi \ge 0$, the energy is nonnegative
  and $\|V_k - V\|_\pi \le \rho^k (\|V_0 - V\|_\pi + k \sqrt{E})$, where $E$ is the energy of
  $(V_1 - V)/\rho$ and $V_0 - V$.
* `error_le_of_le`: for every $P$ and $\gamma \le 1/\sqrt 2$, the largest coordinate of
  $|V_k - V|$ is at most $(2\rho + \rho^2)^{\lfloor k/2 \rfloor}$ times the larger of those of
  $|V_0 - V|$ and $|V_1 - V|$, and $V_k \to V$ when $\gamma < 1/\sqrt 2$.
* `cycle_error_ge`: on the cycle of $n$ states with $4 \mid n$, for every reward some starts give
  an error whose largest coordinate is at least $(\rho(1 + \sqrt 2))^k$, and tends to infinity
  when $\gamma > 1/\sqrt 2$.
* `cycle_four_iff`: on the cycle of $4$ states, $V_k \to V$ for every reward and every start
  exactly when $\gamma < 1/\sqrt 2$.

**Reading.** For a chain in detailed balance the error decays at least like $k \rho^k$ in the
weighted norm, and $\rho < \gamma$; for $\gamma = 3/5$, $\rho = 1/3$. The weighted norm leaves out
the states with $\pi_i = 0$, so the bound says nothing about them. Without detailed balance the same
method still converges for every chain when $\gamma < 1/\sqrt 2$, but the factor $2\rho + \rho^2$ of
that bound over two steps is at least $\gamma^2$, so it shows no acceleration; at $\gamma = 1/\sqrt
2$ that bound is constant. On every cycle whose number of states is a multiple of $4$, the error
tends to infinity for some starts as soon as $\gamma > 1/\sqrt 2$, for example for $\gamma = 3/4$.

## References

* B. T. Polyak, *Some methods of speeding up the convergence of iteration methods*, USSR
  Computational Mathematics and Mathematical Physics 4 (1964).
* G. H. Golub and R. S. Varga, *Chebyshev semi-iterative methods, successive overrelaxation
  iterative methods, and second order Richardson iterative methods*, Numerische Mathematik 3 (1961).
* V. Goyal and J. Grand-Clément, *A first-order approach to accelerated value iteration*,
  Operations Research (2023).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.MomentumValueIteration

open Filter Topology Finset Matrix
open Cslib.Algorithms.Lean.MarkovDecision.Simplex (mrpValue mrpValue_eq)
open MathlibExt.Probability.AbsoluteSpectralGap (weightedPairing weightedPairing_eq_sum
  weightedPairing_self_nonneg weightedPairing_mulVec_self_le)

variable {S : Type*} [Fintype S]

/-- **Momentum value iteration.** For a matrix $P$ on a finite set of states, a reward vector $r$, a
discount $\gamma$, a step $\alpha$, a momentum $\beta$ and two starting vectors $V_0$ and $V_1$, the
iterates $V_0$, $V_1$ and
$$V_{k+2} = V_{k+1} + \alpha (r + \gamma P V_{k+1} - V_{k+1}) + \beta (V_{k+1} - V_k).$$

Source: the heavy-ball method of B. T. Polyak, *Some methods of speeding up the convergence of
iteration methods*, USSR Computational Mathematics and Mathematical Physics 4 (1964), applied to
value iteration as in V. Goyal and J. Grand-Clément, *A first-order approach to accelerated value
iteration*, Operations Research (2023), in substance. -/
def momentumVI (P : Matrix S S ℝ) (r : S → ℝ) (γ α β : ℝ) (V₀ V₁ : S → ℝ) : ℕ → S → ℝ
  | 0 => V₀
  | 1 => V₁
  | k + 2 => momentumVI P r γ α β V₀ V₁ (k + 1) +
      α • (r + γ • (P *ᵥ momentumVI P r γ α β V₀ V₁ (k + 1)) -
        momentumVI P r γ α β V₀ V₁ (k + 1)) +
      β • (momentumVI P r γ α β V₀ V₁ (k + 1) - momentumVI P r γ α β V₀ V₁ k)

/-- **Step of momentum value iteration.** For a discount $\gamma$, the number
$\alpha = 2/(1 + \sqrt{1 - \gamma^2})$; for $|\gamma| \ge 1$ the square root is $0$ and the number
is $2$.

Source: the step of the heavy-ball method of B. T. Polyak, *Some methods of speeding up the
convergence of iteration methods*, USSR Computational Mathematics and Mathematical Physics 4 (1964),
for a quadratic whose curvatures lie in $[1 - \gamma, 1 + \gamma]$, in substance. -/
noncomputable def step (γ : ℝ) : ℝ := 2 / (1 + √(1 - γ ^ 2))

/-- **Rate of momentum value iteration.** For a discount $\gamma \ne 0$, the number
$\rho = (1 - \sqrt{1 - \gamma^2})/\gamma$; for $\gamma = 0$ the number is $0$. For $0 < \gamma < 1$
it is the factor per step of the error bound for chains in detailed balance.

Source: the rate of the heavy-ball method of B. T. Polyak, *Some methods of speeding up the
convergence of iteration methods*, USSR Computational Mathematics and Mathematical Physics 4 (1964),
for a quadratic whose curvatures lie in $[1 - \gamma, 1 + \gamma]$, in substance. -/
noncomputable def rate (γ : ℝ) : ℝ := (1 - √(1 - γ ^ 2)) / γ

/-- **Energy of a pair of vectors.** For a matrix $P$, a weight vector $\pi$ and two vectors $u, v$
on a finite set of states, the number
$\sum_i \pi_i u_i^2 - 2 \sum_i \pi_i u_i (P v)_i + \sum_i \pi_i v_i^2$.

Source: introduced here. -/
noncomputable def energy (P : Matrix S S ℝ) (π u v : S → ℝ) : ℝ :=
  weightedPairing π u u - 2 * weightedPairing π u (P *ᵥ v) + weightedPairing π v v

/-- **Weighted norm.** For a weight vector $\pi$ and a vector $u$ on a finite set of states, the
number $(\sum_i \pi_i u_i^2)^{1/2}$, read as $0$ when the sum is negative, which can happen only
when some $\pi_i$ is negative; the states with $\pi_i = 0$ do not enter it.

Source: introduced here as notation. -/
noncomputable def wnorm (π u : S → ℝ) : ℝ := √(weightedPairing π u u)

/-! ### The step and the rate -/

section Rate

variable {γ : ℝ}

-- The number `√(1 - γ ^ 2)` lies in `(0, 1)` and its square is `1 - γ ^ 2`.
private lemma root_facts (h0 : 0 < γ) (h1 : γ < 1) :
    0 < √(1 - γ ^ 2) ∧ √(1 - γ ^ 2) < 1 ∧ √(1 - γ ^ 2) ^ 2 = 1 - γ ^ 2 := by
  have hpos : 0 < 1 - γ ^ 2 := by nlinarith
  refine ⟨Real.sqrt_pos.2 hpos, ?_, Real.sq_sqrt hpos.le⟩
  rw [Real.sqrt_lt' one_pos]
  nlinarith

-- The step and the rate in terms of the root.
private lemma rate_identities (h0 : 0 < γ) (h1 : γ < 1) :
    step γ - 1 = rate γ ^ 2 ∧ step γ * γ = 2 * rate γ := by
  obtain ⟨hs0, hs1, hs2⟩ := root_facts h0 h1
  unfold step rate
  set s := √(1 - γ ^ 2)
  have hg : γ ^ 2 = (1 - s) * (1 + s) := by linarith
  have h1s : (1 + s) ≠ 0 := by linarith
  have h1s' : (1 - s) ≠ 0 := by linarith
  have hγ : γ ≠ 0 := h0.ne'
  constructor
  · rw [div_pow, hg]
    field_simp
    ring
  · field_simp
    linear_combination 2 * hg - hs2

-- The quantity `2 ρ + ρ²` is `α (1 + γ) - 1`.
private lemma two_rate_add_sq (h0 : 0 < γ) (h1 : γ < 1) :
    2 * rate γ + rate γ ^ 2 = step γ * (1 + γ) - 1 := by
  obtain ⟨ha, hb⟩ := rate_identities h0 h1
  linear_combination -hb - ha

-- `1 / √2` as a square root.
private lemma inv_sqrt_two : 1 / √2 = √(1 / 2) := by
  rw [one_div, one_div, Real.sqrt_inv]

-- The threshold `γ ≤ 1 / √2` for `2 ρ + ρ² ≤ 1`.
private lemma c_le_one_iff (h0 : 0 < γ) (h1 : γ < 1) :
    2 * rate γ + rate γ ^ 2 ≤ 1 ↔ γ ≤ 1 / √2 := by
  obtain ⟨hs0, hs1, hs2⟩ := root_facts h0 h1
  rw [two_rate_add_sq h0 h1, inv_sqrt_two, Real.le_sqrt h0.le (by norm_num)]
  unfold step
  rw [show 2 / (1 + √(1 - γ ^ 2)) * (1 + γ) - 1 ≤ 1 ↔
      2 / (1 + √(1 - γ ^ 2)) * (1 + γ) ≤ 2 by constructor <;> intro h <;> linarith,
    div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  constructor
  · intro h
    have hγs : γ ≤ √(1 - γ ^ 2) := by linarith
    nlinarith
  · intro h
    have hγs : γ ≤ √(1 - γ ^ 2) := by
      rw [Real.le_sqrt h0.le (by nlinarith)]
      linarith
    linarith

-- The threshold `γ < 1 / √2` for `2 ρ + ρ² < 1`.
private lemma c_lt_one_iff (h0 : 0 < γ) (h1 : γ < 1) :
    2 * rate γ + rate γ ^ 2 < 1 ↔ γ < 1 / √2 := by
  obtain ⟨hs0, hs1, hs2⟩ := root_facts h0 h1
  rw [two_rate_add_sq h0 h1, inv_sqrt_two, Real.lt_sqrt h0.le]
  unfold step
  rw [show 2 / (1 + √(1 - γ ^ 2)) * (1 + γ) - 1 < 1 ↔
      2 / (1 + √(1 - γ ^ 2)) * (1 + γ) < 2 by constructor <;> intro h <;> linarith,
    div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
  constructor
  · intro h
    have hγs : γ < √(1 - γ ^ 2) := by linarith
    nlinarith
  · intro h
    have hγs : γ < √(1 - γ ^ 2) := by
      rw [Real.lt_sqrt h0.le]
      linarith
    linarith

-- `1 < ρ (1 + √2)` exactly when `1 < 2 ρ + ρ²`.
private lemma mu_gt_one_iff (h0 : 0 < γ) (h1 : γ < 1) :
    1 < rate γ * (1 + √2) ↔ 1 < 2 * rate γ + rate γ ^ 2 := by
  have hr : 0 < rate γ := div_pos (by linarith [(root_facts h0 h1).2.1]) h0
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2p : 1 < √2 := by
    rw [Real.lt_sqrt zero_le_one]
    norm_num
  constructor
  · intro h
    nlinarith
  · intro h
    by_contra hc
    push Not at hc
    have : (1 + rate γ) ^ 2 ≤ 2 := by
      have hle : 1 + rate γ ≤ √2 := by
        have : rate γ * (1 + √2) * (√2 - 1) ≤ 1 * (√2 - 1) :=
          mul_le_mul_of_nonneg_right hc (by linarith)
        nlinarith
      nlinarith
    nlinarith

end Rate

/-- **For a discount $0 < \gamma < 1$, the rate is positive and smaller than $\gamma$, the step and
momentum satisfy $\alpha - 1 = \rho^2$ and $\alpha\gamma = 2\rho$, and the thresholds for
$2\rho + \rho^2 < 1$ and $\rho(1 + \sqrt 2) > 1$ are $\gamma < 1/\sqrt 2$ and
$\gamma > 1/\sqrt 2$.** Let $0 < \gamma < 1$, $\alpha = 2/(1 + \sqrt{1 - \gamma^2})$ and
$\rho = (1 - \sqrt{1 - \gamma^2})/\gamma$. Then:

1. $0 < \rho < \gamma$;
2. $\alpha - 1 = \rho^2$;
3. $\alpha \gamma = 2\rho$;
4. $\gamma^2 \le 2\rho + \rho^2$;
5. $2\rho + \rho^2 < 1$ if and only if $\gamma < 1/\sqrt 2$;
6. $\rho (1 + \sqrt 2) > 1$ if and only if $\gamma > 1/\sqrt 2$.

Source: $\alpha$ and $\rho$ are the step and the rate of the heavy-ball method of B. T. Polyak,
*Some methods of speeding up the convergence of iteration methods*, USSR Computational Mathematics
and Mathematical Physics 4 (1964), in substance, for a quadratic whose curvatures lie in $[\mu, L]$
with $\mu = 1 - \gamma$ and $L = 1 + \gamma$: $\alpha = 4/(\sqrt L + \sqrt \mu)^2$ and
$\rho = (\sqrt L - \sqrt \mu)/(\sqrt L + \sqrt \mu)$. Derived here: items 4 to 6, with their proofs.
-/
theorem step_and_rate {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) :
    (0 < rate γ ∧ rate γ < γ) ∧ step γ - 1 = rate γ ^ 2 ∧ step γ * γ = 2 * rate γ ∧
    γ ^ 2 ≤ 2 * rate γ + rate γ ^ 2 ∧
    (2 * rate γ + rate γ ^ 2 < 1 ↔ γ < 1 / √2) ∧ (1 < rate γ * (1 + √2) ↔ 1 / √2 < γ) := by
  obtain ⟨hs0, hs1, hs2⟩ := root_facts h0 h1
  have hr : 0 < rate γ := div_pos (by linarith) h0
  refine ⟨⟨hr, ?_⟩, (rate_identities h0 h1).1, (rate_identities h0 h1).2, ?_,
    c_lt_one_iff h0 h1, ?_⟩
  · unfold rate
    rw [div_lt_iff₀ h0]
    nlinarith
  · have h2 : γ ≤ 2 * rate γ := by
      have := (rate_identities h0 h1).2
      unfold step at this
      have hst : 1 ≤ 2 / (1 + √(1 - γ ^ 2)) := by
        rw [le_div_iff₀ (by linarith)]
        linarith
      nlinarith
    nlinarith
  · rw [mu_gt_one_iff h0 h1, ← not_le, c_le_one_iff h0 h1, not_le]

/-! ### The error -/

section Error

variable {P : Matrix S S ℝ} {r V V₀ V₁ : S → ℝ} {γ : ℝ}

-- The error of momentum value iteration with `β = α - 1` satisfies a linear recursion.
private lemma error_succ_succ (hV : ∀ s, V s = r s + γ * ∑ s', P s s' * V s') (α : ℝ)
    (k : ℕ) : momentumVI P r γ α (α - 1) V₀ V₁ (k + 2) - V =
      (α * γ) • (P *ᵥ (momentumVI P r γ α (α - 1) V₀ V₁ (k + 1) - V)) -
        (α - 1) • (momentumVI P r γ α (α - 1) V₀ V₁ k - V) := by
  funext s
  set W := momentumVI P r γ α (α - 1) V₀ V₁ (k + 1)
  set U := momentumVI P r γ α (α - 1) V₀ V₁ k
  have hrec : momentumVI P r γ α (α - 1) V₀ V₁ (k + 2) =
      W + α • (r + γ • (P *ᵥ W) - W) + (α - 1) • (W - U) := rfl
  have hsub : (P *ᵥ (W - V)) s = (P *ᵥ W) s - ∑ s', P s s' * V s' := by
    simp only [mulVec, dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  simp only [hrec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hsub]
  linear_combination (-α) * hV s

-- With the step and momentum of the module, the error recursion has coefficients `2 ρ` and `ρ²`.
private lemma error_rec (hV : ∀ s, V s = r s + γ * ∑ s', P s s' * V s') (h0 : 0 < γ)
    (h1 : γ < 1) (k : ℕ) :
    momentumVI P r γ (step γ) (step γ - 1) V₀ V₁ (k + 2) - V =
      (2 * rate γ) • (P *ᵥ (momentumVI P r γ (step γ) (step γ - 1) V₀ V₁ (k + 1) - V)) -
        rate γ ^ 2 • (momentumVI P r γ (step γ) (step γ - 1) V₀ V₁ k - V) := by
  rw [error_succ_succ hV, (rate_identities h0 h1).1, (rate_identities h0 h1).2]

end Error

/-! ### Reversible chains -/

section Reversible

variable {P : Matrix S S ℝ} {π : S → ℝ}

-- The weighted pairing is symmetric for a matrix in detailed balance: both sides are minus the
-- Dirichlet form, which is symmetric.
private lemma self_adjoint (hrev : ProbabilityTheory.IsDetailedBalance π P) (u v : S → ℝ) :
    weightedPairing π u (P *ᵥ v) = weightedPairing π (P *ᵥ u) v := by
  have h1 := MathlibExt.Probability.DirichletForm.form_eq_neg_sum_mul_mulVec hrev u v
  have h2 := MathlibExt.Probability.DirichletForm.form_eq_neg_sum_mul_mulVec hrev v u
  have h3 := MathlibExt.Probability.DirichletForm.form_comm π P u v
  have h4 : ∑ x, π x * (P *ᵥ u) x * v x = ∑ x, π x * v x * (P *ᵥ u) x :=
    Finset.sum_congr rfl fun x _ => by ring
  rw [weightedPairing_eq_sum, weightedPairing_eq_sum]
  linarith

-- The weighted Cauchy–Schwarz inequality.
private lemma weighted_cs (hπ : ∀ i, 0 ≤ π i) (u v : S → ℝ) :
    weightedPairing π u v ^ 2 ≤ weightedPairing π u u * weightedPairing π v v := by
  simp only [weightedPairing_eq_sum]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => ?_) (fun i _ => ?_)
    (fun i _ => le_of_eq (by ring))
  · nlinarith [hπ i, mul_self_nonneg (u i)]
  · nlinarith [hπ i, mul_self_nonneg (v i)]

-- The weighted norm squared.
private lemma wnorm_sq (hπ : ∀ i, 0 ≤ π i) (u : S → ℝ) : wnorm π u ^ 2 = weightedPairing π u u :=
  Real.sq_sqrt (weightedPairing_self_nonneg hπ u)

-- The weighted norm is homogeneous.
private lemma wnorm_smul (c : ℝ) (u : S → ℝ) :
    wnorm π (c • u) = |c| * wnorm π u := by
  unfold wnorm
  have h : weightedPairing π (c • u) (c • u) = c ^ 2 * weightedPairing π u u := by
    rw [weightedPairing_eq_sum, weightedPairing_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

-- The energy is at least the square of the difference of the weighted norms.
private lemma energy_ge [DecidableEq S] (hP : P ∈ rowStochastic ℝ S) (hπ : ∀ i, 0 ≤ π i)
    (hrev : ProbabilityTheory.IsDetailedBalance π P) (u v : S → ℝ) :
    (wnorm π u - wnorm π v) ^ 2 ≤ energy P π u v := by
  have hcs := weighted_cs hπ u (P *ᵥ v)
  have hj := weightedPairing_mulVec_self_le hπ hP hrev v
  have hA := wnorm_sq hπ u
  have hC := wnorm_sq hπ v
  have hAn : 0 ≤ wnorm π u := Real.sqrt_nonneg _
  have hCn : 0 ≤ wnorm π v := Real.sqrt_nonneg _
  have hX : weightedPairing π u (P *ᵥ v) ≤ wnorm π u * wnorm π v := by
    have h2 : weightedPairing π u (P *ᵥ v) ^ 2 ≤ (wnorm π u * wnorm π v) ^ 2 := by
      rw [mul_pow, hA, hC]
      exact hcs.trans (mul_le_mul_of_nonneg_left hj (weightedPairing_self_nonneg hπ u))
    exact (abs_le_of_sq_le_sq' h2 (mul_nonneg hAn hCn)).2
  unfold energy
  nlinarith

-- One step of the recursion `Y ↦ 2 P Y - X` keeps the energy.
private lemma energy_step (hrev : ProbabilityTheory.IsDetailedBalance π P) (x y : S → ℝ) :
    energy P π ((2 : ℝ) • (P *ᵥ y) - x) y = energy P π y x := by
  have hsa := self_adjoint hrev x y
  unfold energy
  rw [weightedPairing_eq_sum, weightedPairing_eq_sum] at hsa
  simp only [weightedPairing_eq_sum]
  have h1 : ∑ i, π i * ((2 : ℝ) • (P *ᵥ y) - x) i * ((2 : ℝ) • (P *ᵥ y) - x) i -
      2 * ∑ i, π i * ((2 : ℝ) • (P *ᵥ y) - x) i * (P *ᵥ y) i =
      ∑ i, π i * x i * x i - 2 * ∑ i, π i * x i * (P *ᵥ y) i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
  have h2 : ∑ i, π i * y i * (P *ᵥ x) i = ∑ i, π i * (P *ᵥ x) i * y i :=
    Finset.sum_congr rfl fun i _ => by ring
  linear_combination h1 - 2 * hsa + 2 * h2

end Reversible

/-- **For a stochastic matrix in detailed balance with a vector $\pi \ge 0$ and a discount
$0 < \gamma < 1$, the error of momentum value iteration with step $\alpha$ and momentum $\alpha - 1$
is at most $\rho^k(\|V_0 - V\|_\pi + k \sqrt E)$ in the weighted norm after $k$ steps, with
$E \ge 0$ the energy of the first two errors.** Let $P$ be a row-stochastic matrix on a finite set
of states, $\pi \ge 0$ a vector with $\pi_i P_{ij} = \pi_j P_{ji}$ for all states $i, j$,
$0 < \gamma < 1$, $r$ a reward vector and $V$ the solution of $V = r + \gamma P V$. Let $V_k$ be the
iterates of momentum value iteration from $V_0$ and $V_1$ with step
$\alpha = 2/(1 + \sqrt{1 - \gamma^2})$ and momentum $\alpha - 1$, let
$\rho = (1 - \sqrt{1 - \gamma^2})/\gamma$, let $\|u\|_\pi = (\sum_i \pi_i u_i^2)^{1/2}$ and let
$E(u, v) = \sum_i \pi_i u_i^2 - 2 \sum_i \pi_i u_i (P v)_i + \sum_i \pi_i v_i^2$. Then:

1. $E(u, v) \ge 0$ for all vectors $u, v$;
2. for every $k$,
   $\|V_k - V\|_\pi \le \rho^k (\|V_0 - V\|_\pi + k \sqrt{E((V_1 - V)/\rho, V_0 - V)})$.

The norm leaves out the states with $\pi_i = 0$: for them the bound says nothing.

Source: in substance, the acceleration of momentum value iteration for chains in detailed balance is
in V. Goyal and J. Grand-Clément, *A first-order approach to accelerated value iteration*,
Operations Research (2023); the rate $\rho$ for symmetric linear systems is in B. T. Polyak, *Some
methods of speeding up the convergence of iteration methods*, USSR Computational Mathematics and
Mathematical Physics 4 (1964) and in G. H. Golub and R. S. Varga, *Chebyshev semi-iterative methods,
successive overrelaxation iterative methods, and second order Richardson iterative methods*,
Numerische Mathematik 3 (1961). Derived here: the bound with its constant and its proof by the
energy. -/
theorem reversible_error_le [DecidableEq S] {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S)
    {π : S → ℝ} (hπ : ∀ i, 0 ≤ π i) (hrev : ProbabilityTheory.IsDetailedBalance π P) {γ : ℝ}
    (h0 : 0 < γ) (h1 : γ < 1) (r V₀ V₁ : S → ℝ) :
    (∀ u v, 0 ≤ energy P π u v) ∧ ∀ k : ℕ,
      wnorm π (momentumVI P r γ (step γ) (step γ - 1) V₀ V₁ k - mrpValue P hP h0.le h1 r) ≤
        rate γ ^ k * (wnorm π (V₀ - mrpValue P hP h0.le h1 r) +
          k * √(energy P π ((rate γ)⁻¹ • (V₁ - mrpValue P hP h0.le h1 r))
            (V₀ - mrpValue P hP h0.le h1 r))) := by
  have hnn : ∀ u v, 0 ≤ energy P π u v := fun u v =>
    (sq_nonneg _).trans (energy_ge hP hπ hrev u v)
  refine ⟨hnn, ?_⟩
  set V := mrpValue P hP h0.le h1 r
  have hV : ∀ s, V s = r s + γ * ∑ s', P s s' * V s' := mrpValue_eq hP h0.le h1 r
  set ρ := rate γ
  have hρ : 0 < ρ := (step_and_rate h0 h1).1.1
  set e : ℕ → S → ℝ := fun k => momentumVI P r γ (step γ) (step γ - 1) V₀ V₁ k - V
  set Y : ℕ → S → ℝ := fun k => (ρ ^ k)⁻¹ • e k
  have hY : ∀ k, Y (k + 2) = (2 : ℝ) • (P *ᵥ Y (k + 1)) - Y k := by
    intro k
    have hrec := error_rec (V₀ := V₀) (V₁ := V₁) hV h0 h1 k
    simp only [Y, e]
    rw [hrec, mulVec_smul]
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  set E := energy P π (Y 1) (Y 0)
  have hE : ∀ k, energy P π (Y (k + 1)) (Y k) = E := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [hY k, energy_step hrev, ih]
  have hYn : ∀ k : ℕ, wnorm π (Y k) ≤ wnorm π (Y 0) + k * √E := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h := energy_ge hP hπ hrev (Y (k + 1)) (Y k)
      rw [hE k] at h
      have h2 : wnorm π (Y (k + 1)) - wnorm π (Y k) ≤ √E :=
        (le_abs_self _).trans (Real.abs_le_sqrt h)
      push_cast
      linarith
  intro k
  have hek : e k = ρ ^ k • Y k := by
    simp only [Y]
    rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero k hρ.ne'), one_smul]
  have hY0 : Y 0 = V₀ - V := by simp [Y, e, momentumVI]
  have hY1 : Y 1 = ρ⁻¹ • (V₁ - V) := by simp [Y, e, momentumVI]
  change wnorm π (e k) ≤ _
  rw [hek, wnorm_smul, abs_of_pos (pow_pos hρ k), ← hY0, ← hY1]
  exact mul_le_mul_of_nonneg_left (hYn k) (pow_pos hρ k).le

/-! ### Every stochastic matrix -/

section Every

variable {P : Matrix S S ℝ}

-- A stochastic matrix does not increase the largest coordinate in absolute value.
private lemma norm_mulVec_le [DecidableEq S] (hP : P ∈ rowStochastic ℝ S) (v : S → ℝ) :
    ‖P *ᵥ v‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  calc |(P *ᵥ v) i| = |∑ j, P i j * v j| := rfl
    _ ≤ ∑ j, |P i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, P i j * ‖v‖ := Finset.sum_le_sum fun j _ => by
        rw [abs_mul, abs_of_nonneg (nonneg_of_mem_rowStochastic hP)]
        exact mul_le_mul_of_nonneg_left (by simpa using norm_le_pi_norm v j)
          (nonneg_of_mem_rowStochastic hP)
    _ = ‖v‖ := by rw [← Finset.sum_mul, sum_row_of_mem_rowStochastic hP i, one_mul]

end Every

/-- **For every stochastic matrix and a discount $0 < \gamma \le 1/\sqrt 2$, the largest coordinate
of the error of momentum value iteration with step $\alpha$ and momentum $\alpha - 1$ is at most
$(2\rho + \rho^2)^{\lfloor k/2 \rfloor}$ times that of the first two errors, a bound that shows no
acceleration; for $\gamma < 1/\sqrt 2$ the iterates converge to the value.** Let $P$ be a
row-stochastic matrix on a finite set of states, $0 < \gamma < 1$, $r$ a reward vector and $V$ the
solution of $V = r + \gamma P V$. Let $V_k$ be the iterates of momentum value iteration from $V_0$
and $V_1$ with step $\alpha = 2/(1 + \sqrt{1 - \gamma^2})$ and momentum $\alpha - 1$, let $\rho =
(1 - \sqrt{1 - \gamma^2})/\gamma$, and let $\|u\|$ be the largest $|u_i|$ (and $0$ when there is no
state). Then:

1. if $\gamma \le 1/\sqrt 2$, then for every $k$,
   $\|V_k - V\| \le (2\rho + \rho^2)^{\lfloor k/2 \rfloor} \max(\|V_0 - V\|, \|V_1 - V\|)$; at
   $\gamma = 1/\sqrt 2$, $2\rho + \rho^2 = 1$ and the bound is constant;
2. if $\gamma < 1/\sqrt 2$, then $V_k \to V$.

Since $2\rho + \rho^2 \ge \gamma^2$, the factor of this bound over two steps is at least $\gamma^2$.

Source: in substance, the instability of momentum value iteration for general chains is in V. Goyal
and J. Grand-Clément, *A first-order approach to accelerated value iteration*, Operations Research
(2023). Derived here: both items, with their proofs. -/
theorem error_le_of_le [DecidableEq S] {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S) {γ : ℝ}
    (h0 : 0 < γ) (h1 : γ < 1) (r V₀ V₁ : S → ℝ) :
    (γ ≤ 1 / √2 → ∀ k : ℕ,
      ‖momentumVI P r γ (step γ) (step γ - 1) V₀ V₁ k - mrpValue P hP h0.le h1 r‖ ≤
        (2 * rate γ + rate γ ^ 2) ^ (k / 2) *
          max ‖V₀ - mrpValue P hP h0.le h1 r‖ ‖V₁ - mrpValue P hP h0.le h1 r‖) ∧
    (γ < 1 / √2 → Tendsto (momentumVI P r γ (step γ) (step γ - 1) V₀ V₁) atTop
      (𝓝 (mrpValue P hP h0.le h1 r))) := by
  set V := mrpValue P hP h0.le h1 r
  have hV : ∀ s, V s = r s + γ * ∑ s', P s s' * V s' := mrpValue_eq hP h0.le h1 r
  set ρ := rate γ
  have hρ : 0 < ρ := (step_and_rate h0 h1).1.1
  set c := 2 * ρ + ρ ^ 2
  have hc0 : 0 ≤ c := by positivity
  set e : ℕ → S → ℝ := fun k => momentumVI P r γ (step γ) (step γ - 1) V₀ V₁ k - V
  set M := max ‖V₀ - V‖ ‖V₁ - V‖
  have hstep : ∀ k, ‖e (k + 2)‖ ≤ c * max ‖e (k + 1)‖ ‖e k‖ := by
    intro k
    have hrec := error_rec (V₀ := V₀) (V₁ := V₁) hV h0 h1 k
    change ‖momentumVI P r γ (step γ) (step γ - 1) V₀ V₁ (k + 2) - V‖ ≤ _
    rw [hrec]
    calc _ ≤ ‖(2 * ρ) • (P *ᵥ e (k + 1))‖ + ‖ρ ^ 2 • e k‖ := norm_sub_le _ _
      _ = 2 * ρ * ‖P *ᵥ e (k + 1)‖ + ρ ^ 2 * ‖e k‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (by positivity), abs_of_pos (by positivity)]
      _ ≤ 2 * ρ * ‖e (k + 1)‖ + ρ ^ 2 * ‖e k‖ := by
          gcongr
          exact norm_mulVec_le hP _
      _ ≤ 2 * ρ * max ‖e (k + 1)‖ ‖e k‖ + ρ ^ 2 * max ‖e (k + 1)‖ ‖e k‖ := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = c * max ‖e (k + 1)‖ ‖e k‖ := by ring
  have hbound : γ ≤ 1 / √2 → ∀ k : ℕ, ‖e k‖ ≤ c ^ (k / 2) * M := by
    intro hγ
    have hc1 : c ≤ 1 := (c_le_one_iff h0 h1).2 hγ
    have hpair : ∀ j : ℕ, ‖e (2 * j)‖ ≤ c ^ j * M ∧ ‖e (2 * j + 1)‖ ≤ c ^ j * M := by
      intro j
      induction j with
      | zero =>
        simp only [mul_zero, zero_add, pow_zero, one_mul]
        exact ⟨le_max_left _ _, le_max_right _ _⟩
      | succ j ih =>
        have hM : 0 ≤ c ^ j * M := (norm_nonneg _).trans ih.1
        have h2 : ‖e (2 * (j + 1))‖ ≤ c ^ (j + 1) * M := by
          have := hstep (2 * j)
          rw [show 2 * j + 2 = 2 * (j + 1) by ring] at this
          calc _ ≤ c * max ‖e (2 * j + 1)‖ ‖e (2 * j)‖ := this
            _ ≤ c * (c ^ j * M) := by gcongr; exact max_le ih.2 ih.1
            _ = c ^ (j + 1) * M := by ring
        refine ⟨h2, ?_⟩
        have := hstep (2 * j + 1)
        rw [show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by ring,
          show 2 * j + 1 + 1 = 2 * (j + 1) by ring] at this
        calc _ ≤ c * max ‖e (2 * (j + 1))‖ ‖e (2 * j + 1)‖ := this
          _ ≤ c * (c ^ j * M) := by
              gcongr
              refine max_le (h2.trans ?_) ih.2
              rw [pow_succ]
              nlinarith
          _ = c ^ (j + 1) * M := by ring
    intro k
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · rw [show 2 * j / 2 = j by omega]
      exact (hpair j).1
    · rw [show (2 * j + 1) / 2 = j by omega]
      exact (hpair j).2
  refine ⟨hbound, fun hγ => ?_⟩
  have hc1 : c < 1 := (c_lt_one_iff h0 h1).2 hγ
  have hlim : Tendsto (fun k : ℕ => c ^ (k / 2) * M) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).comp
      (Nat.tendsto_div_const_atTop two_ne_zero)
    simpa using h.mul_const M
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun k => norm_nonneg _) (hbound hγ.le) hlim

/-! ### Cycles -/

section Cycle

variable {n : ℕ} [NeZero n]

-- The permutation matrix of the cycle moves each coordinate one step back.
private lemma cycle_mulVec (v : ZMod n → ℝ) (i : ZMod n) :
    ((Equiv.addRight (1 : ZMod n)).permMatrix ℝ *ᵥ v) i = v (i + 1) := by
  rw [permMatrix_mulVec]
  rfl

-- The pattern `1, 0, -1, 0` on `ZMod 4`.
private def pattern : ZMod 4 → ℝ := ![1, 0, -1, 0]

-- The pattern changes sign under a shift by two.
private lemma pattern_add_two (j : ZMod 4) : pattern (j + 2) = -pattern j := by
  fin_cases j <;> simp [pattern] <;> rfl

end Cycle

/-- **On the cycle of $n$ states with $4 \mid n$ and a discount $0 < \gamma < 1$, momentum value
iteration with step $\alpha$ and momentum $\alpha - 1$ has, for every reward, starts whose error
after $k$ steps has a coordinate of absolute value at least $(\rho (1 + \sqrt 2))^k$; for
$\gamma > 1/\sqrt 2$ this error tends to infinity.** Let $n \ge 1$ be a multiple of $4$, let $P$ be
the matrix on $\mathbb Z / n \mathbb Z$ with $P_{ij} = 1$ when $j = i + 1$ and $0$ otherwise, let
$0 < \gamma < 1$, $r$ a reward vector and $V$ the solution of $V = r + \gamma P V$. Let
$\alpha = 2/(1 + \sqrt{1 - \gamma^2})$ and $\rho = (1 - \sqrt{1 - \gamma^2})/\gamma$, and let
$\|u\| = \max_i |u_i|$. There are starts $V_0$ and $V_1$ such that the iterates $V_k$ of momentum
value iteration with step $\alpha$ and momentum $\alpha - 1$ satisfy:

1. $(\rho (1 + \sqrt 2))^k \le \|V_k - V\|$ for every $k$;
2. if $\gamma > 1/\sqrt 2$, then $\|V_k - V\| \to \infty$.

Source: in substance, the instability of momentum value iteration for general chains is in V. Goyal
and J. Grand-Clément, *A first-order approach to accelerated value iteration*, Operations Research
(2023). Derived here: the starts on these cycles, with the proof. -/
theorem cycle_error_ge {n : ℕ} [NeZero n] (hn : 4 ∣ n) {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1)
    (r : ZMod n → ℝ) : ∃ V₀ V₁ : ZMod n → ℝ, (∀ k : ℕ, (rate γ * (1 + √2)) ^ k ≤
      ‖momentumVI ((Equiv.addRight (1 : ZMod n)).permMatrix ℝ) r γ (step γ) (step γ - 1) V₀ V₁ k -
        mrpValue ((Equiv.addRight (1 : ZMod n)).permMatrix ℝ) permMatrix_mem_rowStochastic h0.le
          h1 r‖) ∧
      (1 / √2 < γ → Tendsto (fun k => ‖momentumVI ((Equiv.addRight (1 : ZMod n)).permMatrix ℝ) r γ
        (step γ) (step γ - 1) V₀ V₁ k - mrpValue ((Equiv.addRight (1 : ZMod n)).permMatrix ℝ)
          permMatrix_mem_rowStochastic h0.le h1 r‖) atTop atTop) := by
  set P := (Equiv.addRight (1 : ZMod n)).permMatrix ℝ
  set V := mrpValue P permMatrix_mem_rowStochastic h0.le h1 r
  have hV : ∀ s, V s = r s + γ * ∑ s', P s s' * V s' :=
    mrpValue_eq permMatrix_mem_rowStochastic h0.le h1 r
  set ρ := rate γ
  have hρ : 0 < ρ := (step_and_rate h0 h1).1.1
  set μ := ρ * (1 + √2)
  have hμ0 : 0 ≤ μ := by positivity
  have hμ1 : 1 / √2 < γ → 1 < μ := (step_and_rate h0 h1).2.2.2.2.2.2
  have hμ : μ ^ 2 = 2 * ρ * μ + ρ ^ 2 := by
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    simp only [μ]
    linear_combination ρ ^ 2 * h2
  clear_value μ
  set ψ := ZMod.castHom hn (ZMod 4)
  set f : ZMod n → ℝ := fun i => pattern (ψ i)
  have hf2 : ∀ x, f (x + 2) = -f x := by
    intro x
    simp only [f, map_add, map_ofNat, pattern_add_two]
  set s : ℕ → ZMod n → ℝ := fun k i => f (i + k)
  refine ⟨V + f, V + μ • s 1, ?_⟩
  set e : ℕ → ZMod n → ℝ := fun k =>
    momentumVI P r γ (step γ) (step γ - 1) (V + f) (V + μ • s 1) k - V
  have hsol : ∀ k, e k = μ ^ k • s k ∧ e (k + 1) = μ ^ (k + 1) • s (k + 1) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · funext i
        simp [e, s, momentumVI]
      · funext i
        simp [e, momentumVI]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hrec := error_rec (V₀ := V + f) (V₁ := V + μ • s 1) hV h0 h1 k
      change momentumVI P r γ (step γ) (step γ - 1) (V + f) (V + μ • s 1) (k + 2) - V = _
      rw [hrec]
      change (2 * ρ) • (P *ᵥ e (k + 1)) - ρ ^ 2 • e k = _
      rw [ih.1, ih.2]
      funext i
      have hPv : ∀ (v : ZMod n → ℝ) (j : ZMod n), (P *ᵥ v) j = v (j + 1) :=
        fun v j => cycle_mulVec v j
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec_smul, hPv, s]
      have h1' : f (i + 1 + ↑(k + 1)) = -f (i + ↑k) := by
        rw [← hf2]
        congr 1
        push_cast
        ring
      have h2' : f (i + ↑(k + 1 + 1)) = -f (i + ↑k) := by
        rw [← hf2]
        congr 1
        push_cast
        ring
      rw [h1', h2']
      linear_combination (μ ^ k * f (i + ↑k)) * hμ
  have hge : ∀ k : ℕ, μ ^ k ≤ ‖e k‖ := by
    intro k
    rw [(hsol k).1]
    have hcoord : (μ ^ k • s k) (-(k : ZMod n)) = μ ^ k := by
      simp [s, f, pattern]
    calc μ ^ k = |(μ ^ k • s k) (-(k : ZMod n))| := by
          rw [hcoord, abs_of_nonneg (pow_nonneg hμ0 k)]
      _ ≤ ‖μ ^ k • s k‖ := by simpa using norm_le_pi_norm (μ ^ k • s k) (-(k : ZMod n))
  exact ⟨hge, fun hγ => tendsto_atTop_mono hge (tendsto_pow_atTop_atTop_of_one_lt (hμ1 hγ))⟩

/-- **On the cycle of $4$ states with a discount $0 < \gamma < 1$, momentum value iteration with
step $\alpha$ and momentum $\alpha - 1$ converges to the value for every reward and every start
exactly when $\gamma < 1/\sqrt 2$.** Let $P$ be the matrix on $\mathbb Z / 4 \mathbb Z$ with
$P_{ij} = 1$ when $j = i + 1$ and $0$ otherwise, let $0 < \gamma < 1$ and
$\alpha = 2/(1 + \sqrt{1 - \gamma^2})$. For a reward vector $r$, let $V$ be the solution of
$V = r + \gamma P V$. Then the iterates of momentum value iteration with step $\alpha$ and momentum
$\alpha - 1$ converge to $V$ for every reward $r$ and all starts $V_0$, $V_1$ if and only if
$\gamma < 1/\sqrt 2$.

Source: in substance, the instability of momentum value iteration for general chains is in V. Goyal
and J. Grand-Clément, *A first-order approach to accelerated value iteration*, Operations Research
(2023). Derived here: the threshold $1/\sqrt 2$ on this cycle, with the proof. -/
theorem cycle_four_iff {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) :
    (∀ r V₀ V₁ : ZMod 4 → ℝ, Tendsto (momentumVI ((Equiv.addRight (1 : ZMod 4)).permMatrix ℝ) r
      γ (step γ) (step γ - 1) V₀ V₁) atTop
        (𝓝 (mrpValue ((Equiv.addRight (1 : ZMod 4)).permMatrix ℝ) permMatrix_mem_rowStochastic
          h0.le h1 r))) ↔
    γ < 1 / √2 := by
  constructor
  · intro h
    by_contra hγ
    push Not at hγ
    have hμ : 1 ≤ rate γ * (1 + √2) := by
      by_contra hlt
      push Not at hlt
      have := (step_and_rate h0 h1).2.2.2.2.2
      rcases hγ.lt_or_eq with hlt' | heq
      · exact absurd (this.2 hlt') (not_lt.2 hlt.le)
      · have hc : 2 * rate γ + rate γ ^ 2 ≤ 1 := (c_le_one_iff h0 h1).2 heq.ge
        have hc' : ¬ 2 * rate γ + rate γ ^ 2 < 1 := fun h' =>
          (lt_irrefl γ) (heq ▸ (c_lt_one_iff h0 h1).1 h')
        have hceq : 2 * rate γ + rate γ ^ 2 = 1 := le_antisymm hc (not_lt.1 hc')
        have hr : 0 < rate γ := (step_and_rate h0 h1).1.1
        have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hs2 : 0 < √2 := by positivity
        nlinarith
    obtain ⟨V₀, V₁, hge, -⟩ := cycle_error_ge (n := 4) dvd_rfl h0 h1 0
    have ht := h 0 V₀ V₁
    rw [tendsto_iff_norm_sub_tendsto_zero] at ht
    have hev : ∀ᶠ k in atTop,
        ‖momentumVI ((Equiv.addRight (1 : ZMod 4)).permMatrix ℝ) 0 γ (step γ) (step γ - 1) V₀ V₁ k -
          mrpValue ((Equiv.addRight (1 : ZMod 4)).permMatrix ℝ) permMatrix_mem_rowStochastic h0.le
            h1 0‖ < 1 :=
      ht.eventually (gt_mem_nhds one_pos)
    obtain ⟨k, hk⟩ := hev.exists
    have := (one_le_pow₀ hμ (n := k)).trans (hge k)
    linarith
  · intro hγ r V₀ V₁
    exact (error_le_of_le permMatrix_mem_rowStochastic h0 h1 r V₀ V₁).2 hγ

end Cslib.Algorithms.Lean.MarkovDecision.MomentumValueIteration
