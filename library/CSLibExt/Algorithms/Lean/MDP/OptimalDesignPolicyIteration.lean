/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.BellmanResidualBound
public import MathlibExt.LinearAlgebra.Matrix.KieferWolfowitz
import CSLibExt.Algorithms.Lean.MDP.ApproximateGreedyPolicyIteration
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Policy iteration from the points of an optimal design

Let `φ z ∈ ℝ^d` be features of the points `z` of a finite set and `w` a design on them, with
invertible information matrix `M = ∑ w z φ z φ zᵀ` and sensitivities `φ zᵀ M⁻¹ φ z ≤ g`. If a
function `q` is within `ε` of a linear function and is known within `β` at the points of positive
weight only, the weighted least-squares estimate extrapolates it within `ε + (ε + β) √g` at every
point. With the design of Kiefer and Wolfowitz (`OptimalDesign.kieferWolfowitz`), `g = d`. In a
Markov decision process whose action values are all within `ε` of linear functions of the
features of the state–action pairs, policy iteration that evaluates each policy only at the
points of such a design, extrapolates by least squares and acts greedily therefore loses at most
`2 (ε + (ε + β) √g) / (1 - γ)²` in the limit.

## Main statements

* `OptimalDesign.abs_inner_leastSquares_sub_le`: the extrapolation bound.
* `Cslib.Algorithms.Lean.MarkovDecision.optimalValue_sub_policyValue_le_of_design`: the bound
  for policy iteration.

## Implementation notes

The extrapolation bound writes `φ zᵀ θ̂ - q z` as the misspecification at `z` plus
`∑ w y (q̂ y - φ yᵀ θ) φ zᵀ M⁻¹ φ y`, and bounds the sum by Cauchy–Schwarz for the probability
weights `w`, since `∑ w y (φ zᵀ M⁻¹ φ y)² = φ zᵀ M⁻¹ φ z`. For policy iteration, the greedy step
loses at most `2 η` with `η = ε + (ε + β) √g`. By `approxGreedyPI_step_le`, with evaluation error
`0` and greedy error `2 η`, one step loses at most `2 η / (1 - γ)`, so that
`‖V* - V^{π_{k+1}}‖∞ ≤ γ ‖V* - V^{π_k}‖∞ + 2 η / (1 - γ)`, from the contraction bounds.
-/

@[expose] public section

namespace OptimalDesign

open Matrix Finset

variable {Z : Type*} [Fintype Z] {d : ℕ}

-- The information matrix applied to `u` is `∑ w z (φ z ⬝ᵥ u) φ z`.
private theorem informationMatrix_mulVec (φ : Z → Fin d → ℝ) (w : Z → ℝ) (u : Fin d → ℝ) :
    informationMatrix φ w *ᵥ u = ∑ z, (w z * (φ z ⬝ᵥ u)) • φ z := by
  simp only [informationMatrix, sum_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
    smul_smul]

-- The information matrix is symmetric, and so is its inverse.
private theorem transpose_inv_informationMatrix (φ : Z → Fin d → ℝ) (w : Z → ℝ) :
    (informationMatrix φ w)⁻¹ᵀ = (informationMatrix φ w)⁻¹ := by
  rw [transpose_nonsing_inv]
  congr 1
  simp only [informationMatrix, transpose_sum, transpose_smul, transpose_vecMulVec]

-- `∑ w z (u ⬝ᵥ φ z)² = u ⬝ᵥ M u`.
private theorem sum_mul_dotProduct_sq (φ : Z → Fin d → ℝ) (w : Z → ℝ) (u : Fin d → ℝ) :
    ∑ z, w z * (φ z ⬝ᵥ u) ^ 2 = u ⬝ᵥ (informationMatrix φ w *ᵥ u) := by
  rw [informationMatrix_mulVec, dotProduct_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [dotProduct_smul, smul_eq_mul, dotProduct_comm u (φ z)]
  ring

/-- **From data within $\beta$ at the points of positive weight of a design with an invertible
information matrix and sensitivities at most $g$, least squares extrapolates a function within
$\varepsilon$ of a linear one to every point with error at most $\varepsilon + (\varepsilon + \beta)
\sqrt{g}$.** Let $Z$ be a finite set, $\varphi(z) \in \mathbb{R}^d$ a feature vector for each $z \in
Z$, and $w$ a design, that is weights $w(z) \ge 0$ with $\sum_z w(z) = 1$, whose information matrix
$M = \sum_z w(z) \varphi(z) \varphi(z)^\top$ is invertible and whose sensitivities satisfy
$\varphi(z)^\top M^{-1} \varphi(z) \le g$ for every $z$. Let $q : Z \to \mathbb{R}$ be within
$\varepsilon$ of a linear function, $\lvert q(z) - \varphi(z)^\top \theta \rvert \le \varepsilon$
for every $z$, and let $\hat q$ be within $\beta$ of $q$ at the points of positive weight, $\lvert
\hat q(z) - q(z) \rvert \le \beta$ when $w(z) > 0$. Then the weighted least-squares estimate
$\hat\theta = M^{-1} \sum_z w(z) \hat q(z) \varphi(z)$ satisfies, at every $z \in Z$, $$\lvert
\varphi(z)^\top \hat\theta - q(z) \rvert \le \varepsilon + (\varepsilon + \beta) \sqrt{g}.$$

Source: [T. Lattimore, Cs. Szepesvári and G. Weisz, *Learning with Good Feature Representations
in Bandits and in RL with a Generative Model* (§4, Proposition 4.5 and its proof,
p. 4)][lattimore2020good], there for a design with $g = 2d$, given by their Theorem 4.4, and for
errors $\beta$ at every point. -/
theorem abs_inner_leastSquares_sub_le (φ : Z → Fin d → ℝ) {w : Z → ℝ}
    (hw : (∀ z, 0 ≤ w z) ∧ ∑ z, w z = 1) (hM : IsUnit (informationMatrix φ w)) {g : ℝ}
    (hg : ∀ z, sensitivity φ w z ≤ g) {q q' : Z → ℝ} {θ : Fin d → ℝ} {ε β : ℝ}
    (hε : ∀ z, |q z - φ z ⬝ᵥ θ| ≤ ε) (hβ : ∀ z, 0 < w z → |q' z - q z| ≤ β) (z : Z) :
    |φ z ⬝ᵥ ((informationMatrix φ w)⁻¹ *ᵥ ∑ y, (w y * q' y) • φ y) - q z| ≤
      ε + (ε + β) * √g := by
  set Mi := (informationMatrix φ w)⁻¹
  have hdet : IsUnit (informationMatrix φ w).det := (isUnit_iff_isUnit_det _).1 hM
  -- the estimate minus `θ`
  have hθ : Mi *ᵥ ∑ y, (w y * q' y) • φ y = θ + Mi *ᵥ ∑ y, (w y * (q' y - φ y ⬝ᵥ θ)) • φ y := by
    have h1 : Mi *ᵥ ∑ y, (w y * (φ y ⬝ᵥ θ)) • φ y = θ := by
      rw [← informationMatrix_mulVec, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
    calc Mi *ᵥ ∑ y, (w y * q' y) • φ y = Mi *ᵥ (∑ y, (w y * (φ y ⬝ᵥ θ)) • φ y +
          ∑ y, (w y * (q' y - φ y ⬝ᵥ θ)) • φ y) := by
          rw [← sum_add_distrib]
          congr 2
          funext y
          rw [← add_smul]
          ring_nf
      _ = θ + Mi *ᵥ ∑ y, (w y * (q' y - φ y ⬝ᵥ θ)) • φ y := by rw [mulVec_add, h1]
  -- the coefficients `c y = φ z ⬝ᵥ M⁻¹ φ y`
  set u := Mi *ᵥ φ z
  have hc : ∀ y, φ z ⬝ᵥ (Mi *ᵥ φ y) = φ y ⬝ᵥ u := fun y => by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_inv_informationMatrix,
      dotProduct_comm]
  have hsum : ∑ y, w y * (φ y ⬝ᵥ u) ^ 2 = sensitivity φ w z := by
    rw [sum_mul_dotProduct_sq, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec,
      dotProduct_comm]
    rfl
  -- the error at `z`
  have he : φ z ⬝ᵥ (Mi *ᵥ ∑ y, (w y * q' y) • φ y) - q z =
      (φ z ⬝ᵥ θ - q z) + ∑ y, w y * (q' y - φ y ⬝ᵥ θ) * (φ y ⬝ᵥ u) := by
    rw [hθ, dotProduct_add, mulVec_sum, dotProduct_sum]
    simp only [mulVec_smul, dotProduct_smul, smul_eq_mul, hc]
    ring
  obtain ⟨y₀, hy₀⟩ : ∃ y, 0 < w y := by
    by_contra h
    simp only [not_exists, not_lt] at h
    have := hw.2
    rw [sum_eq_zero fun y _ => le_antisymm (h y) (hw.1 y)] at this
    exact zero_ne_one this
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε y₀)
  have hβ0 : 0 ≤ β := (abs_nonneg _).trans (hβ y₀ hy₀)
  -- each term is at most `(ε + β) w y |c y|`
  have hterm : ∀ y, |w y * (q' y - φ y ⬝ᵥ θ) * (φ y ⬝ᵥ u)| ≤ (ε + β) * (w y * |φ y ⬝ᵥ u|) := by
    intro y
    rw [abs_mul, abs_mul, abs_of_nonneg (hw.1 y)]
    rcases (hw.1 y).eq_or_lt with h0 | h0
    · rw [← h0]
      simp
    have h1 : |q' y - φ y ⬝ᵥ θ| ≤ ε + β := by
      calc |q' y - φ y ⬝ᵥ θ| = |(q' y - q y) + (q y - φ y ⬝ᵥ θ)| := by ring_nf
        _ ≤ |q' y - q y| + |q y - φ y ⬝ᵥ θ| := abs_add_le _ _
        _ ≤ β + ε := add_le_add (hβ y h0) (hε y)
        _ = ε + β := add_comm _ _
    calc w y * |q' y - φ y ⬝ᵥ θ| * |φ y ⬝ᵥ u| ≤ w y * (ε + β) * |φ y ⬝ᵥ u| := by
          gcongr
      _ = (ε + β) * (w y * |φ y ⬝ᵥ u|) := by ring
  -- Cauchy–Schwarz for the probability weights
  have hcs : ∑ y, w y * |φ y ⬝ᵥ u| ≤ √g := by
    have h2 : (∑ y, w y * |φ y ⬝ᵥ u|) ^ 2 ≤ ∑ y, w y * (φ y ⬝ᵥ u) ^ 2 := by
      have := sum_mul_sq_le_sq_mul_sq univ (fun y => √(w y)) (fun y => √(w y) * |φ y ⬝ᵥ u|)
      simp only [mul_pow, Real.sq_sqrt (hw.1 _), sq_abs, ← mul_assoc,
        Real.mul_self_sqrt (hw.1 _), hw.2, one_mul] at this
      exact this
    rw [hsum] at h2
    exact Real.le_sqrt_of_sq_le (h2.trans (hg z))
  rw [he]
  calc |(φ z ⬝ᵥ θ - q z) + ∑ y, w y * (q' y - φ y ⬝ᵥ θ) * (φ y ⬝ᵥ u)|
      ≤ |φ z ⬝ᵥ θ - q z| + ∑ y, |w y * (q' y - φ y ⬝ᵥ θ) * (φ y ⬝ᵥ u)| :=
        (abs_add_le _ _).trans (add_le_add le_rfl (abs_sum_le_sum_abs _ _))
    _ ≤ ε + ∑ y, (ε + β) * (w y * |φ y ⬝ᵥ u|) := by
        refine add_le_add ?_ (sum_le_sum fun y _ => hterm y)
        rw [abs_sub_comm]
        exact hε z
    _ ≤ ε + (ε + β) * √g := by
        rw [← mul_sum]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hcs (by linarith))

end OptimalDesign

namespace Cslib.Algorithms.Lean.MarkovDecision

open Matrix Finset Filter Topology OptimalDesign Simplex

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ} {γ : ℝ}

section Step

variable (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
include hM hγ0 hγ1

-- One step: `V* - V^{π'} ≤ γ e + δ / (1 - γ)` when `|V* - V^π| ≤ e` and the greedy loss is at
-- most `δ`.
private theorem optimalValue_sub_policyValue_succ_le {π π' : S → A} {δ e : ℝ}
    (h : ∀ s, bellman M γ (policyValue M γ hM hγ0 hγ1 π) s -
      policyBellman M γ π' (policyValue M γ hM hγ0 hγ1 π) s ≤ δ)
    (he : ∀ s, |optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 π s| ≤ e) (s : S) :
    optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 π' s ≤
      γ * e + δ / (1 - γ) := by
  have h1 := abs_bellman_sub_le hM hγ0 he s
  have h2 := policyBellman_sub_le hM hγ0 π'
    (fun t => by
      simpa using approxGreedyPI_step_le hM hγ0 hγ1 (μ := π) (μ' := π')
        (J := policyValue M γ hM hγ0 hγ1 π) (δ := 0) (ε := δ) (fun _ => by simp)
        (fun s => by linarith [h s]) t) s
  have h3 := h s
  have e1 := congrFun (bellman_optimalValue hM hγ0 hγ1) s
  have e2 := congrFun (policyBellman_policyValue hM hγ0 hγ1 π') s
  have h1γ : 0 < 1 - γ := by linarith
  have e3 : γ * (δ / (1 - γ)) + δ = δ / (1 - γ) := by
    field_simp
    ring
  rw [abs_le] at h1
  linarith

end Step

/-- **In a finite Markov decision process with discount $0 \le \gamma < 1$ whose action values, for
the policies met, are within $\varepsilon$ of linear functions of the features, policy iteration
that knows them within $\beta$ at the points of a design with an invertible information matrix and
sensitivities at most $g$ and extrapolates by least squares loses at most $2 (\varepsilon +
(\varepsilon + \beta) \sqrt{g}) / (1 - \gamma)^2$ in the limit.** Let a Markov decision process have
finitely many states, a nonempty finite set of actions, real rewards $r(s, a)$ and transition
probabilities $P(s' \mid s, a)$, nonnegative and with sum $1$ over $s'$, and let $0 \le \gamma < 1$.
For a deterministic policy $\pi$, which plays the action $\pi(s)$ at the state $s$, let $V^\pi$ be
its value and $Q^\pi(s, a) = r(s, a) + \gamma \sum_{s'} P(s' \mid s, a) V^\pi(s')$ its action
values, and let $V^*$ be the optimal value. Let $\varphi(s, a) \in \mathbb{R}^d$ be features of the
state–action pairs and $w$ a design on the pairs, that is weights $w(s, a) \ge 0$ with sum $1$,
whose information matrix $M = \sum_{s, a} w(s, a) \varphi(s, a) \varphi(s, a)^\top$ is invertible
and whose sensitivities satisfy $\varphi(s, a)^\top M^{-1} \varphi(s, a) \le g$ for every pair. Let
$\pi_0, \pi_1, \dots$ be deterministic policies and $\varepsilon, \beta$ numbers such that, for
every $k$:

1. $Q^{\pi_k}$ is within $\varepsilon$ of a linear function: for some $\theta_k$,
   $\lvert Q^{\pi_k}(s, a) - \varphi(s, a)^\top \theta_k \rvert \le \varepsilon$ for every pair;
2. estimates $\hat q_k$ are within $\beta$ of $Q^{\pi_k}$ at the pairs of positive weight;
3. $\pi_{k+1}$ is greedy for the least-squares extrapolation
   $\varphi(s, a)^\top \hat\theta_k$, where $\hat\theta_k = M^{-1} \sum_{s, a} w(s, a)
   \hat q_k(s, a) \varphi(s, a)$: for every state $s$, the action $\pi_{k+1}(s)$ maximises
   $\varphi(s, a)^\top \hat\theta_k$ over $a$.

Let $\eta = \varepsilon + (\varepsilon + \beta) \sqrt{g}$ and $\lVert V \rVert_\infty =
\max_s \lvert V(s) \rvert$. Then, for every $k$ and every state $s$,
$$V^*(s) - V^{\pi_k}(s) \le \gamma^k \lVert V^* - V^{\pi_0} \rVert_\infty +
\frac{2 \eta (1 - \gamma^k)}{(1 - \gamma)^2},$$
and $\limsup_{k \to \infty} \lVert V^* - V^{\pi_k} \rVert_\infty \le 2 \eta / (1 - \gamma)^2$.

Source: the approximate policy iteration scheme is that of [T. Lattimore, Cs. Szepesvári and G.
Weisz, *Learning with Good Feature Representations in Bandits and in RL with a Generative Model*
(§6, Approximate policy iteration, p. 7)][lattimore2020good]. Once the greedy step loses at most $2
\eta$, the theorem `approxGreedyPI_le`, with evaluation error $0$ and greedy error $2 \eta$, gives
$V^* - V^{\pi_k} \le \gamma^k \lVert V^* - V^{\pi_0} \rVert_\infty + 2 \eta / (1 - \gamma)^2$, hence
the limit. The limit is also the case $h = 1$, $\lambda = 1$, evaluation error $0$ and greedy error
$2 \eta$ of [Y. Efroni, G. Dalal, B. Scherrer and S. Mannor, *How to Combine Tree-Search Methods in
Reinforcement Learning* (§2, equation (4), p. 2; §6, Definition 2, Algorithm 3 and Theorem 4, pp.
4–5)][efroni2019treesearch]: with $\lambda = 1$ the evaluation step of their Algorithm 3 returns the
value of the policy. Derived here: the factor $1 - \gamma^k$ in the bound for finite $k$. A related
result is Theorem 6.1 of Lattimore, Szepesvári and Weisz (§6, pp. 7–8), where the estimates come
from roll-outs, the design has $g = 2d$, and a bound with the factor $1 / (1 - \gamma)^2$ holds with
high probability for the last policy, through the propagation of errors in action values and a lemma
on greedy policies. -/
theorem optimalValue_sub_policyValue_le_of_design (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) {d : ℕ} (φ : S × A → Fin d → ℝ) {w : S × A → ℝ}
    (hw : (∀ z, 0 ≤ w z) ∧ ∑ z, w z = 1) (hI : IsUnit (informationMatrix φ w)) {g : ℝ}
    (hg : ∀ z, sensitivity φ w z ≤ g) (π : ℕ → S → A) (θ θ' : ℕ → Fin d → ℝ)
    (q' : ℕ → S × A → ℝ) {ε β : ℝ}
    (hε : ∀ k s a, |qValue M γ (policyValue M γ hM hγ0 hγ1 (π k)) s a - φ (s, a) ⬝ᵥ θ k| ≤ ε)
    (hβ : ∀ k s a, 0 < w (s, a) →
      |q' k (s, a) - qValue M γ (policyValue M γ hM hγ0 hγ1 (π k)) s a| ≤ β)
    (hθ' : ∀ k, θ' k = (informationMatrix φ w)⁻¹ *ᵥ ∑ z, (w z * q' k z) • φ z)
    (hgreedy : ∀ k s a, φ (s, a) ⬝ᵥ θ' k ≤ φ (s, π (k + 1) s) ⬝ᵥ θ' k) :
    (∀ k s, optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 (π k) s ≤
      γ ^ k * dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 (π 0)) +
        2 * (ε + (ε + β) * √g) * (1 - γ ^ k) / (1 - γ) ^ 2) ∧
    limsup (fun k => dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 (π k)))
      atTop ≤ 2 * (ε + (ε + β) * √g) / (1 - γ) ^ 2 := by
  classical
  set η := ε + (ε + β) * √g with hη
  set Vs := optimalValue M γ hM hγ0 hγ1
  set e : ℕ → ℝ := fun k => dist Vs (policyValue M γ hM hγ0 hγ1 (π k))
  have h1γ : 0 < 1 - γ := by linarith
  -- the extrapolation error
  have hext : ∀ k s a, |φ (s, a) ⬝ᵥ θ' k - qValue M γ (policyValue M γ hM hγ0 hγ1 (π k)) s a| ≤
      η := fun k s a => by
    rw [hθ' k]
    exact abs_inner_leastSquares_sub_le φ hw hI hg
      (q := fun z => qValue M γ (policyValue M γ hM hγ0 hγ1 (π k)) z.1 z.2) (θ := θ k)
      (fun z => hε k z.1 z.2) (fun z hz => hβ k z.1 z.2 hz) (s, a)
  obtain ⟨z₀, hz₀⟩ : ∃ z, 0 < w z := by
    by_contra h
    simp only [not_exists, not_lt] at h
    have := hw.2
    rw [sum_eq_zero fun z _ => le_antisymm (h z) (hw.1 z)] at this
    exact zero_ne_one this
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε 0 z₀.1 z₀.2)
  have hβ0 : 0 ≤ β := (abs_nonneg _).trans (hβ 0 z₀.1 z₀.2 hz₀)
  have hη0 : 0 ≤ η := by positivity
  -- the loss of the greedy step
  have hloss : ∀ k s, bellman M γ (policyValue M γ hM hγ0 hγ1 (π k)) s -
      policyBellman M γ (π (k + 1)) (policyValue M γ hM hγ0 hγ1 (π k)) s ≤ 2 * η := by
    intro k s
    have : bellman M γ (policyValue M γ hM hγ0 hγ1 (π k)) s ≤
        policyBellman M γ (π (k + 1)) (policyValue M γ hM hγ0 hγ1 (π k)) s + 2 * η := by
      refine Finset.sup'_le _ _ fun a _ => ?_
      have h1 := hext k s a
      have h2 := hext k s (π (k + 1) s)
      have h3 := hgreedy k s a
      rw [abs_le] at h1 h2
      simp only [policyBellman]
      linarith
    linarith
  -- the recursion on the sup-norm distances
  have hgap : ∀ k s, 0 ≤ Vs s - policyValue M γ hM hγ0 hγ1 (π k) s := fun k s =>
    sub_nonneg.2 (policyValue_le_optimalValue hM hγ0 hγ1 _ s)
  have habs : ∀ k s, |Vs s - policyValue M γ hM hγ0 hγ1 (π k) s| ≤ e k := fun k s => by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist _ _ s
  have he0 : ∀ k, 0 ≤ e k := fun k => dist_nonneg
  have hstep : ∀ k, e (k + 1) ≤ γ * e k + 2 * η / (1 - γ) := fun k => by
    refine (dist_pi_le_iff (by positivity)).2 fun s => ?_
    rw [Real.dist_eq, abs_of_nonneg (hgap (k + 1) s)]
    exact optimalValue_sub_policyValue_succ_le hM hγ0 hγ1 (hloss k) (habs k) s
  have hrec : ∀ k, e k ≤ γ ^ k * e 0 + 2 * η * (1 - γ ^ k) / (1 - γ) ^ 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      refine (hstep k).trans ?_
      have h2 : γ * (2 * η * (1 - γ ^ k) / (1 - γ) ^ 2) + 2 * η / (1 - γ) =
          2 * η * (1 - γ ^ (k + 1)) / (1 - γ) ^ 2 := by
        field_simp
        ring
      calc γ * e k + 2 * η / (1 - γ) ≤
            γ * (γ ^ k * e 0 + 2 * η * (1 - γ ^ k) / (1 - γ) ^ 2) + 2 * η / (1 - γ) := by
            gcongr
        _ = γ ^ (k + 1) * e 0 + 2 * η * (1 - γ ^ (k + 1)) / (1 - γ) ^ 2 := by
            rw [pow_succ]
            linear_combination h2
  refine ⟨fun k s => ((le_abs_self _).trans (habs k s)).trans (hrec k), ?_⟩
  -- the limit superior
  have hle : ∀ k, e k ≤ γ ^ k * e 0 + 2 * η / (1 - γ) ^ 2 := fun k => by
    refine (hrec k).trans (add_le_add le_rfl ?_)
    have : 0 ≤ γ ^ k := pow_nonneg hγ0 k
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) (by linarith))
      (by positivity)
  have hcob : IsCoboundedUnder (· ≤ ·) atTop e := isCoboundedUnder_le_of_le atTop he0
  refine le_of_forall_pos_le_add fun δ hδ => limsup_le_of_le hcob ?_
  have ht : Tendsto (fun k => γ ^ k * e 0) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).mul_const (e 0)
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with k hk
  linarith [hle k]

end Cslib.Algorithms.Lean.MarkovDecision
