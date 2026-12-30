/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.QBellman
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Fintype.BigOperators

/-!
# Q*(λ) control with a behavior close to greedy

The expected updates of $Q^*(\lambda)$ move an action value $Q_k$ by a step $\alpha_k \in [0, 1]$,
the same for all state–action pairs, along the correction $D_k = (I - \lambda\gamma
P^{\mu_k})^{-1}(TQ_k - Q_k)$, where $T$ is the optimality operator for a discount $0 \le \gamma < 1$
and $\mu_k$ the behavior policy.

* `qLambda_control_near_greedy`: for every $\lambda \in [0, 1]$, if each $\mu_k$ puts mass at least
  $1 - \delta$ on the greedy actions of $Q_k$ and $\rho = \gamma(1 + \lambda(\delta + \sqrt\delta))
  \le 1$, a weighted combination of the Bellman residual and the errors above and below $Q^*$ is
  multiplied by at most $1 - \alpha_k(1 - \rho)$ at step $k$; if moreover $\delta > 0$, $\rho < 1$
  and $\sum_k \alpha_k = \infty$, then $Q_k \to Q^*$.
* `qLambda_arbitrary_behavior`: without a condition on the behavior this fails when
  $2\lambda\gamma > 1 - \gamma$: on a process with two states and two actions, a fixed behavior that
  always plays an action suboptimal for $Q^*$ makes one step multiply the error by $-\gamma(1 +
  \lambda)/(1 - \lambda\gamma)$, and starts arbitrarily close to $Q^*$ leave the ball of radius
  $1/2$ around it.

## References

* A. Harutyunyan, M. G. Bellemare, T. Stepleton and R. Munos, *Q(λ) with Off-Policy Corrections*
  (§4, discussion of Theorem 2, p. 6; §5, (10), p. 7; §5.2, Lemma 2 and its proof, p. 8; §8, p. 13)
* [J. N. Tsitsiklis, *On the Convergence of Optimistic Policy Iteration* (§3, Proposition 1,
  p. 63, and the inequality on p. 64; §4, Proposition 3, pp. 68–69; §5, Proposition 5,
  pp. 70–71)][tsitsiklis2002optimistic]
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.QLambdaControl

open Finset

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ}

-- An average with probability weights of values at most `c` is at most `c`.
omit [Fintype S] [Nonempty A] in
private lemma avg_le {w f : A → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {c : ℝ}
    (h : ∀ i, f i ≤ c) : ∑ i, w i * f i ≤ c :=
  (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw0 i)).trans
    (by rw [← sum_mul, hw1, one_mul])

-- The same for averages over next states.
omit [Fintype A] [Nonempty A] in
private lemma avgS_le {w f : S → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {c : ℝ}
    (h : ∀ i, f i ≤ c) : ∑ i, w i * f i ≤ c :=
  (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw0 i)).trans
    (by rw [← sum_mul, hw1, one_mul])

-- Maximum principle for the resolvent of `l P^μ`: if `Z ≤ c + l P^μ Z` with `0 ≤ l < 1`, then
-- `Z ≤ c / (1 - l)`.
omit [Nonempty A] in
private lemma le_div_of_resolvent (hM : M.Stochastic) {μ : S → A → ℝ}
    (hμ0 : ∀ y b, 0 ≤ μ y b) (hμ1 : ∀ y, ∑ b, μ y b = 1) {l c : ℝ} (hl0 : 0 ≤ l) (hl1 : l < 1)
    {Z : S × A → ℝ} (h : ∀ p, Z p ≤ c + l * ∑ y, M.prob p.1 p.2 y * ∑ b, μ y b * Z (y, b))
    (p : S × A) : Z p ≤ c / (1 - l) := by
  obtain ⟨p₀, -, hp₀⟩ := exists_max_image univ Z ⟨p, mem_univ p⟩
  have hin : ∑ y, M.prob p₀.1 p₀.2 y * ∑ b, μ y b * Z (y, b) ≤ Z p₀ :=
    avgS_le (hM.1 _ _) (hM.2 _ _) fun y => avg_le (hμ0 y) (hμ1 y) fun b =>
      hp₀ _ (mem_univ _)
  have h1 := h p₀
  have h2 : Z p₀ * (1 - l) ≤ c := by nlinarith [mul_le_mul_of_nonneg_left hin hl0]
  rw [le_div_iff₀ (by linarith)]
  exact (mul_le_mul_of_nonneg_right (hp₀ p (mem_univ p)) (by linarith)).trans h2

-- The difference of two optimality backups.
private lemma qBellman_sub (γ : ℝ) (Q Q' : S × A → ℝ) (p : S × A) :
    qBellman M γ Q p - qBellman M γ Q' p =
      γ * ∑ y, M.prob p.1 p.2 y * (qMax Q y - qMax Q' y) := by
  change qValue M γ (qMax Q) p.1 p.2 - qValue M γ (qMax Q') p.1 p.2 = _
  simp only [qValue, mul_sub, sum_sub_distrib]
  ring

-- Monotonicity of the optimality backup with a constant shift.
private lemma qBellman_le_add (hM : M.Stochastic) {γ : ℝ} (hγ : 0 ≤ γ) {Q Q' : S × A → ℝ}
    {c : ℝ} (h : ∀ p, Q p ≤ Q' p + c) (p : S × A) :
    qBellman M γ Q p ≤ qBellman M γ Q' p + γ * c := by
  have h1 := qBellman_mono hM hγ (show Q ≤ fun p => Q' p + c from h) p
  rwa [qBellman_add_const hM] at h1

-- A greedy action exists, and the greedy actions attain `qMax`.
omit [Fintype S] in
private lemma exists_greedy (Q : S × A → ℝ) (y : S) : ∃ b, Q (y, b) = qMax Q y := by
  obtain ⟨b, -, hb⟩ := exists_max_image univ (fun b => Q (y, b)) univ_nonempty
  exact ⟨b, le_antisymm (le_sup' (fun b => Q (y, b)) (mem_univ b))
    (sup'_le _ _ fun b' _ => hb b' (mem_univ b'))⟩

-- The mass that `μ` puts on the greedy actions of `Q` at `y`.
private noncomputable def gmass (Q : S × A → ℝ) (μ : S → A → ℝ) (y : S) : ℝ :=
  ∑ b ∈ univ.filter (fun b => Q (y, b) = qMax Q y), μ y b

-- The greedy mass is at most one.
omit [Fintype S] in
private lemma gmass_le_one {Q : S × A → ℝ} {μ : S → A → ℝ} (hμ0 : ∀ y b, 0 ≤ μ y b)
    (hμ1 : ∀ y, ∑ b, μ y b = 1) (y : S) : gmass Q μ y ≤ 1 := by
  rw [← hμ1 y]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun b _ _ => hμ0 y b

-- Splitting an average into the greedy actions and the others.
omit [Fintype S] in
private lemma avg_split {Q : S × A → ℝ} {μ : S → A → ℝ} (hμ0 : ∀ y b, 0 ≤ μ y b)
    (hμ1 : ∀ y, ∑ b, μ y b = 1) (y : S) {f : A → ℝ} {F₁ F₂ : ℝ}
    (h₁ : ∀ b, Q (y, b) = qMax Q y → f b ≤ F₁) (h₂ : ∀ b, f b ≤ F₂) :
    ∑ b, μ y b * f b ≤ gmass Q μ y * F₁ + (1 - gmass Q μ y) * F₂ := by
  classical
  have hsplit := sum_filter_add_sum_filter_not univ (fun b => Q (y, b) = qMax Q y)
    (fun b => μ y b * f b)
  have hsplit1 := sum_filter_add_sum_filter_not univ (fun b => Q (y, b) = qMax Q y)
    (fun b => μ y b)
  rw [hμ1] at hsplit1
  have hG : ∑ b ∈ univ.filter (fun b => Q (y, b) = qMax Q y), μ y b * f b ≤
      gmass Q μ y * F₁ := by
    rw [gmass, sum_mul]
    exact sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (h₁ b (mem_filter.1 hb).2) (hμ0 y b)
  have hN : ∑ b ∈ univ.filter (fun b => ¬ Q (y, b) = qMax Q y), μ y b * f b ≤
      (∑ b ∈ univ.filter (fun b => ¬ Q (y, b) = qMax Q y), μ y b) * F₂ := by
    rw [sum_mul]
    exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h₂ b) (hμ0 y b)
  rw [← hsplit]
  have : 1 - gmass Q μ y = ∑ b ∈ univ.filter (fun b => ¬ Q (y, b) = qMax Q y), μ y b := by
    rw [gmass]; linarith
  rw [this]
  exact add_le_add hG hN

-- One step of the recursion: bounds for the next iterate, with `l = λγ`,
-- `β = γ (1 - λ + λ δ)`, `A = a / (1 - l)` and `U = (β u + l δ e) / (1 - l)`.
private lemma one_step (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) {lam δ : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hδ0 : 0 ≤ δ) (hl1 : lam * γ < 1)
    {Q Qs D : S × A → ℝ} (hQs : qBellman M γ Qs = Qs) {μ : S → A → ℝ}
    (hμ0 : ∀ y b, 0 ≤ μ y b) (hμ1 : ∀ y, ∑ b, μ y b = 1) (hg : ∀ y, 1 - δ ≤ gmass Q μ y)
    (hD : ∀ p, D p = qBellman M γ Q p - Q p +
      lam * γ * ∑ y, M.prob p.1 p.2 y * ∑ b, μ y b * D (y, b))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {a u e : ℝ} (ha0 : 0 ≤ a) (hu0 : 0 ≤ u) (he0 : 0 ≤ e)
    (ha : ∀ p, Q p - qBellman M γ Q p ≤ a) (hu : ∀ p, Q p - Qs p ≤ u)
    (he : ∀ p, Qs p - Q p ≤ e) :
    (∀ p, (Q p + α * D p) - qBellman M γ (fun q => Q q + α * D q) p ≤
      (1 - α) * a + α * (γ * (1 - lam + lam * δ) * (a / (1 - lam * γ)) +
        lam * γ * δ * ((γ * (1 - lam + lam * δ) * u + lam * γ * δ * e) / (1 - lam * γ) + e))) ∧
    (∀ p, (Q p + α * D p) - Qs p ≤
      (1 - α) * u + α * ((γ * (1 - lam + lam * δ) * u + lam * γ * δ * e) / (1 - lam * γ))) ∧
    (∀ p, Qs p - (Q p + α * D p) ≤
      (1 - α) * e + α * (γ * e + lam * γ * (a / (1 - lam * γ)))) := by
  set l := lam * γ with hl
  set β := γ * (1 - lam + lam * δ) with hβ
  set A' := a / (1 - l) with hA'
  set U := (β * u + l * δ * e) / (1 - l) with hU
  have hl0 : 0 ≤ l := mul_nonneg hlam0 hγ0
  have h1l : 0 < 1 - l := by linarith
  have hβ0 : 0 ≤ β := mul_nonneg hγ0 (by nlinarith)
  have hA'0 : 0 ≤ A' := div_nonneg ha0 h1l.le
  have hU0 : 0 ≤ U := div_nonneg (by positivity) h1l.le
  have hcoef : ∀ y, 0 ≤ 1 - lam * gmass Q μ y := fun y => by
    nlinarith [gmass_le_one (Q := Q) hμ0 hμ1 y]
  have hcoef2 : ∀ y, γ * (1 - lam * gmass Q μ y) ≤ β := fun y => by
    rw [hβ]; exact mul_le_mul_of_nonneg_left (by nlinarith [hg y]) hγ0
  have hcoef3 : ∀ y, 1 - gmass Q μ y ≤ δ := fun y => by linarith [hg y]
  -- (i) the lower bound `D ≥ -A`.
  have hDlow : ∀ p, -A' ≤ D p := by
    intro p
    have h := le_div_of_resolvent hM hμ0 hμ1 hl0 (by linarith) (Z := fun q => -D q) (c := a)
      (fun q => by
        have hS : ∑ y, M.prob q.1 q.2 y * ∑ b, μ y b * -D (y, b) =
            -∑ y, M.prob q.1 q.2 y * ∑ b, μ y b * D (y, b) := by
          simp only [mul_neg, sum_neg_distrib]
        change -D q ≤ a + l * ∑ y, M.prob q.1 q.2 y * ∑ b, μ y b * -D (y, b)
        rw [hS]
        linarith [hD q, ha q]) p
    linarith
  -- (ii) the upper bound `X - Q* ≤ U` for the full step `X = Q + D`.
  have hbr : ∀ y, γ * (qMax Q y - qMax Qs y) + l * ∑ b, μ y b * (Qs (y, b) - Q (y, b)) ≤
      β * u + l * δ * e := by
    intro y
    obtain ⟨b₀, hb₀⟩ := exists_greedy Q y
    have hK : qMax Q y - qMax Qs y ≤ u := by
      have h1 := hu (y, b₀)
      have h2 : Qs (y, b₀) ≤ qMax Qs y := le_sup' (fun b => Qs (y, b)) (mem_univ b₀)
      linarith
    have hsum := avg_split (Q := Q) hμ0 hμ1 y (f := fun b => Qs (y, b) - Q (y, b))
      (F₁ := -(qMax Q y - qMax Qs y)) (F₂ := e) (fun b hb => by
        have h2 : Qs (y, b) ≤ qMax Qs y := le_sup' (fun b => Qs (y, b)) (mem_univ b)
        linarith) (fun b => he (y, b))
    have h2 : γ * (1 - lam * gmass Q μ y) * (qMax Q y - qMax Qs y) ≤ β * u :=
      (mul_le_mul_of_nonneg_left hK (mul_nonneg hγ0 (hcoef y))).trans
        (mul_le_mul_of_nonneg_right (hcoef2 y) hu0)
    have h3 : l * (1 - gmass Q μ y) * e ≤ l * δ * e :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hcoef3 y) hl0) he0
    calc γ * (qMax Q y - qMax Qs y) + l * ∑ b, μ y b * (Qs (y, b) - Q (y, b))
        ≤ γ * (qMax Q y - qMax Qs y) +
            l * (gmass Q μ y * -(qMax Q y - qMax Qs y) + (1 - gmass Q μ y) * e) := by
          gcongr
      _ = γ * (1 - lam * gmass Q μ y) * (qMax Q y - qMax Qs y) +
            l * (1 - gmass Q μ y) * e := by rw [hl]; ring
      _ ≤ β * u + l * δ * e := add_le_add h2 h3
  have hZ : ∀ p, Q p + D p - Qs p ≤ U := by
    intro p
    refine le_div_of_resolvent hM hμ0 hμ1 hl0 (by linarith)
      (Z := fun q => Q q + D q - Qs q) (c := β * u + l * δ * e) (fun q => ?_) p
    have hsplit : ∑ y, M.prob q.1 q.2 y * ∑ b, μ y b * D (y, b) =
        ∑ y, M.prob q.1 q.2 y * ∑ b, μ y b * (Q (y, b) + D (y, b) - Qs (y, b)) +
          ∑ y, M.prob q.1 q.2 y * ∑ b, μ y b * (Qs (y, b) - Q (y, b)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      rw [← mul_add, ← sum_add_distrib]
      congr 1
      exact sum_congr rfl fun b _ => by ring
    have h1 := qBellman_sub (M := M) γ Q Qs q
    rw [hQs] at h1
    have key : ∑ y, M.prob q.1 q.2 y * (γ * (qMax Q y - qMax Qs y) +
        l * ∑ b, μ y b * (Qs (y, b) - Q (y, b))) ≤ β * u + l * δ * e :=
      avgS_le (hM.1 _ _) (hM.2 _ _) hbr
    have e1 : ∑ y, M.prob q.1 q.2 y * (γ * (qMax Q y - qMax Qs y) +
        l * ∑ b, μ y b * (Qs (y, b) - Q (y, b))) =
        γ * ∑ y, M.prob q.1 q.2 y * (qMax Q y - qMax Qs y) +
          l * ∑ y, M.prob q.1 q.2 y * ∑ b, μ y b * (Qs (y, b) - Q (y, b)) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun y _ => by ring
    have hDq := hD q
    rw [hsplit, mul_add] at hDq
    linarith
  -- (iii) the upper bound `D ≤ U + e`.
  have hDup : ∀ p, D p ≤ U + e := fun p => by linarith [hZ p, he p]
  -- (iv) the lower bound `X - Q* ≥ -(γ e + l A)`.
  have hEX : ∀ p, Qs p - Q p - D p ≤ γ * e + l * A' := by
    intro p
    have h1 := qBellman_le_add hM hγ0 (Q := Qs) (Q' := Q) (c := e)
      (fun q => by linarith [he q]) p
    rw [hQs] at h1
    have h2 : -A' ≤ ∑ y, M.prob p.1 p.2 y * ∑ b, μ y b * D (y, b) := by
      have h3 := avgS_le (hM.1 p.1 p.2) (hM.2 p.1 p.2) (c := A')
        (f := fun y => -∑ b, μ y b * D (y, b)) (fun y => by
          have h4 := avg_le (hμ0 y) (hμ1 y) (c := A') (f := fun b => -D (y, b))
            (fun b => by linarith [hDlow (y, b)])
          simp only [mul_neg, sum_neg_distrib] at h4 ⊢
          exact h4)
      simp only [mul_neg, sum_neg_distrib] at h3
      linarith
    have h5 := mul_le_mul_of_nonneg_left h2 hl0
    linarith [hD p]
  refine ⟨fun p => ?_, fun p => ?_, fun p => ?_⟩
  · -- (v) the Bellman residual of `Q' = Q + α D`.
    set Q' : S × A → ℝ := fun q => Q q + α * D q with hQ'
    have hy : ∀ y, γ * (qMax Q y - qMax Q' y) + l * (α * ∑ b, μ y b * D (y, b)) ≤
        α * (β * A' + l * δ * (U + e)) := by
      intro y
      have hv' : ∀ b, Q (y, b) = qMax Q y → qMax Q y + α * D (y, b) ≤ qMax Q' y := by
        intro b hb
        have h1 : Q' (y, b) ≤ qMax Q' y := le_sup' (fun b => Q' (y, b)) (mem_univ b)
        simp only [hQ'] at h1
        rw [hb] at h1
        exact h1
      obtain ⟨b₀, hb₀⟩ := exists_greedy Q y
      have hlow : -(α * A') ≤ qMax Q' y - qMax Q y := by
        have h1 := hv' b₀ hb₀
        have h2 := mul_le_mul_of_nonneg_left (hDlow (y, b₀)) hα0
        linarith
      have hsum := avg_split (Q := Q) hμ0 hμ1 y (f := fun b => α * D (y, b))
        (F₁ := qMax Q' y - qMax Q y) (F₂ := α * (U + e))
        (fun b hb => by have h1 := hv' b hb; linarith)
        (fun b => mul_le_mul_of_nonneg_left (hDup (y, b)) hα0)
      have hαsum : α * ∑ b, μ y b * D (y, b) = ∑ b, μ y b * (α * D (y, b)) := by
        rw [mul_sum]
        exact sum_congr rfl fun b _ => by ring
      rw [hαsum]
      have hUe : 0 ≤ α * (U + e) := mul_nonneg hα0 (by linarith)
      calc γ * (qMax Q y - qMax Q' y) + l * ∑ b, μ y b * (α * D (y, b))
          ≤ γ * (qMax Q y - qMax Q' y) + l * (gmass Q μ y * (qMax Q' y - qMax Q y) +
              (1 - gmass Q μ y) * (α * (U + e))) := by gcongr
        _ = γ * (1 - lam * gmass Q μ y) * (-(qMax Q' y - qMax Q y)) +
              l * (1 - gmass Q μ y) * (α * (U + e)) := by rw [hl]; ring
        _ ≤ γ * (1 - lam * gmass Q μ y) * (α * A') + l * δ * (α * (U + e)) :=
            add_le_add (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hγ0 (hcoef y)))
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hcoef3 y) hl0) hUe)
        _ ≤ β * (α * A') + l * δ * (α * (U + e)) := by
            exact add_le_add_left (mul_le_mul_of_nonneg_right (hcoef2 y)
              (mul_nonneg hα0 hA'0)) _
        _ = α * (β * A' + l * δ * (U + e)) := by ring
    have hsumP := avgS_le (hM.1 p.1 p.2) (hM.2 p.1 p.2) hy
    have h1 := qBellman_sub (M := M) γ Q Q' p
    have e1 : ∑ y, M.prob p.1 p.2 y * (γ * (qMax Q y - qMax Q' y) +
        l * (α * ∑ b, μ y b * D (y, b))) =
        γ * ∑ y, M.prob p.1 p.2 y * (qMax Q y - qMax Q' y) +
          l * α * ∑ y, M.prob p.1 p.2 y * ∑ b, μ y b * D (y, b) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun y _ => by ring
    have hαD : α * D p = α * (qBellman M γ Q p - Q p) +
        α * (l * ∑ y, M.prob p.1 p.2 y * ∑ b, μ y b * D (y, b)) := by
      rw [hD p]; ring
    have h2 := mul_le_mul_of_nonneg_left (ha p) (by linarith : (0 : ℝ) ≤ 1 - α)
    change Q p + α * D p - qBellman M γ Q' p ≤ (1 - α) * a + α * (β * A' + l * δ * (U + e))
    nlinarith
  · have h1 := mul_le_mul_of_nonneg_left (hu p) (by linarith : (0 : ℝ) ≤ 1 - α)
    have h2 := mul_le_mul_of_nonneg_left (hZ p) hα0
    change Q p + α * D p - Qs p ≤ (1 - α) * u + α * U
    nlinarith
  · have h1 := mul_le_mul_of_nonneg_left (he p) (by linarith : (0 : ℝ) ≤ 1 - α)
    have h2 := mul_le_mul_of_nonneg_left (hEX p) hα0
    change Qs p - (Q p + α * D p) ≤ (1 - α) * e + α * (γ * e + l * A')
    nlinarith

-- The weighted error contracts by `1 - α (1 - ρ)`: the three column inequalities of the proof,
-- each an identity with a nonnegative remainder.
private lemma W_step {γ lam δ α a u e : ℝ} (hγ0 : 0 ≤ γ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hδ0 : 0 ≤ δ) (hl1 : lam * γ < 1) (hρ : γ * (1 + lam * (δ + √δ)) ≤ 1) (hα0 : 0 ≤ α)
    (ha0 : 0 ≤ a) (hu0 : 0 ≤ u) (he0 : 0 ≤ e) :
    ((1 - α) * a + α * (γ * (1 - lam + lam * δ) * (a / (1 - lam * γ)) +
        lam * γ * δ * ((γ * (1 - lam + lam * δ) * u + lam * γ * δ * e) / (1 - lam * γ) + e))) +
      √δ * (γ * (1 - lam + lam * δ) * ((1 - α) * u +
          α * ((γ * (1 - lam + lam * δ) * u + lam * γ * δ * e) / (1 - lam * γ))) +
        ((1 - α) * e + α * (γ * e + lam * γ * (a / (1 - lam * γ))))) ≤
    (1 - α * (1 - γ * (1 + lam * (δ + √δ)))) * (a + √δ * (γ * (1 - lam + lam * δ) * u + e)) := by
  set t := √δ with ht
  have ht0 : 0 ≤ t := Real.sqrt_nonneg δ
  have hδ : δ = t ^ 2 := (Real.sq_sqrt hδ0).symm
  set ρ := γ * (1 + lam * (δ + t)) with hρdef
  set β := γ * (1 - lam + lam * δ) with hβ
  have hβ0 : 0 ≤ β := mul_nonneg hγ0 (by nlinarith)
  have h1l : 0 < 1 - lam * γ := by linarith
  set W := a + t * (β * u + e) with hW
  set F := β * (a / (1 - lam * γ)) +
    lam * γ * δ * ((β * u + lam * γ * δ * e) / (1 - lam * γ) + e) +
    t * (β * ((β * u + lam * γ * δ * e) / (1 - lam * γ)) + (γ * e + lam * γ * (a / (1 - lam * γ))))
    with hF
  have key : (1 - lam * γ) * (ρ * W - F) = γ * lam * (1 - ρ) * a +
      β * t * γ * lam * (1 - ρ) * u + lam * γ * t ^ 3 * (1 - ρ) * e := by
    rw [hW, hF, hρdef, hβ, hδ]
    field_simp
    ring
  have hrem : 0 ≤ γ * lam * (1 - ρ) * a + β * t * γ * lam * (1 - ρ) * u +
      lam * γ * t ^ 3 * (1 - ρ) * e := by
    have h1ρ : 0 ≤ 1 - ρ := by linarith
    positivity
  have hFW : F ≤ ρ * W := by
    have := key ▸ hrem
    nlinarith
  calc _ = (1 - α) * W + α * F := by rw [hW, hF]; ring
    _ ≤ (1 - α) * W + α * (ρ * W) := by gcongr
    _ = (1 - α * (1 - ρ)) * W := by ring

-- The distance to the optimal action value is controlled by the error bounds.
private lemma dist_le_of_bounds (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {Q Qs : S × A → ℝ} (hQs : qBellman M γ Qs = Qs) {a e c W : ℝ} (ha0 : 0 ≤ a)
    (ha : ∀ p, Q p - qBellman M γ Q p ≤ a) (he : ∀ p, Qs p - Q p ≤ e) (hc : 0 < c)
    (hc1 : c ≤ 1 - γ) (hW1 : a ≤ W) (hW2 : c * e ≤ W) : dist Q Qs ≤ W / c := by
  have hup : ∀ p, Q p - Qs p ≤ a / (1 - γ) := by
    intro p
    obtain ⟨p₀, -, hp₀⟩ := exists_max_image univ (fun q => Q q - Qs q) ⟨p, mem_univ p⟩
    have hp := hp₀ p (mem_univ p)
    by_cases hz : Q p₀ - Qs p₀ ≤ 0
    · exact hp.trans (hz.trans (div_nonneg ha0 (by linarith)))
    · have h1 := qBellman_le_add hM hγ0 (Q := Q) (Q' := Qs) (c := Q p₀ - Qs p₀)
        (fun q => by linarith [hp₀ q (mem_univ q)]) p₀
      rw [hQs] at h1
      have h2 := ha p₀
      rw [le_div_iff₀ (by linarith)]
      nlinarith
  have hW0 : 0 ≤ W := ha0.trans hW1
  refine (dist_pi_le_iff (div_nonneg hW0 hc.le)).2 fun p => ?_
  rw [Real.dist_eq, abs_le]
  constructor
  · have h1 : e ≤ W / c := by rw [le_div_iff₀ hc]; linarith
    linarith [he p]
  · have h1 : a / (1 - γ) ≤ W / c :=
      (div_le_div_of_nonneg_right hW1 (by linarith)).trans
        (div_le_div_of_nonneg_left hW0 hc hc1)
    linarith [hup p]

/-- **A sufficient condition for convergence of the expected Q*(λ) updates with near-greedy
behavior.** Let $M$ be a Markov decision process with a finite set of states $S$, a finite nonempty
set of actions $A$, real rewards $r(s, b)$ and transition probabilities $P(y \mid s, b)$ that are
nonnegative and sum to $1$ over $y$. Let $0 \le \gamma < 1$, $0 \le \lambda \le 1$ and $\delta \ge
0$, let $\rho = \gamma(1 + \lambda(\delta + \sqrt\delta))$ with $\rho \le 1$, and let $\beta =
\gamma(1 - \lambda + \lambda\delta)$. Let $T$ be the optimality operator, $(TQ)(s, b) = r(s, b) +
\gamma \sum_y P(y \mid s, b) \max_{b'} Q(y, b')$, and $Q^*$ its fixed point. For every $k \ge 0$ let
$\mu_k(\cdot \mid y)$ be a probability vector on $A$ for every state $y$ that puts mass at least
$1 - \delta$ on the actions $b$ with $Q_k(y, b) = \max_{b'} Q_k(y, b')$, let $0 \le \alpha_k \le 1$
(the same step for all pairs), let $D_k$ satisfy $$D_k(s, b) = (TQ_k)(s, b) - Q_k(s, b) +
\lambda\gamma \sum_y P(y \mid s, b) \sum_{b'} \mu_k(b' \mid y)\, D_k(y, b')$$ for every pair $(s,
b)$, and let $Q_{k+1} = Q_k + \alpha_k D_k$. Say that numbers $a, u, e \ge 0$ bound $Q$ if $Q - TQ
\le a$, $Q - Q^* \le u$ and $Q^* - Q \le e$ at every pair, and put $W(a, u, e) = a +
\sqrt\delta\,(\beta u + e)$. Then:

1. if $a, u, e$ bound $Q_k$, then some $a', u', e' \ge 0$ bound $Q_{k+1}$ with
   $W(a', u', e') \le (1 - \alpha_k(1 - \rho))\, W(a, u, e)$;
2. if $\delta > 0$ and $a, u, e$ bound $Q_0$, then for every $k$,
   $\|Q_k - Q^*\| \le \prod_{j < k}(1 - \alpha_j(1 - \rho))\, W(a, u, e) / \min(1 - \gamma,
   \sqrt\delta)$, where $\|\cdot\|$ is the maximum norm over the pairs ($0$ when there are no
   states);
3. if $\delta > 0$, $\rho < 1$ and $\sum_{j < n} \alpha_j \to \infty$, then $Q_k \to Q^*$.

Source: A. Harutyunyan, M. G. Bellemare, T. Stepleton and R. Munos, *Q(λ) with Off-Policy
Corrections* (§5, (10), p. 7; §5.2, proof of Lemma 2, p. 8): the operator and the identity $Q + D -
Q^* = (I - \lambda\gamma P^\mu)^{-1}[TQ - Q^* - \lambda\gamma P^\mu(Q - Q^*)]$ of the proof of Lemma
2, used here for the error above $Q^*$. For $\delta = 0$ the iteration is optimistic policy
iteration with TD($\lambda$); [J. N. Tsitsiklis, *On the Convergence of Optimistic Policy
Iteration*][tsitsiklis2002optimistic] proves its convergence, with noise and with step sizes such
that $\sum_k \alpha_k = \infty$ and $\sum_k \alpha_k^2 < \infty$, for state values (§3, Proposition
1, p. 63, for $\lambda = 1$; §4, Proposition 3, p. 68, for $\lambda < 1$) and for action values with
$\lambda = 1$ (§5, Proposition 5, p. 71). His bound of the Bellman residual (p. 64 and p. 69) is
extended here to behaviors that are not greedy. The source leaves open whether the iteration
converges to $Q^*$ for every $\lambda \in [0, 1]$ when the behavior is close enough to the greedy
policies (§4, p. 6; §8, p. 13); the theorem gives such a condition for the expected updates with a
common step size. Derived here: the theorem and the rest of its proof. -/
theorem qLambda_control_near_greedy (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {lam δ : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hδ0 : 0 ≤ δ)
    (hρ : γ * (1 + lam * (δ + √δ)) ≤ 1)
    {Q D : ℕ → S × A → ℝ} {μ : ℕ → S → A → ℝ} {α : ℕ → ℝ}
    (hμ0 : ∀ k y b, 0 ≤ μ k y b) (hμ1 : ∀ k y, ∑ b, μ k y b = 1)
    (hg : ∀ k y, 1 - δ ≤ ∑ b ∈ univ.filter (fun b => Q k (y, b) = qMax (Q k) y), μ k y b)
    (hα0 : ∀ k, 0 ≤ α k) (hα1 : ∀ k, α k ≤ 1)
    (hD : ∀ k p, D k p = qBellman M γ (Q k) p - Q k p +
      lam * γ * ∑ y, M.prob p.1 p.2 y * ∑ b, μ k y b * D k (y, b))
    (hQ : ∀ k p, Q (k + 1) p = Q k p + α k * D k p) :
    (∀ k a u e, 0 ≤ a → 0 ≤ u → 0 ≤ e →
      (∀ p, Q k p - qBellman M γ (Q k) p ≤ a) →
      (∀ p, Q k p - optimalQ M γ hM hγ0 hγ1 p ≤ u) →
      (∀ p, optimalQ M γ hM hγ0 hγ1 p - Q k p ≤ e) →
      ∃ a' u' e', 0 ≤ a' ∧ 0 ≤ u' ∧ 0 ≤ e' ∧
        (∀ p, Q (k + 1) p - qBellman M γ (Q (k + 1)) p ≤ a') ∧
        (∀ p, Q (k + 1) p - optimalQ M γ hM hγ0 hγ1 p ≤ u') ∧
        (∀ p, optimalQ M γ hM hγ0 hγ1 p - Q (k + 1) p ≤ e') ∧
        a' + √δ * (γ * (1 - lam + lam * δ) * u' + e') ≤
          (1 - α k * (1 - γ * (1 + lam * (δ + √δ)))) *
            (a + √δ * (γ * (1 - lam + lam * δ) * u + e))) ∧
    (0 < δ → ∀ a u e, 0 ≤ a → 0 ≤ u → 0 ≤ e →
      (∀ p, Q 0 p - qBellman M γ (Q 0) p ≤ a) →
      (∀ p, Q 0 p - optimalQ M γ hM hγ0 hγ1 p ≤ u) →
      (∀ p, optimalQ M γ hM hγ0 hγ1 p - Q 0 p ≤ e) →
      ∀ k, dist (Q k) (optimalQ M γ hM hγ0 hγ1) ≤
        (∏ j ∈ range k, (1 - α j * (1 - γ * (1 + lam * (δ + √δ))))) *
          (a + √δ * (γ * (1 - lam + lam * δ) * u + e)) / min (1 - γ) √δ) ∧
    (0 < δ → γ * (1 + lam * (δ + √δ)) < 1 →
      Filter.Tendsto (fun n => ∑ j ∈ range n, α j) Filter.atTop Filter.atTop →
      Filter.Tendsto Q Filter.atTop (nhds (optimalQ M γ hM hγ0 hγ1))) := by
  set Qs := optimalQ M γ hM hγ0 hγ1 with hQsdef
  have hQs : qBellman M γ Qs = Qs := qBellman_optimalQ hM hγ0 hγ1
  have hl1 : lam * γ < 1 := by nlinarith
  have h1l : 0 < 1 - lam * γ := by linarith
  have hβ0 : 0 ≤ γ * (1 - lam + lam * δ) := mul_nonneg hγ0 (by nlinarith)
  set ρ := γ * (1 + lam * (δ + √δ)) with hρdef
  have hρ0 : 0 ≤ ρ := mul_nonneg hγ0 (by positivity)
  -- One step.
  have step : ∀ k a u e, 0 ≤ a → 0 ≤ u → 0 ≤ e →
      (∀ p, Q k p - qBellman M γ (Q k) p ≤ a) → (∀ p, Q k p - Qs p ≤ u) →
      (∀ p, Qs p - Q k p ≤ e) →
      ∃ a' u' e', 0 ≤ a' ∧ 0 ≤ u' ∧ 0 ≤ e' ∧
        (∀ p, Q (k + 1) p - qBellman M γ (Q (k + 1)) p ≤ a') ∧
        (∀ p, Q (k + 1) p - Qs p ≤ u') ∧ (∀ p, Qs p - Q (k + 1) p ≤ e') ∧
        a' + √δ * (γ * (1 - lam + lam * δ) * u' + e') ≤
          (1 - α k * (1 - ρ)) * (a + √δ * (γ * (1 - lam + lam * δ) * u + e)) := by
    intro k a u e ha0 hu0 he0 ha hu he
    have hQk : Q (k + 1) = fun q => Q k q + α k * D k q := funext (hQ k)
    obtain ⟨hA, hU, hE⟩ := one_step hM hγ0 hlam0 hlam1 hδ0 hl1 hQs (hμ0 k) (hμ1 k) (hg k)
      (hD k) (hα0 k) (hα1 k) ha0 hu0 he0 ha hu he
    have h1α : 0 ≤ 1 - α k := by linarith [hα1 k]
    have hAq : 0 ≤ a / (1 - lam * γ) := div_nonneg ha0 h1l.le
    have hUq : 0 ≤ (γ * (1 - lam + lam * δ) * u + lam * γ * δ * e) / (1 - lam * γ) :=
      div_nonneg (add_nonneg (mul_nonneg hβ0 hu0)
        (mul_nonneg (mul_nonneg (mul_nonneg hlam0 hγ0) hδ0) he0)) h1l.le
    refine ⟨_, _, _, ?_, ?_, ?_, fun p => hQk ▸ hA p, fun p => hQk ▸ hU p,
      fun p => hQk ▸ hE p, W_step hγ0 hlam0 hlam1 hδ0 hl1 hρ (hα0 k) ha0 hu0 he0⟩
    · exact add_nonneg (mul_nonneg h1α ha0) (mul_nonneg (hα0 k) (add_nonneg
        (mul_nonneg hβ0 hAq) (mul_nonneg (mul_nonneg (mul_nonneg hlam0 hγ0) hδ0)
          (add_nonneg hUq he0))))
    · exact add_nonneg (mul_nonneg h1α hu0) (mul_nonneg (hα0 k) hUq)
    · exact add_nonneg (mul_nonneg h1α he0) (mul_nonneg (hα0 k) (add_nonneg
        (mul_nonneg hγ0 he0) (mul_nonneg (mul_nonneg hlam0 hγ0) hAq)))
  -- Iterating.
  have hf0 : ∀ j, 0 ≤ 1 - α j * (1 - ρ) := fun j => by nlinarith [hα0 j, hα1 j]
  have iter : 0 < δ → ∀ a u e, 0 ≤ a → 0 ≤ u → 0 ≤ e →
      (∀ p, Q 0 p - qBellman M γ (Q 0) p ≤ a) → (∀ p, Q 0 p - Qs p ≤ u) →
      (∀ p, Qs p - Q 0 p ≤ e) →
      ∀ k, dist (Q k) Qs ≤ (∏ j ∈ range k, (1 - α j * (1 - ρ))) *
        (a + √δ * (γ * (1 - lam + lam * δ) * u + e)) / min (1 - γ) √δ := by
    intro hδ a u e ha0 hu0 he0 ha hu he k
    have hk : ∃ a' u' e', 0 ≤ a' ∧ 0 ≤ u' ∧ 0 ≤ e' ∧
        (∀ p, Q k p - qBellman M γ (Q k) p ≤ a') ∧ (∀ p, Q k p - Qs p ≤ u') ∧
        (∀ p, Qs p - Q k p ≤ e') ∧
        a' + √δ * (γ * (1 - lam + lam * δ) * u' + e') ≤
          (∏ j ∈ range k, (1 - α j * (1 - ρ))) *
            (a + √δ * (γ * (1 - lam + lam * δ) * u + e)) := by
      induction k with
      | zero => exact ⟨a, u, e, ha0, hu0, he0, ha, hu, he, by simp⟩
      | succ k ih =>
        obtain ⟨a₁, u₁, e₁, ha₁, hu₁, he₁, hA₁, hU₁, hE₁, hW₁⟩ := ih
        obtain ⟨a₂, u₂, e₂, ha₂, hu₂, he₂, hA₂, hU₂, hE₂, hW₂⟩ :=
          step k a₁ u₁ e₁ ha₁ hu₁ he₁ hA₁ hU₁ hE₁
        refine ⟨a₂, u₂, e₂, ha₂, hu₂, he₂, hA₂, hU₂, hE₂, hW₂.trans ?_⟩
        calc (1 - α k * (1 - ρ)) * (a₁ + √δ * (γ * (1 - lam + lam * δ) * u₁ + e₁))
            ≤ (1 - α k * (1 - ρ)) * ((∏ j ∈ range k, (1 - α j * (1 - ρ))) *
              (a + √δ * (γ * (1 - lam + lam * δ) * u + e))) :=
              mul_le_mul_of_nonneg_left hW₁ (hf0 k)
          _ = _ := by rw [prod_range_succ]; ring
    obtain ⟨a', u', e', ha', hu', he', hA', -, hE', hW'⟩ := hk
    have hsq : 0 < √δ := Real.sqrt_pos.2 hδ
    have hc : 0 < min (1 - γ) √δ := lt_min (by linarith) hsq
    have hW0 : 0 ≤ √δ * (γ * (1 - lam + lam * δ) * u' + e') :=
      mul_nonneg hsq.le (add_nonneg (mul_nonneg hβ0 hu') he')
    refine (dist_le_of_bounds hM hγ0 hγ1 hQs ha' hA' hE' hc (min_le_left _ _)
      (W := a' + √δ * (γ * (1 - lam + lam * δ) * u' + e')) (by linarith) ?_).trans
      (div_le_div_of_nonneg_right hW' hc.le)
    have h1 : min (1 - γ) √δ * e' ≤ √δ * e' := mul_le_mul_of_nonneg_right (min_le_right _ _) he'
    have h2 : 0 ≤ √δ * (γ * (1 - lam + lam * δ) * u') := mul_nonneg hsq.le (mul_nonneg hβ0 hu')
    nlinarith
  refine ⟨step, iter, fun hδ hρ1 hα => ?_⟩
  -- Bounds for the start.
  have hbd : ∀ f : S × A → ℝ, ∃ c, 0 ≤ c ∧ ∀ p, f p ≤ c := fun f =>
    ⟨∑ p, |f p|, sum_nonneg fun p _ => abs_nonneg _, fun p =>
      (le_abs_self _).trans (single_le_sum (f := fun p => |f p|) (fun p _ => abs_nonneg _)
        (mem_univ p))⟩
  obtain ⟨a, ha0, ha⟩ := hbd fun p => Q 0 p - qBellman M γ (Q 0) p
  obtain ⟨u, hu0, hu⟩ := hbd fun p => Q 0 p - Qs p
  obtain ⟨e, he0, he⟩ := hbd fun p => Qs p - Q 0 p
  have hb := iter hδ a u e ha0 hu0 he0 ha hu he
  set W₀ := a + √δ * (γ * (1 - lam + lam * δ) * u + e)
  have hW₀ : 0 ≤ W₀ := add_nonneg ha0 (mul_nonneg (Real.sqrt_nonneg δ)
    (add_nonneg (mul_nonneg hβ0 hu0) he0))
  have hc : 0 < min (1 - γ) √δ := lt_min (by linarith) (Real.sqrt_pos.2 hδ)
  -- The products tend to zero.
  have hprod : ∀ k, ∏ j ∈ range k, (1 - α j * (1 - ρ)) ≤
      Real.exp (-((1 - ρ) * ∑ j ∈ range k, α j)) := by
    intro k
    calc ∏ j ∈ range k, (1 - α j * (1 - ρ)) ≤ ∏ j ∈ range k, Real.exp (-(α j * (1 - ρ))) :=
          Finset.prod_le_prod₀ (fun j _ => hf0 j) (fun j _ => by
            have := Real.add_one_le_exp (-(α j * (1 - ρ)))
            linarith)
      _ = Real.exp (-((1 - ρ) * ∑ j ∈ range k, α j)) := by
          rw [← Real.exp_sum]
          congr 1
          rw [mul_sum, ← sum_neg_distrib]
          exact sum_congr rfl fun j _ => by ring
  have hlim : Filter.Tendsto (fun k => Real.exp (-((1 - ρ) * ∑ j ∈ range k, α j)) * W₀ /
      min (1 - γ) √δ) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun k => (1 - ρ) * ∑ j ∈ range k, α j) Filter.atTop
        Filter.atTop := hα.const_mul_atTop (by linarith)
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1)
    simpa using (h2.mul_const W₀).div_const (min (1 - γ) √δ)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun k => dist_nonneg) (fun k => ?_) hlim)
  exact (hb k).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hprod k) hW₀) hc.le)

-- The maximum over two actions.
private lemma qMax_bool (Q : Bool × Bool → ℝ) (y : Bool) :
    qMax Q y = max (Q (y, true)) (Q (y, false)) :=
  le_antisymm (sup'_le _ _ fun b _ => by cases b <;> simp)
    (max_le (le_sup' (fun b => Q (y, b)) (mem_univ _))
      (le_sup' (fun b => Q (y, b)) (mem_univ _)))

/-- **Without a behavior close to greedy the iteration can move away from the optimum.** Let
$0 \le \gamma < 1$ and $0 \le \lambda \le 1$. There are a Markov decision process with two states
and two actions, rewards in $\{0, 1\}$ and transition probabilities in $\{0, 1\}$, a probability
vector $\mu(\cdot \mid y)$ on the actions for every state $y$, and a function $E$ on state–action
pairs with $|E| = 1$, with the following properties. Here $r$ and $P$ are the rewards and the
transition probabilities of the process,
$(TQ)(s, b) = r(s, b) + \gamma \sum_y P(y \mid s, b) \max_{b'} Q(y, b')$ is its optimality
operator, $Q^*$ the fixed point of $T$, $\|\cdot\|$ the maximum norm over the pairs, and $D$
solves the equation of the correction for an action value $Q$ if
$$D(s, b) = (TQ)(s, b) - Q(s, b) +
  \lambda\gamma \sum_y P(y \mid s, b) \sum_{b'} \mu(b' \mid y)\, D(y, b')$$
for every pair $(s, b)$:

1. for every $c$ with $|c| \le 1/2$, the equation for $Q = Q^* + cE$ has a solution, and every
   solution $D$ satisfies $Q + D = Q^* + \kappa c E$ with
   $\kappa = -\gamma(1 + \lambda)/(1 - \lambda\gamma)$;
2. if $2\lambda\gamma > 1 - \gamma$, then for every $c \ne 0$ with $|c| \le 1/2$, and all action
   values $Q_k$ and corrections $D_k$ with $Q_0 = Q^* + cE$, $D_k$ a solution of the equation
   for $Q_k$ and $Q_{k+1} = Q_k + D_k$, some $k$ has $\|Q_k - Q^*\| > 1/2$.

Source: derived here. The bound $\|Q + D - Q^*\| \le \gamma(1 + \lambda)/(1 - \lambda\gamma) \cdot
\|Q - Q^*\|$ for every behavior, which item 1 attains, is from A. Harutyunyan, M. G. Bellemare, T.
Stepleton and R. Munos, *Q(λ) with Off-Policy Corrections* (§5.2, Lemma 2, p. 8). -/
theorem qLambda_arbitrary_behavior {γ lam : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hlam0 : 0 ≤ lam)
    (hlam1 : lam ≤ 1) :
    ∃ (M : MDP Bool Bool ℝ) (hM : M.Stochastic) (μ : Bool → Bool → ℝ) (E : Bool × Bool → ℝ),
      (∀ s b, M.reward s b = 0 ∨ M.reward s b = 1) ∧
      (∀ s b y, M.prob s b y = 0 ∨ M.prob s b y = 1) ∧
      (∀ y b, 0 ≤ μ y b) ∧ (∀ y, ∑ b, μ y b = 1) ∧ (∀ p, |E p| = 1) ∧
      (∀ c : ℝ, |c| ≤ 1 / 2 →
        (∃ D : Bool × Bool → ℝ, ∀ p, D p =
          qBellman M γ (fun q => optimalQ M γ hM hγ0 hγ1 q + c * E q) p -
            (optimalQ M γ hM hγ0 hγ1 p + c * E p) +
            lam * γ * ∑ y, M.prob p.1 p.2 y * ∑ b, μ y b * D (y, b)) ∧
        ∀ D : Bool × Bool → ℝ, (∀ p, D p =
          qBellman M γ (fun q => optimalQ M γ hM hγ0 hγ1 q + c * E q) p -
            (optimalQ M γ hM hγ0 hγ1 p + c * E p) +
            lam * γ * ∑ y, M.prob p.1 p.2 y * ∑ b, μ y b * D (y, b)) →
          ∀ p, optimalQ M γ hM hγ0 hγ1 p + c * E p + D p =
            optimalQ M γ hM hγ0 hγ1 p - γ * (1 + lam) / (1 - lam * γ) * c * E p) ∧
      (1 - γ < 2 * lam * γ → ∀ (Q D : ℕ → Bool × Bool → ℝ) (c : ℝ), c ≠ 0 → |c| ≤ 1 / 2 →
        (∀ p, Q 0 p = optimalQ M γ hM hγ0 hγ1 p + c * E p) →
        (∀ k p, D k p = qBellman M γ (Q k) p - Q k p +
          lam * γ * ∑ y, M.prob p.1 p.2 y * ∑ b, μ y b * D k (y, b)) →
        (∀ k p, Q (k + 1) p = Q k p + D k p) →
        ∃ k, 1 / 2 < dist (Q k) (optimalQ M γ hM hγ0 hγ1)) := by
  -- The process: from each state, `true` switches to the other state with reward `1` and
  -- `false` stays with reward `0`; the behavior always stays.
  set M : MDP Bool Bool ℝ := ⟨fun _ a => if a then 1 else 0,
    fun s a y => if a then (if y = !s then 1 else 0) else (if y = s then 1 else 0)⟩ with hMdef
  have hM : M.Stochastic := ⟨fun s a y => by
    simp only [hMdef]; split_ifs <;> norm_num, fun s a => by
    cases s <;> cases a <;> simp [hMdef]⟩
  set μ : Bool → Bool → ℝ := fun _ b => if b then 0 else 1 with hμdef
  set E : Bool × Bool → ℝ := fun p => if p.1 = p.2 then 1 else -1 with hEdef
  have h1γ : 0 < 1 - γ := by linarith
  have hl1 : 0 < 1 - lam * γ := by nlinarith
  have hne : 1 - lam * γ ≠ 0 := hl1.ne'
  have hne' : 1 - γ * lam ≠ 0 := by rw [mul_comm]; exact hne
  set V := 1 / (1 - γ) with hV
  set Qs : Bool × Bool → ℝ := fun p => if p.2 then V else γ * V with hQsdef
  have hVg : V - γ * V = 1 := by rw [hV]; field_simp
  have hfix : qBellman M γ Qs = Qs := by
    funext p
    obtain ⟨s, a⟩ := p
    rw [qBellman_apply]
    have hmax : ∀ y, Finset.univ.sup' Finset.univ_nonempty (fun b => Qs (y, b)) = V := by
      intro y
      have := qMax_bool Qs y
      simp only [qMax] at this
      rw [this]
      simp only [hQsdef, ↓reduceIte, Bool.false_eq_true]
      exact max_eq_left (by nlinarith)
    simp only [hmax, ← sum_mul, (hM.2 s a), one_mul]
    cases a <;> simp [hMdef, hQsdef]
    linarith
  have hQs : optimalQ M γ hM hγ0 hγ1 = Qs := (eq_optimalQ_of_qBellman_eq hM hγ0 hγ1 hfix).symm
  -- One backup from `Q* + c E` when switching stays greedy.
  have hT : ∀ c : ℝ, |c| ≤ 1 / 2 → ∀ p, qBellman M γ (fun q => Qs q + c * E q) p -
      (Qs p + c * E p) = -(1 + γ) * c * E p := by
    intro c hc p
    obtain ⟨hc1, hc2⟩ := abs_le.1 hc
    have hmax : ∀ y, Finset.univ.sup' Finset.univ_nonempty (fun b => Qs (y, b) + c * E (y, b)) =
        V + c * E (y, true) := by
      intro y
      have := qMax_bool (fun q => Qs q + c * E q) y
      simp only [qMax] at this
      rw [this]
      cases y <;> simp only [hQsdef, hEdef, ↓reduceIte, Bool.false_eq_true] <;>
        exact max_eq_left (by norm_num; nlinarith)
    obtain ⟨s', a⟩ := p
    rw [qBellman_apply]
    simp only [hmax]
    cases s' <;> cases a <;> simp [hMdef, hQsdef, hEdef] <;> nlinarith
  have hPE : ∀ p, ∑ y, M.prob p.1 p.2 y * ∑ b, μ y b * E (y, b) = E p := by
    intro p
    obtain ⟨s', a⟩ := p
    cases s' <;> cases a <;> simp [hMdef, hμdef, hEdef]
  have hμ0 : ∀ y b, 0 ≤ μ y b := fun y b => by simp only [hμdef]; split_ifs <;> norm_num
  have hμ1 : ∀ y, ∑ b, μ y b = 1 := fun y => by simp [hμdef]
  -- The correction is a multiple of `E`.
  have hlin : ∀ (D : Bool × Bool → ℝ) (d : ℝ) (q : Bool × Bool),
      ∑ y, M.prob q.1 q.2 y * ∑ b, μ y b * (D (y, b) - d * E (y, b)) =
        ∑ y, M.prob q.1 q.2 y * ∑ b, μ y b * D (y, b) - d * E q := by
    intro D d q
    rw [← hPE q, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun b _ => by ring
  have hsol : ∀ c : ℝ, |c| ≤ 1 / 2 → ∀ D : Bool × Bool → ℝ, (∀ p, D p =
      qBellman M γ (fun q => Qs q + c * E q) p - (Qs p + c * E p) +
        lam * γ * ∑ y, M.prob p.1 p.2 y * ∑ b, μ y b * D (y, b)) →
      ∀ p, D p = -(1 + γ) * c / (1 - lam * γ) * E p := by
    intro c hc D hD p
    set d := -(1 + γ) * c / (1 - lam * γ) with hd
    have hd' : d * (1 - lam * γ) = -(1 + γ) * c := by rw [hd]; field_simp [hne]
    have hZ : ∀ q, D q - d * E q = lam * γ *
        ∑ y, M.prob q.1 q.2 y * ∑ b, μ y b * (D (y, b) - d * E (y, b)) := by
      intro q
      rw [hlin, hD q, hT c hc q]
      linear_combination (-E q) * hd'
    have h1 := le_div_of_resolvent hM hμ0 hμ1 (mul_nonneg hlam0 hγ0) (by linarith) (c := 0)
      (Z := fun q => D q - d * E q) (fun q => by rw [zero_add]; exact (hZ q).le) p
    have h2 := le_div_of_resolvent hM hμ0 hμ1 (mul_nonneg hlam0 hγ0) (by linarith) (c := 0)
      (Z := fun q => -(D q - d * E q)) (fun q => by
        rw [zero_add, hZ q]
        simp only [mul_neg, sum_neg_distrib]
        exact le_rfl) p
    simp only [zero_div] at h1 h2
    linarith
  refine ⟨M, hM, μ, E, fun s b => by simp only [hMdef]; split_ifs <;> simp,
    fun s b y => by simp only [hMdef]; split_ifs <;> simp, hμ0, hμ1,
    fun p => by simp only [hEdef]; split_ifs <;> norm_num,
    fun c hc => ⟨⟨fun p => -(1 + γ) * c / (1 - lam * γ) * E p, fun p => ?_⟩, fun D hD p => ?_⟩,
    fun hlam Q D c hc0 hc hQ0 hD hQ => ?_⟩
  · rw [hQs, hT c hc p]
    have h3 : ∑ y, M.prob p.1 p.2 y * ∑ b, μ y b * (-(1 + γ) * c / (1 - lam * γ) * E (y, b)) =
        -(1 + γ) * c / (1 - lam * γ) * E p := by
      rw [← hPE p, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [mul_sum, mul_sum, mul_sum]
      exact sum_congr rfl fun b _ => by ring
    rw [h3]
    field_simp [hne, hne']
    ring
  · rw [hQs] at hD ⊢
    rw [hsol c hc D hD p]
    field_simp [hne, hne']
    ring
  · rw [hQs] at hQ0 ⊢
    set κ := -(γ * (1 + lam) / (1 - lam * γ)) with hκ
    have hκ1 : 1 < |κ| := by
      rw [hκ, abs_neg, abs_of_nonneg (div_nonneg (by positivity) hl1.le), lt_div_iff₀ hl1]
      nlinarith
    -- While the coefficient stays at most `1/2`, the iterates stay on the line `Q* + ℝ E`.
    have hline : ∀ k, (∀ j < k, |κ ^ j * c| ≤ 1 / 2) → ∀ p, Q k p = Qs p + κ ^ k * c * E p := by
      intro k
      induction k with
      | zero => intro _ p; rw [hQ0 p, pow_zero, one_mul]
      | succ k ih =>
        intro hj p
        have hk := ih (fun j hj' => hj j (by omega))
        have hQk : Q k = fun q => Qs q + κ ^ k * c * E q := funext hk
        have hDk : ∀ p, D k p = qBellman M γ (fun q => Qs q + κ ^ k * c * E q) p -
            (Qs p + κ ^ k * c * E p) +
              lam * γ * ∑ y, M.prob p.1 p.2 y * ∑ b, μ y b * D k (y, b) := fun p => by
          have h1 := hD k p
          rw [hQk] at h1
          exact h1
        rw [hQ k p, hk p, hsol (κ ^ k * c) (hj k (by omega)) (D k) hDk p, pow_succ, hκ]
        field_simp [hne, hne']
        ring
    -- The coefficient eventually exceeds `1/2`.
    have hex : ∃ k, 1 / 2 < |κ ^ k * c| := by
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / (2 * |c|)) hκ1
      refine ⟨n, ?_⟩
      have hc' : 0 < |c| := abs_pos.2 hc0
      rw [div_lt_iff₀ (by positivity)] at hn
      rw [abs_mul, abs_pow]
      nlinarith
    classical
    refine ⟨Nat.find hex, ?_⟩
    have hmin : ∀ j < Nat.find hex, |κ ^ j * c| ≤ 1 / 2 :=
      fun j hj => not_lt.1 (Nat.find_min hex hj)
    have hk := hline _ hmin
    calc 1 / 2 < |κ ^ Nat.find hex * c| := Nat.find_spec hex
      _ = |Q (Nat.find hex) (true, true) - Qs (true, true)| := by rw [hk]; simp [hEdef]
      _ ≤ dist (Q (Nat.find hex)) Qs := by
          rw [← Real.dist_eq]; exact dist_le_pi_dist _ _ _

end Cslib.Algorithms.Lean.MarkovDecision.QLambdaControl
