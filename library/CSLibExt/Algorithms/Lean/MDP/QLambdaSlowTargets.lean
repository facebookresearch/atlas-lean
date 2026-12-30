/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.BellmanConsistentDistributionShift
public import CSLibExt.Algorithms.Lean.MDP.QBellman
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Q(λ) control with slowly changing target policies

The expected updates of $Q(\lambda)$ with off-policy corrections move the action values by steps
$\alpha_k(x)$ that may depend on the state–action pair $x$, along the correction
$D_k = (I - \lambda\gamma P^{\mu_k})^{-1}(T^{\pi_k}Q_k - Q_k)$ for a target policy $\pi_k$ and a
behavior $\mu_k$ at $\ell_1$ distance at most $\varepsilon$ from it. The targets move slowly
toward greedy policies: $\pi_{k+1} = (1 - b_k)\pi_k + b_k G_k$ with $G_k$ greedy for $Q_k$.

* `qLambda_slow_targets`: if $\lambda\varepsilon\gamma < 1 - \gamma$ and $b_k \le r_0 a_k$, where
  $a_k$ is a lower bound of the steps, the weighted error $\max(Q^* - Q^{\pi_k}) + c\|Q_k -
  Q^{\pi_k}\|$ decreases by the factor $1 - b_k(1 - \gamma)/2$ at each step; if moreover $\sum_k
  b_k = \infty$, then $Q_k \to Q^*$ and $Q^{\pi_k} \to Q^*$. This holds for every $\lambda \in [0,
  1]$ and every $\varepsilon \ge 0$ with $\lambda\varepsilon\gamma < 1 - \gamma$, the condition of
  policy evaluation. With $b_k = 1/(k+1)$ the target is the average of the past greedy policies.

Noise is not treated: the statements concern the expected updates.

## Implementation notes

The action value $Q^\sigma$ of a stochastic policy is the uncurried `stochQValue`, $T^\sigma$ is
`stochQBellman` and $P^\sigma$ is `stateActionKernel`. The bounds on resolvents come from the
value of a Markov reward process on the state–action pairs. The errors are tracked through
bounds $v$ and $e$ rather than through maxima.

## References

* A. Harutyunyan, M. G. Bellemare, T. Stepleton and R. Munos, *Q(λ) with Off-Policy Corrections*
  (§4, Theorem 1 and the discussion after Theorem 2, p. 6; §5, (9), p. 7; §5.1, Lemma 1 and its
  proof, pp. 7–8)
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.QLambdaSlowTargets

open Finset Matrix Filter Topology Cslib.Algorithms.Lean.MarkovDecision.Simplex

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A] {M : MDP S A ℝ}

-- An average with probability weights of values at most `C` is at most `C`.
private lemma avg_le {ι : Type*} [Fintype ι] {w f : ι → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) {C : ℝ} (h : ∀ i, f i ≤ C) : ∑ i, w i * f i ≤ C :=
  (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw0 i)).trans
    (by rw [← sum_mul, hw1, one_mul])

-- An average with probability weights of values at least `C` is at least `C`.
private lemma le_avg {ι : Type*} [Fintype ι] {w f : ι → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) {C : ℝ} (h : ∀ i, C ≤ f i) : C ≤ ∑ i, w i * f i :=
  (by rw [← sum_mul, hw1, one_mul] : C = ∑ i, w i * C).le.trans
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw0 i))

-- The transition operator of a stochastic policy on state–action pairs, written with sums.
omit [DecidableEq S] [Nonempty A] in
private lemma kernel_apply (σ : StochasticPolicy S A) (Z : S × A → ℝ) (p : S × A) :
    (stateActionKernel M σ *ᵥ Z) p = ∑ y, M.prob p.1 p.2 y * ∑ c, σ.prob y c * Z (y, c) :=
  (stateActionKernel_mulVec_apply M σ Z p.1 p.2).2

-- Maximum principle for the resolvent of `l P^σ`, from the value of a Markov reward process on
-- pairs: if `Z ≤ C + l P^σ Z` with `0 ≤ l < 1`, then `Z ≤ C / (1 - l)`.
omit [DecidableEq S] [Nonempty A] in
private lemma le_div_of_le (hM : M.Stochastic) (σ : StochasticPolicy S A) {l C : ℝ}
    (hl0 : 0 ≤ l) (hl1 : l < 1) {Z : S × A → ℝ}
    (h : ∀ p, Z p ≤ C + l * (stateActionKernel M σ *ᵥ Z) p) (p : S × A) :
    Z p ≤ C / (1 - l) := by
  classical
  have h1 := le_mrpValue (stateActionKernel_mem hM σ) hl0 hl1 (c := fun _ => C) h p
  rwa [mrpValue_const] at h1

-- The same from below: if `C + l P^σ Z ≤ Z` with `0 ≤ l < 1`, then `C / (1 - l) ≤ Z`.
omit [DecidableEq S] [Nonempty A] in
private lemma div_le_of_le (hM : M.Stochastic) (σ : StochasticPolicy S A) {l C : ℝ}
    (hl0 : 0 ≤ l) (hl1 : l < 1) {Z : S × A → ℝ}
    (h : ∀ p, C + l * (stateActionKernel M σ *ᵥ Z) p ≤ Z p) (p : S × A) :
    C / (1 - l) ≤ Z p := by
  classical
  have h1 := mrpValue_le (stateActionKernel_mem hM σ) hl0 hl1 (c := fun _ => C) h p
  rwa [mrpValue_const] at h1

-- `∑_c |π(c | y) - λ μ(c | y)| ≤ 1 - λ + λ ε` when `∑_c |μ(c | y) - π(c | y)| ≤ ε`.
omit [Fintype S] [DecidableEq S] [Nonempty A] in
private lemma sum_abs_sub_le {π μ : StochasticPolicy S A} {lam ε : ℝ} (hlam0 : 0 ≤ lam)
    (hlam1 : lam ≤ 1) (y : S) (hμ : ∑ c, |μ.prob y c - π.prob y c| ≤ ε) :
    ∑ c, |π.prob y c - lam * μ.prob y c| ≤ 1 - lam + lam * ε := by
  calc ∑ c, |π.prob y c - lam * μ.prob y c|
      ≤ ∑ c, ((1 - lam) * π.prob y c + lam * |μ.prob y c - π.prob y c|) := by
        refine sum_le_sum fun c _ => abs_le.2 ⟨?_, ?_⟩
        · nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (μ.prob y c - π.prob y c)) hlam0,
            mul_nonneg (sub_nonneg.2 hlam1) (π.prob_nonneg y c)]
        · nlinarith [mul_le_mul_of_nonneg_left (neg_abs_le (μ.prob y c - π.prob y c)) hlam0]
    _ = (1 - lam) + lam * ∑ c, |μ.prob y c - π.prob y c| := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, π.sum_prob, mul_one]
    _ ≤ 1 - lam + lam * ε := by nlinarith

-- The coordinates of a function lie within its distance from another one.
omit [DecidableEq S] [Nonempty A] in
private lemma abs_sub_le_of_dist {Q Q' : S × A → ℝ} {e : ℝ} (h : dist Q Q' ≤ e) (p : S × A) :
    |Q p - Q' p| ≤ e := by
  have h1 := dist_le_pi_dist Q Q' p
  rw [Real.dist_eq] at h1
  linarith

-- Lemma 1 of the source (the contraction of the off-policy evaluation operator), here for the
-- correction `D`: if `‖Q - Q^π‖ ≤ e`, then `|Q + D - Q^π| ≤ η e`.
omit [Nonempty A] in
private lemma contraction (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {lam ε : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) {π μ : StochasticPolicy S A}
    (hμ : ∀ s, ∑ c, |μ.prob s c - π.prob s c| ≤ ε) {Q D : S × A → ℝ}
    (hD : ∀ p, D p = stochQBellman M γ π Q p - Q p +
      lam * γ * (stateActionKernel M μ *ᵥ D) p)
    {e : ℝ} (he : dist Q (Function.uncurry (stochQValue hM hγ0 hγ1 π)) ≤ e) (p : S × A) :
    |Q p + D p - Function.uncurry (stochQValue hM hγ0 hγ1 π) p| ≤
      γ * (1 - lam + lam * ε) / (1 - lam * γ) * e := by
  set Qπ := Function.uncurry (stochQValue hM hγ0 hγ1 π) with hQπ
  have hfix : stochQBellman M γ π Qπ = Qπ := (stochQBellman_eq_self_iff hM hγ0 hγ1 π Qπ).2 rfl
  have hl0 : 0 ≤ lam * γ := mul_nonneg hlam0 hγ0
  have hl1 : lam * γ < 1 := by nlinarith
  have he0 : 0 ≤ e := dist_nonneg.trans he
  set Δ : S × A → ℝ := Q - Qπ with hΔ
  set f : S × A → ℝ := fun q => γ * (stateActionKernel M π *ᵥ Δ) q -
    lam * γ * (stateActionKernel M μ *ᵥ Δ) q with hf
  -- The error after the correction solves `Z = f + λγ P^μ Z`.
  have hZ : ∀ q, (Q + D - Qπ) q = f q + lam * γ * (stateActionKernel M μ *ᵥ (Q + D - Qπ)) q := by
    intro q
    have hq : Qπ q = stochQBellman M γ π Qπ q := (congrFun hfix q).symm
    simp only [hf, hΔ, Pi.add_apply, Pi.sub_apply, mulVec_add, mulVec_sub]
    rw [hD q, hq]
    simp only [stochQBellman, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  -- The source term is small.
  have hfb : ∀ q, |f q| ≤ γ * (1 - lam + lam * ε) * e := by
    intro q
    have hq : f q = γ * ∑ y, M.prob q.1 q.2 y *
        ∑ c, (π.prob y c - lam * μ.prob y c) * Δ (y, c) := by
      simp only [hf, kernel_apply]
      rw [show ∀ X Y : ℝ, γ * X - lam * γ * Y = γ * (X - lam * Y) from fun X Y => by ring,
        mul_sum, ← sum_sub_distrib]
      congr 1
      refine sum_congr rfl fun y _ => ?_
      rw [show ∑ c, (π.prob y c - lam * μ.prob y c) * Δ (y, c) =
          ∑ c, π.prob y c * Δ (y, c) - lam * ∑ c, μ.prob y c * Δ (y, c) by
        rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun c _ => by ring]
      ring
    rw [hq, abs_mul, abs_of_nonneg hγ0, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hγ0
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun y _ => ?_).trans
      (by rw [← sum_mul, hM.2, one_mul] : ∑ y, M.prob q.1 q.2 y * ((1 - lam + lam * ε) * e) ≤ _)
    rw [abs_mul, abs_of_nonneg (hM.1 _ _ _)]
    refine mul_le_mul_of_nonneg_left ?_ (hM.1 _ _ _)
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ c, |(π.prob y c - lam * μ.prob y c) * Δ (y, c)|
        ≤ ∑ c, |π.prob y c - lam * μ.prob y c| * e := sum_le_sum fun c _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_sub_le_of_dist he (y, c)) (abs_nonneg _)
      _ ≤ (1 - lam + lam * ε) * e := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right (sum_abs_sub_le hlam0 hlam1 y (hμ y)) he0
  have hup := le_div_of_le hM μ hl0 hl1 (C := γ * (1 - lam + lam * ε) * e)
    (Z := Q + D - Qπ) (fun q => by rw [hZ q]; linarith [(abs_le.1 (hfb q)).2]) p
  have hlow := le_div_of_le hM μ hl0 hl1 (C := γ * (1 - lam + lam * ε) * e)
    (Z := -(Q + D - Qπ)) (fun q => by
      rw [mulVec_neg, Pi.neg_apply, Pi.neg_apply, hZ q]
      linarith [(abs_le.1 (hfb q)).1]) p
  rw [Pi.neg_apply] at hlow
  have hpq : (Q + D - Qπ) p = Q p + D p - Qπ p := rfl
  rw [hpq] at hup hlow
  rw [abs_le, show γ * (1 - lam + lam * ε) / (1 - lam * γ) * e =
    γ * (1 - lam + lam * ε) * e / (1 - lam * γ) by ring]
  constructor <;> linarith

-- `Q^σ ≤ Q*`: no stochastic policy beats the optimal action values.
private lemma stochQ_le_optimalQ (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (σ : StochasticPolicy S A) (p : S × A) :
    Function.uncurry (stochQValue hM hγ0 hγ1 σ) p ≤ optimalQ M γ hM hγ0 hγ1 p := by
  obtain ⟨x, a⟩ := p
  rw [optimalQ_eq_qValue]
  change qValue M γ (stochValue M γ hM hγ0 hγ1 σ) x a ≤ _
  have h := stochValue_le_optimalValue hM hγ0 hγ1 σ
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (h y) (hM.1 x a y)) hγ0)

-- Monotonicity of the optimality backup with a constant shift.
omit [DecidableEq S] in
private lemma qBellman_le_add (hM : M.Stochastic) {γ : ℝ} (hγ : 0 ≤ γ) {Q Q' : S × A → ℝ}
    {c : ℝ} (h : ∀ p, Q p ≤ Q' p + c) (p : S × A) :
    qBellman M γ Q p ≤ qBellman M γ Q' p + γ * c := by
  have h1 := qBellman_mono hM hγ (show Q ≤ fun p => Q' p + c from h) p
  rwa [qBellman_add_const hM] at h1

-- Steps (ii) and (iv): moving the target from `π` to `π' = (1 - b) π + b G`, with `G` greedy for
-- `Q`, `‖Q - Q^π‖ ≤ e` and `Q* - Q^π ≤ v`, moves `Q^π` by at most `b (v + 2γe) / (1 - γ)` and
-- gives `Q* - Q^{π'} ≤ (1 - b (1 - γ)) v + 2γ b e / (1 - γ)`.
private lemma policy_step (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {π π' G : StochasticPolicy S A} {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hπ' : ∀ s c, π'.prob s c = (1 - b) * π.prob s c + b * G.prob s c)
    {Q : S × A → ℝ} (hG : ∀ s, ∑ c, G.prob s c * Q (s, c) = qMax Q s) {v e : ℝ} (hv0 : 0 ≤ v)
    (hv : ∀ p, optimalQ M γ hM hγ0 hγ1 p - Function.uncurry (stochQValue hM hγ0 hγ1 π) p ≤ v)
    (he : dist Q (Function.uncurry (stochQValue hM hγ0 hγ1 π)) ≤ e) :
    dist (Function.uncurry (stochQValue hM hγ0 hγ1 π'))
        (Function.uncurry (stochQValue hM hγ0 hγ1 π)) ≤ b * (v + 2 * γ * e) / (1 - γ) ∧
      ∀ p, optimalQ M γ hM hγ0 hγ1 p - Function.uncurry (stochQValue hM hγ0 hγ1 π') p ≤
        (1 - b * (1 - γ)) * v + 2 * γ * b * e / (1 - γ) := by
  set Qs := optimalQ M γ hM hγ0 hγ1 with hQs
  set Qπ := Function.uncurry (stochQValue hM hγ0 hγ1 π) with hQπ
  set Qπ' := Function.uncurry (stochQValue hM hγ0 hγ1 π') with hQπ'
  set V := stochValue M γ hM hγ0 hγ1 π with hV
  set V' := stochValue M γ hM hγ0 hγ1 π' with hV'
  have h1γ : 0 < 1 - γ := by linarith
  have he0 : 0 ≤ e := dist_nonneg.trans he
  have hle : ∀ p, Qπ p ≤ Qs p := stochQ_le_optimalQ hM hγ0 hγ1 π
  -- The action values as one-step backups of the state values.
  have hQπp : ∀ p, Qπ p = M.reward p.1 p.2 + γ * ∑ y, M.prob p.1 p.2 y * V y := fun p => rfl
  have hQπ'p : ∀ p, Qπ' p = M.reward p.1 p.2 + γ * ∑ y, M.prob p.1 p.2 y * V' y :=
    fun p => rfl
  have hVy : ∀ y, V y = ∑ c, π.prob y c * Qπ (y, c) := stochValue_eq hM hγ0 hγ1 π
  have hV'y : ∀ y, V' y = ∑ c, π'.prob y c * Qπ' (y, c) := stochValue_eq hM hγ0 hγ1 π'
  have hQsp : ∀ p, Qs p = M.reward p.1 p.2 + γ * ∑ y, M.prob p.1 p.2 y * qMax Qs y :=
    fun p => (congrFun (qBellman_optimalQ hM hγ0 hγ1) p).symm
  have hBπ : ∀ p, qBellman M γ Qπ p = M.reward p.1 p.2 + γ * ∑ y, M.prob p.1 p.2 y * qMax Qπ y :=
    fun p => rfl
  -- Bounds at each state.
  have hmaxQ : ∀ y, qMax Qπ y ≤ qMax Q y + e := fun y => sup'_le _ _ fun c _ => by
    have h1 := (abs_le.1 (abs_sub_le_of_dist he (y, c))).1
    have h2 : Q (y, c) ≤ qMax Q y := le_sup' (fun c => Q (y, c)) (mem_univ c)
    linarith
  have hGlow : ∀ y, qMax Q y - e ≤ ∑ c, G.prob y c * Qπ (y, c) := fun y => by
    have h1 : -e ≤ ∑ c, G.prob y c * (Qπ (y, c) - Q (y, c)) :=
      le_avg (G.prob_nonneg y) (G.sum_prob y) fun c => by
        have := (abs_le.1 (abs_sub_le_of_dist he (y, c))).2
        linarith
    have h2 : ∑ c, G.prob y c * (Qπ (y, c) - Q (y, c)) =
        ∑ c, G.prob y c * Qπ (y, c) - qMax Q y := by
      rw [← hG y, ← sum_sub_distrib]
      exact sum_congr rfl fun c _ => by ring
    linarith
  have hGup : ∀ y, ∑ c, G.prob y c * Qπ (y, c) ≤ qMax Qs y := fun y =>
    avg_le (G.prob_nonneg y) (G.sum_prob y) fun c =>
      (hle (y, c)).trans (le_sup' (fun c => Qs (y, c)) (mem_univ c))
  have hVmax : ∀ y, V y ≤ qMax Qπ y := fun y => by
    rw [hVy y]
    exact avg_le (π.prob_nonneg y) (π.sum_prob y) fun c => le_sup' (fun c => Qπ (y, c)) (mem_univ c)
  have hmaxS : ∀ y, qMax Qs y ≤ qMax Qπ y + v := fun y => sup'_le _ _ fun c _ => by
    have h1 := hv (y, c)
    have h2 : Qπ (y, c) ≤ qMax Qπ y := le_sup' (fun c => Qπ (y, c)) (mem_univ c)
    linarith
  -- The gain of `G` over `π`, measured with `Q^π`.
  set g : S → ℝ := fun y => ∑ c, G.prob y c * Qπ (y, c) - V y with hg
  have hglow : ∀ y, qMax Qπ y - V y - 2 * e ≤ g y := fun y => by
    have := hGlow y
    have := hmaxQ y
    simp only [hg]
    linarith
  have hV'V : ∀ y, V' y - V y = ∑ c, π'.prob y c * (Qπ' (y, c) - Qπ (y, c)) + b * g y := by
    intro y
    have h1 : ∑ c, π'.prob y c * Qπ (y, c) = (1 - b) * V y + b * ∑ c, G.prob y c * Qπ (y, c) := by
      rw [hVy y, mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun c _ => by rw [hπ']; ring
    have h2 : ∑ c, π'.prob y c * (Qπ' (y, c) - Qπ (y, c)) =
        V' y - ∑ c, π'.prob y c * Qπ (y, c) := by
      rw [hV'y y, ← sum_sub_distrib]
      exact sum_congr rfl fun c _ => by ring
    rw [h2, h1]
    simp only [hg]
    ring
  -- The change of the action value solves `Z = f + γ P^{π'} Z`.
  set Z : S × A → ℝ := Qπ' - Qπ with hZdef
  set f : S × A → ℝ := fun p => γ * ∑ y, M.prob p.1 p.2 y * (b * g y) with hf
  have hZ : ∀ p, Z p = f p + γ * (stateActionKernel M π' *ᵥ Z) p := by
    intro p
    have h1 : Z p = γ * ∑ y, M.prob p.1 p.2 y * (V' y - V y) := by
      simp only [hZdef, Pi.sub_apply]
      rw [hQπ'p p, hQπp p]
      simp only [mul_sub, sum_sub_distrib]
      ring
    rw [h1, kernel_apply]
    simp only [hf, hV'V, hZdef, Pi.sub_apply, mul_add, sum_add_distrib]
    ring
  have hf_up : ∀ p, f p ≤ b * v := fun p => by
    have h1 : f p ≤ γ * ∑ y, M.prob p.1 p.2 y * (b * (qMax Qs y - V y)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by have := hGup y; simp only [hg]; linarith) hb0)
        (hM.1 _ _ _)) hγ0
    have h2 : γ * ∑ y, M.prob p.1 p.2 y * (b * (qMax Qs y - V y)) = b * (Qs p - Qπ p) := by
      rw [hQsp p, hQπp p]
      have hs : ∑ y, M.prob p.1 p.2 y * (b * (qMax Qs y - V y)) =
          b * (∑ y, M.prob p.1 p.2 y * qMax Qs y - ∑ y, M.prob p.1 p.2 y * V y) := by
        rw [mul_sub, mul_sum, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun y _ => by ring
      rw [hs]
      ring
    have h3 := mul_le_mul_of_nonneg_left (hv p) hb0
    linarith
  set h₀ : S × A → ℝ := fun p => qBellman M γ Qπ p - Qπ p with hh₀
  have hh₀p : ∀ p, h₀ p = γ * ∑ y, M.prob p.1 p.2 y * (qMax Qπ y - V y) := fun p => by
    simp only [hh₀]
    rw [hBπ p, hQπp p]
    simp only [mul_sub, sum_sub_distrib]
    ring
  have hh₀0 : ∀ p, 0 ≤ h₀ p := fun p => by
    rw [hh₀p p]
    exact mul_nonneg hγ0 (sum_nonneg fun y _ =>
      mul_nonneg (hM.1 _ _ _) (sub_nonneg.2 (hVmax y)))
  have hf_low : ∀ p, b * h₀ p - 2 * γ * b * e ≤ f p := fun p => by
    have h1 : γ * ∑ y, M.prob p.1 p.2 y * (b * (qMax Qπ y - V y - 2 * e)) ≤ f p :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hglow y) hb0) (hM.1 _ _ _)) hγ0
    have h2 : γ * ∑ y, M.prob p.1 p.2 y * (b * (qMax Qπ y - V y - 2 * e)) =
        b * h₀ p - 2 * γ * b * e := by
      rw [hh₀p p]
      have hs : ∑ y, M.prob p.1 p.2 y * (b * (qMax Qπ y - V y - 2 * e)) =
          b * ∑ y, M.prob p.1 p.2 y * (qMax Qπ y - V y) - 2 * b * e * ∑ y, M.prob p.1 p.2 y := by
        rw [mul_sum, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun y _ => by ring
      rw [hs, hM.2]
      ring
    linarith
  -- The bounds on `Z`.
  have hZup : ∀ p, Z p ≤ b * v / (1 - γ) := le_div_of_le hM π' hγ0 hγ1 fun p => by
    rw [hZ p]
    linarith [hf_up p]
  have hZlow : ∀ p, -(2 * γ * b * e) / (1 - γ) ≤ Z p := div_le_of_le hM π' hγ0 hγ1 fun p => by
    rw [hZ p]
    nlinarith [hf_low p, hh₀0 p]
  -- The bound on `Z - b h₀`.
  have hKh₀ : ∀ p, 0 ≤ (stateActionKernel M π' *ᵥ h₀) p := fun p => by
    rw [kernel_apply]
    exact sum_nonneg fun y _ => mul_nonneg (hM.1 _ _ _)
      (sum_nonneg fun c _ => mul_nonneg (π'.prob_nonneg _ _) (hh₀0 _))
  have hYlow : ∀ p, -(2 * γ * b * e) / (1 - γ) ≤ (Z - b • h₀) p :=
    div_le_of_le hM π' hγ0 hγ1 fun p => by
      rw [mulVec_sub, mulVec_smul]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have h1 := hZ p
      have h2 := hf_low p
      have h3 := mul_nonneg hγ0 (mul_nonneg hb0 (hKh₀ p))
      nlinarith
  refine ⟨(dist_pi_le_iff (div_nonneg (mul_nonneg hb0 (by positivity)) h1γ.le)).2 fun p => ?_,
    fun p => ?_⟩
  · rw [Real.dist_eq, abs_le]
    have h1 := hZup p
    have h2 := hZlow p
    have h3 : b * v / (1 - γ) ≤ b * (v + 2 * γ * e) / (1 - γ) :=
      div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hb0 (mul_nonneg hγ0 he0)]) h1γ.le
    have h4 : 2 * γ * b * e / (1 - γ) ≤ b * (v + 2 * γ * e) / (1 - γ) :=
      div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hb0 hv0]) h1γ.le
    have hZp : Z p = Qπ' p - Qπ p := rfl
    rw [neg_div] at h2
    constructor <;> linarith
  · have h1 := hYlow p
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1
    have hZp : Z p = Qπ' p - Qπ p := rfl
    have h2 : Qs p - qBellman M γ Qπ p ≤ γ * v := by
      have := qBellman_le_add hM hγ0 (Q := Qs) (Q' := Qπ) (c := v)
        (fun q => by have := hv q; linarith) p
      have hq : qBellman M γ Qs p = Qs p := congrFun (qBellman_optimalQ hM hγ0 hγ1) p
      linarith
    have h3 := mul_le_mul_of_nonneg_left (hv p) (by linarith : (0 : ℝ) ≤ 1 - b)
    have h4 := mul_le_mul_of_nonneg_left h2 hb0
    have h5 : h₀ p = qBellman M γ Qπ p - Qπ p := rfl
    rw [neg_div] at h1
    nlinarith

-- Step (i): at each pair the new iterate is a convex combination of `Q` and `Q + D`.
omit [DecidableEq S] [Nonempty A] in
private lemma dist_step {Q D Qπ α : S × A → ℝ} {a η e : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hα : ∀ p, a ≤ α p ∧ α p ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (he : dist Q Qπ ≤ e)
    (hc : ∀ p, |Q p + D p - Qπ p| ≤ η * e) :
    dist (fun p => Q p + α p * D p) Qπ ≤ (1 - a * (1 - η)) * e := by
  have he0 : 0 ≤ e := dist_nonneg.trans he
  have h0 : 0 ≤ (1 - a * (1 - η)) * e := mul_nonneg (by nlinarith) he0
  refine (dist_pi_le_iff h0).2 fun p => ?_
  rw [Real.dist_eq]
  have h1 : Q p + α p * D p - Qπ p = (1 - α p) * (Q p - Qπ p) + α p * (Q p + D p - Qπ p) := by
    ring
  have hα0 : 0 ≤ α p := ha0.trans (hα p).1
  have hα1 : 0 ≤ 1 - α p := by linarith [(hα p).2]
  rw [h1]
  calc |(1 - α p) * (Q p - Qπ p) + α p * (Q p + D p - Qπ p)|
      ≤ (1 - α p) * e + α p * (η * e) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg hα1]
          exact mul_le_mul_of_nonneg_left (abs_sub_le_of_dist he p) hα1
        · rw [abs_mul, abs_of_nonneg hα0]
          exact mul_le_mul_of_nonneg_left (hc p) hα0
    _ ≤ (1 - a * (1 - η)) * e := by
        nlinarith [mul_nonneg (sub_nonneg.2 (hα p).1) (mul_nonneg (sub_nonneg.2 hη1) he0)]

-- The weighted error `v + c e`, with `c = (1 - γ)² / 2`, decreases by the factor
-- `1 - b (1 - γ) / 2` when `b ≤ r₀ a`: the arithmetic of the one-step bounds.
private lemma W_step {γ η a b v e v' e' : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hη1 : η < 1)
    (he0 : 0 ≤ e)
    (hb : b ≤ (1 - η) / (4 * γ / (1 - γ) ^ 3 + 2 * γ / (1 - γ) + (1 - γ) / 2) * a)
    (hv' : v' ≤ (1 - b * (1 - γ)) * v + 2 * γ * b * e / (1 - γ))
    (he' : e' ≤ (1 - a * (1 - η)) * e + b * (v + 2 * γ * e) / (1 - γ)) :
    v' + (1 - γ) ^ 2 / 2 * e' ≤ (1 - b * (1 - γ) / 2) * (v + (1 - γ) ^ 2 / 2 * e) := by
  have hu : 0 < 1 - γ := by linarith
  set K := 4 * γ / (1 - γ) ^ 3 + 2 * γ / (1 - γ) + (1 - γ) / 2 with hK
  have hK0 : 0 < K := by positivity
  have hkey : b * K ≤ (1 - η) * a := by
    have h1 := mul_le_mul_of_nonneg_right hb hK0.le
    have h2 : (1 - η) / K * a * K = (1 - η) * a := by field_simp
    rwa [h2] at h1
  have hc0 : 0 ≤ (1 - γ) ^ 2 / 2 := by positivity
  have h1 := mul_le_mul_of_nonneg_left he' hc0
  have hid : (1 - b * (1 - γ)) * v + 2 * γ * b * e / (1 - γ) +
      (1 - γ) ^ 2 / 2 * ((1 - a * (1 - η)) * e + b * (v + 2 * γ * e) / (1 - γ)) =
      (1 - b * (1 - γ) / 2) * (v + (1 - γ) ^ 2 / 2 * e) +
        e * ((1 - γ) ^ 2 / 2) * (b * K - (1 - η) * a) := by
    rw [hK]
    field_simp
    ring
  nlinarith [mul_nonneg (mul_nonneg he0 hc0) (sub_nonneg.2 hkey)]

/-- **The expected updates of Q(λ) control converge when the target policies change slowly.** Let a
Markov decision process have finitely many states, a finite nonempty set of actions, real rewards
$r(s, b)$ and transition probabilities $P(y \mid s, b)$ that are nonnegative and sum to $1$ over
$y$. Let $0 \le \gamma < 1$, $0 \le \lambda \le 1$ and $\varepsilon \ge 0$ with
$\lambda\varepsilon\gamma < 1 - \gamma$, and let $$\eta = \frac{\gamma(1 - \lambda +
\lambda\varepsilon)}{1 - \lambda\gamma}, \qquad r_0 = \frac{1 - \eta}{4\gamma/(1 - \gamma)^3 +
2\gamma/(1 - \gamma) + (1 - \gamma)/2}, \qquad c = \frac{(1 - \gamma)^2}{2}.$$ A stochastic policy
$\sigma$ gives a probability vector $\sigma(\cdot \mid y)$ on the actions for every state $y$. For
functions $Z$ on the state–action pairs write $(P^\sigma Z)(s, b) = \sum_y P(y \mid s, b) \sum_{b'}
\sigma(b' \mid y)\, Z(y, b')$ and $T^\sigma Z = r + \gamma P^\sigma Z$. Let $Q^\sigma$ be the action
value of $\sigma$, the fixed point of $T^\sigma$, let $Q^*$ be the optimal action value and
$\|\cdot\|$ the maximum norm over the pairs. For $k \ge 0$ let $\pi_k$, $\mu_k$ and $G_k$ be
stochastic policies, $Q_k$, $D_k$ and $\alpha_k$ functions on the pairs and $a_k$, $b_k$ numbers
such that, for every $k$, every state $s$ and every pair $x$: $\sum_b |\mu_k(b \mid s) - \pi_k(b
\mid s)| \le \varepsilon$; $D_k = T^{\pi_k}Q_k - Q_k + \lambda\gamma P^{\mu_k} D_k$; $0 \le a_k \le
1$ and $a_k \le \alpha_k(x) \le 1$; $Q_{k+1}(x) = Q_k(x) + \alpha_k(x) D_k(x)$; $\sum_b G_k(b \mid
s)\, Q_k(s, b) = \max_b Q_k(s, b)$, so $G_k$ is greedy for $Q_k$; $0 \le b_k \le 1$ and $\pi_{k+1} =
(1 - b_k)\pi_k + b_k G_k$. These are the expected updates of the algorithm, without noise. Then:

1. if $v, e \ge 0$, $Q^* - Q^{\pi_k} \le v$ at every pair, $\|Q_k - Q^{\pi_k}\| \le e$ and
   $b_k \le r_0 a_k$, there are $v', e' \ge 0$ with $Q^* - Q^{\pi_{k+1}} \le v'$ at every pair,
   $\|Q_{k+1} - Q^{\pi_{k+1}}\| \le e'$ and
   $v' + c e' \le (1 - b_k(1 - \gamma)/2)(v + c e)$;
2. if $b_k \le r_0 a_k$ for every $k$, and $v, e \ge 0$ satisfy $Q^* - Q^{\pi_0} \le v$ at every
   pair and $\|Q_0 - Q^{\pi_0}\| \le e$, then for every $k$, with
   $W_k = \prod_{j < k} (1 - b_j(1 - \gamma)/2) \cdot (v + c e)$,
   $\|Q^{\pi_k} - Q^*\| \le W_k$ and $\|Q_k - Q^*\| \le (1 + 2/(1 - \gamma)^2)\, W_k$;
3. if $b_k \le r_0 a_k$ for all large $k$ and $\sum_k b_k = \infty$, then $Q_k \to Q^*$ and
   $Q^{\pi_k} \to Q^*$;
4. if $\beta < 1$, $b_k = 1/(k+1)$ and $a_k \ge (k+1)^{-\beta}$ for every $k$, then
   $Q_k \to Q^*$ and $Q^{\pi_k} \to Q^*$.

Source: A. Harutyunyan, M. G. Bellemare, T. Stepleton and R. Munos, *Q(λ) with Off-Policy
Corrections* (§4, p. 6; §5, (9), p. 7; §5.1, Lemma 1 and its proof, pp. 7–8): the operator $Q
\mapsto Q + (I - \lambda\gamma P^\mu)^{-1}(T^\pi Q - Q)$, whose correction is $D_k$; the conjecture
that target policies which change slowly and become increasingly greedy extend the trade-off between
$\lambda$ and $\varepsilon$ of their Theorem 1 to control, with the average of the past greedy
policies as an example; and the proof of Lemma 1, the contraction $\|Q + D - Q^\pi\| \le \eta \|Q -
Q^\pi\|$, proved here again for the correction. Derived here: the statement, which proves the
conjecture for the expected updates and for targets that mix the initial target and the past greedy
policies, and the rest of the proof. -/
theorem qLambda_slow_targets (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {lam ε : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hε0 : 0 ≤ ε) (hε : lam * ε * γ < 1 - γ)
    {π μ G : ℕ → StochasticPolicy S A} {Q D α : ℕ → S × A → ℝ} {a b : ℕ → ℝ}
    (hμ : ∀ k s, ∑ c, |(μ k).prob s c - (π k).prob s c| ≤ ε)
    (hD : ∀ k p, D k p = stochQBellman M γ (π k) (Q k) p - Q k p +
      lam * γ * (stateActionKernel M (μ k) *ᵥ D k) p)
    (ha : ∀ k, 0 ≤ a k ∧ a k ≤ 1) (hα : ∀ k p, a k ≤ α k p ∧ α k p ≤ 1)
    (hQ : ∀ k p, Q (k + 1) p = Q k p + α k p * D k p)
    (hG : ∀ k s, ∑ c, (G k).prob s c * Q k (s, c) = qMax (Q k) s)
    (hb : ∀ k, 0 ≤ b k ∧ b k ≤ 1)
    (hπ : ∀ k s c, (π (k + 1)).prob s c = (1 - b k) * (π k).prob s c + b k * (G k).prob s c) :
    (∀ k v e, 0 ≤ v → 0 ≤ e →
      (∀ p, optimalQ M γ hM hγ0 hγ1 p - Function.uncurry (stochQValue hM hγ0 hγ1 (π k)) p ≤ v) →
      dist (Q k) (Function.uncurry (stochQValue hM hγ0 hγ1 (π k))) ≤ e →
      b k ≤ (1 - γ * (1 - lam + lam * ε) / (1 - lam * γ)) /
        (4 * γ / (1 - γ) ^ 3 + 2 * γ / (1 - γ) + (1 - γ) / 2) * a k →
      ∃ v' e', 0 ≤ v' ∧ 0 ≤ e' ∧
        (∀ p, optimalQ M γ hM hγ0 hγ1 p -
          Function.uncurry (stochQValue hM hγ0 hγ1 (π (k + 1))) p ≤ v') ∧
        dist (Q (k + 1)) (Function.uncurry (stochQValue hM hγ0 hγ1 (π (k + 1)))) ≤ e' ∧
        v' + (1 - γ) ^ 2 / 2 * e' ≤ (1 - b k * (1 - γ) / 2) * (v + (1 - γ) ^ 2 / 2 * e)) ∧
    ((∀ k, b k ≤ (1 - γ * (1 - lam + lam * ε) / (1 - lam * γ)) /
        (4 * γ / (1 - γ) ^ 3 + 2 * γ / (1 - γ) + (1 - γ) / 2) * a k) →
      ∀ v e, 0 ≤ v → 0 ≤ e →
      (∀ p, optimalQ M γ hM hγ0 hγ1 p - Function.uncurry (stochQValue hM hγ0 hγ1 (π 0)) p ≤ v) →
      dist (Q 0) (Function.uncurry (stochQValue hM hγ0 hγ1 (π 0))) ≤ e →
      ∀ k, dist (Function.uncurry (stochQValue hM hγ0 hγ1 (π k))) (optimalQ M γ hM hγ0 hγ1) ≤
          (∏ j ∈ range k, (1 - b j * (1 - γ) / 2)) * (v + (1 - γ) ^ 2 / 2 * e) ∧
        dist (Q k) (optimalQ M γ hM hγ0 hγ1) ≤ (1 + 2 / (1 - γ) ^ 2) *
          ((∏ j ∈ range k, (1 - b j * (1 - γ) / 2)) * (v + (1 - γ) ^ 2 / 2 * e))) ∧
    ((∃ k₀, ∀ k, k₀ ≤ k → b k ≤ (1 - γ * (1 - lam + lam * ε) / (1 - lam * γ)) /
        (4 * γ / (1 - γ) ^ 3 + 2 * γ / (1 - γ) + (1 - γ) / 2) * a k) →
      Tendsto (fun n => ∑ j ∈ range n, b j) atTop atTop →
      Tendsto Q atTop (𝓝 (optimalQ M γ hM hγ0 hγ1)) ∧
        Tendsto (fun k => Function.uncurry (stochQValue hM hγ0 hγ1 (π k))) atTop
          (𝓝 (optimalQ M γ hM hγ0 hγ1))) ∧
    (∀ β : ℝ, β < 1 → (∀ k : ℕ, b k = 1 / ((k : ℝ) + 1)) →
      (∀ k : ℕ, ((k : ℝ) + 1) ^ (-β) ≤ a k) →
      Tendsto Q atTop (𝓝 (optimalQ M γ hM hγ0 hγ1)) ∧
        Tendsto (fun k => Function.uncurry (stochQValue hM hγ0 hγ1 (π k))) atTop
          (𝓝 (optimalQ M γ hM hγ0 hγ1))) := by
  set Qs := optimalQ M γ hM hγ0 hγ1 with hQs
  set Qπ : ℕ → S × A → ℝ := fun k => Function.uncurry (stochQValue hM hγ0 hγ1 (π k)) with hQπ
  set η := γ * (1 - lam + lam * ε) / (1 - lam * γ) with hη
  set R := (1 - η) / (4 * γ / (1 - γ) ^ 3 + 2 * γ / (1 - γ) + (1 - γ) / 2) with hR
  set c := (1 - γ) ^ 2 / 2 with hc
  have h1γ : 0 < 1 - γ := by linarith
  have hl1 : lam * γ < 1 := by nlinarith
  have hη1 : η < 1 := by
    rw [hη, div_lt_one (by linarith)]
    nlinarith
  have hη0 : 0 ≤ η := div_nonneg (mul_nonneg hγ0 (by nlinarith)) (by linarith)
  have hc0 : 0 < c := by positivity
  have hR0 : 0 < R := div_pos (by linarith) (by positivity)
  -- One step.
  have step : ∀ k v e, 0 ≤ v → 0 ≤ e → (∀ p, Qs p - Qπ k p ≤ v) → dist (Q k) (Qπ k) ≤ e →
      b k ≤ R * a k → ∃ v' e', 0 ≤ v' ∧ 0 ≤ e' ∧ (∀ p, Qs p - Qπ (k + 1) p ≤ v') ∧
        dist (Q (k + 1)) (Qπ (k + 1)) ≤ e' ∧
        v' + c * e' ≤ (1 - b k * (1 - γ) / 2) * (v + c * e) := by
    intro k v e hv0 he0 hv he hbk
    obtain ⟨hdπ, hvπ⟩ := policy_step hM hγ0 hγ1 (hb k).1 (hb k).2 (hπ k) (hG k) hv0 hv he
    have hcon := contraction hM hγ0 hγ1 hlam0 hlam1 (hμ k) (hD k) he
    have hd1 := dist_step (ha k).1 (ha k).2 (hα k) hη0 hη1.le he hcon
    have hQk : Q (k + 1) = fun p => Q k p + α k p * D k p := funext (hQ k)
    have hbk1 : 0 ≤ 1 - b k * (1 - γ) := by nlinarith [(hb k).1, (hb k).2]
    have hak1 : 0 ≤ 1 - a k * (1 - η) := by nlinarith [(ha k).1, (ha k).2]
    refine ⟨(1 - b k * (1 - γ)) * v + 2 * γ * b k * e / (1 - γ),
      (1 - a k * (1 - η)) * e + b k * (v + 2 * γ * e) / (1 - γ), ?_, ?_, hvπ, ?_,
      W_step hγ0 hγ1 hη1 he0 hbk le_rfl le_rfl⟩
    · have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hγ0) (hb k).1) he0
      exact add_nonneg (mul_nonneg hbk1 hv0) (div_nonneg this h1γ.le)
    · exact add_nonneg (mul_nonneg hak1 he0)
        (div_nonneg (mul_nonneg (hb k).1 (by positivity)) h1γ.le)
    · rw [hQk]
      exact (dist_triangle _ (Qπ k) _).trans (add_le_add hd1 (by rw [dist_comm]; exact hdπ))
  -- Iterating from any index.
  have iter : ∀ k₀, (∀ j, k₀ ≤ j → b j ≤ R * a j) → ∀ v e, 0 ≤ v → 0 ≤ e →
      (∀ p, Qs p - Qπ k₀ p ≤ v) → dist (Q k₀) (Qπ k₀) ≤ e → ∀ n, ∃ v' e', 0 ≤ v' ∧ 0 ≤ e' ∧
        (∀ p, Qs p - Qπ (k₀ + n) p ≤ v') ∧ dist (Q (k₀ + n)) (Qπ (k₀ + n)) ≤ e' ∧
        v' + c * e' ≤ (∏ j ∈ range n, (1 - b (k₀ + j) * (1 - γ) / 2)) * (v + c * e) := by
    intro k₀ hk₀ v e hv0 he0 hv he n
    induction n with
    | zero => exact ⟨v, e, hv0, he0, hv, he, by simp⟩
    | succ n ih =>
      obtain ⟨v₁, e₁, hv₁, he₁, hV₁, hE₁, hW₁⟩ := ih
      obtain ⟨v₂, e₂, hv₂, he₂, hV₂, hE₂, hW₂⟩ :=
        step (k₀ + n) v₁ e₁ hv₁ he₁ hV₁ hE₁ (hk₀ _ (by omega))
      rw [show k₀ + (n + 1) = k₀ + n + 1 from rfl]
      refine ⟨v₂, e₂, hv₂, he₂, hV₂, hE₂, hW₂.trans ?_⟩
      have hf : 0 ≤ 1 - b (k₀ + n) * (1 - γ) / 2 := by
        nlinarith [(hb (k₀ + n)).1, (hb (k₀ + n)).2]
      rw [prod_range_succ]
      calc (1 - b (k₀ + n) * (1 - γ) / 2) * (v₁ + c * e₁)
          ≤ (1 - b (k₀ + n) * (1 - γ) / 2) *
            ((∏ j ∈ range n, (1 - b (k₀ + j) * (1 - γ) / 2)) * (v + c * e)) :=
            mul_le_mul_of_nonneg_left hW₁ hf
        _ = _ := by ring
  -- From the bounds to the distances.
  have dist_bd : ∀ k v e, 0 ≤ v → 0 ≤ e → (∀ p, Qs p - Qπ k p ≤ v) →
      dist (Q k) (Qπ k) ≤ e →
      dist (Qπ k) Qs ≤ v + c * e ∧ dist (Q k) Qs ≤ (1 + 2 / (1 - γ) ^ 2) * (v + c * e) := by
    intro k v e hv0 he0 hv he
    have h1 : dist (Qπ k) Qs ≤ v := (dist_pi_le_iff hv0).2 fun p => by
      rw [Real.dist_eq, abs_of_nonpos (by linarith [stochQ_le_optimalQ hM hγ0 hγ1 (π k) p])]
      linarith [hv p]
    have hce : 0 ≤ c * e := mul_nonneg hc0.le he0
    have h2 : 2 / (1 - γ) ^ 2 * c = 1 := by
      rw [hc]
      field_simp
    have h3 : 0 ≤ 2 / (1 - γ) ^ 2 * v := mul_nonneg (by positivity) hv0
    refine ⟨by linarith, (dist_triangle _ (Qπ k) _).trans ((add_le_add he h1).trans ?_)⟩
    calc e + v = v + 2 / (1 - γ) ^ 2 * c * e := by rw [h2]; ring
      _ ≤ v + c * e + 2 / (1 - γ) ^ 2 * v + 2 / (1 - γ) ^ 2 * c * e := by linarith
      _ = (1 + 2 / (1 - γ) ^ 2) * (v + c * e) := by ring
  -- Convergence.
  have conv : (∃ k₀, ∀ k, k₀ ≤ k → b k ≤ R * a k) →
      Tendsto (fun n => ∑ j ∈ range n, b j) atTop atTop →
      Tendsto Q atTop (𝓝 Qs) ∧ Tendsto Qπ atTop (𝓝 Qs) := by
    rintro ⟨k₀, hk₀⟩ hbsum
    obtain ⟨v, hv0, hv⟩ : ∃ v, 0 ≤ v ∧ ∀ p, Qs p - Qπ k₀ p ≤ v :=
      ⟨∑ p, |Qs p - Qπ k₀ p|, sum_nonneg fun p _ => abs_nonneg _, fun p =>
        (le_abs_self _).trans (single_le_sum (f := fun p => |Qs p - Qπ k₀ p|)
          (fun p _ => abs_nonneg _) (mem_univ p))⟩
    have hit := iter k₀ hk₀ v _ hv0 dist_nonneg hv le_rfl
    set W₀ := v + c * dist (Q k₀) (Qπ k₀) with hW₀
    have hW₀0 : 0 ≤ W₀ := add_nonneg hv0 (mul_nonneg hc0.le dist_nonneg)
    have hf0 : ∀ j, 0 ≤ 1 - b j * (1 - γ) / 2 := fun j => by nlinarith [(hb j).1, (hb j).2]
    have hprod : ∀ n, ∏ j ∈ range n, (1 - b (k₀ + j) * (1 - γ) / 2) ≤
        Real.exp (-((1 - γ) / 2 * ∑ j ∈ range n, b (k₀ + j))) := by
      intro n
      calc ∏ j ∈ range n, (1 - b (k₀ + j) * (1 - γ) / 2)
          ≤ ∏ j ∈ range n, Real.exp (-(b (k₀ + j) * (1 - γ) / 2)) :=
            prod_le_prod₀ (fun j _ => hf0 _) (fun j _ => by
              have := Real.add_one_le_exp (-(b (k₀ + j) * (1 - γ) / 2))
              linarith)
        _ = Real.exp (-((1 - γ) / 2 * ∑ j ∈ range n, b (k₀ + j))) := by
            rw [← Real.exp_sum]
            congr 1
            rw [mul_sum, ← sum_neg_distrib]
            exact sum_congr rfl fun j _ => by ring
    have hsum : Tendsto (fun n => ∑ j ∈ range n, b (k₀ + j)) atTop atTop := by
      have hk : Tendsto (fun n => k₀ + n) atTop atTop :=
        (tendsto_add_atTop_nat k₀).congr fun n => add_comm n k₀
      refine (tendsto_atTop_add_const_right atTop (-(∑ j ∈ range k₀, b j))
        (hbsum.comp hk)).congr fun n => ?_
      simp only [Function.comp, sum_range_add]
      ring
    have hlim : Tendsto (fun n => Real.exp (-((1 - γ) / 2 * ∑ j ∈ range n, b (k₀ + j))) * W₀)
        atTop (𝓝 0) := by
      have h1 := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (hsum.const_mul_atTop (by linarith : (0 : ℝ) < (1 - γ) / 2))
      simpa using h1.mul_const W₀
    have hbd : ∀ n, dist (Qπ (k₀ + n)) Qs ≤
          Real.exp (-((1 - γ) / 2 * ∑ j ∈ range n, b (k₀ + j))) * W₀ ∧
        dist (Q (k₀ + n)) Qs ≤ (1 + 2 / (1 - γ) ^ 2) *
          (Real.exp (-((1 - γ) / 2 * ∑ j ∈ range n, b (k₀ + j))) * W₀) := by
      intro n
      obtain ⟨v', e', hv', he', hV', hE', hW'⟩ := hit n
      obtain ⟨h1, h2⟩ := dist_bd _ v' e' hv' he' hV' hE'
      have h3 := hW'.trans (mul_le_mul_of_nonneg_right (hprod n) hW₀0)
      exact ⟨h1.trans h3, h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))⟩
    have hA : Tendsto (fun n => Qπ (k₀ + n)) atTop (𝓝 Qs) :=
      tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun n => dist_nonneg)
        (fun n => (hbd n).1) hlim)
    have hB : Tendsto (fun n => Q (k₀ + n)) atTop (𝓝 Qs) := by
      have := hlim.const_mul (1 + 2 / (1 - γ) ^ 2)
      rw [mul_zero] at this
      exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun n => dist_nonneg)
        (fun n => (hbd n).2) this)
    exact ⟨(tendsto_add_atTop_iff_nat k₀).1 (hB.congr fun n => by rw [add_comm]),
      (tendsto_add_atTop_iff_nat k₀).1 (hA.congr fun n => by rw [add_comm])⟩
  refine ⟨step, fun hall v e hv0 he0 hv he k => ?_, conv, fun β hβ hbk hak => conv ?_ ?_⟩
  · obtain ⟨v', e', hv', he', hV', hE', hW'⟩ :=
      iter 0 (fun j _ => hall j) v e hv0 he0 hv he k
    simp only [zero_add] at hV' hE' hW'
    obtain ⟨h1, h2⟩ := dist_bd k v' e' hv' he' hV' hE'
    exact ⟨h1.trans hW', h2.trans (mul_le_mul_of_nonneg_left hW' (by positivity))⟩
  · have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 1) ^ (-(1 - β))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith)).comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (h1.eventually (ge_mem_nhds hR0))
    refine ⟨k₀, fun k hk => ?_⟩
    have hx : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hsplit : 1 / ((k : ℝ) + 1) = ((k : ℝ) + 1) ^ (-β) * ((k : ℝ) + 1) ^ (-(1 - β)) := by
      rw [← Real.rpow_add hx, show -β + -(1 - β) = (-1 : ℝ) by ring, Real.rpow_neg_one, one_div]
    rw [hbk k, hsplit]
    calc ((k : ℝ) + 1) ^ (-β) * ((k : ℝ) + 1) ^ (-(1 - β))
        ≤ ((k : ℝ) + 1) ^ (-β) * R := mul_le_mul_of_nonneg_left (hk₀ k hk) (by positivity)
      _ ≤ a k * R := mul_le_mul_of_nonneg_right (hak k) hR0.le
      _ = R * a k := mul_comm _ _
  · exact Real.tendsto_sum_range_one_div_nat_succ_atTop.congr fun n =>
      sum_congr rfl fun j _ => (hbk j).symm

end Cslib.Algorithms.Lean.MarkovDecision.QLambdaSlowTargets
