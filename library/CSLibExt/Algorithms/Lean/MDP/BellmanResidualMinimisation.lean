/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.BellmanResidualBound
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Bellman residual minimisation in weighted `L_p` norms

In a finite discounted Markov decision process with discount `0 ≤ γ < 1`, let `π` be a policy
greedy for a function `W` on the states and `e = T W - W` its Bellman residual. The loss
`V* - V^π` of `π` is bounded by `γ / (1 - γ)` times the span `max e - min e`, hence by
`2 γ / (1 - γ)` times the sup norm of `e`, and by `2 γ / (1 - γ) C ^ (1/p)` times a weighted `L_p`
norm of `e - m`, for any constant `m`, under concentration hypotheses with constant `C`.
Conversely, the weighted residual of any `f` is at most `(1 + γ K ^ (1/p))` times the weighted
distance from `f` to `V*` when `μ P^σ ≤ K μ` for every policy `σ`. Together, a function that
minimises the weighted residual up to `η` gives a nearly optimal greedy policy.

## Implementation notes

Weighted norms `(∑ s, μ s * |u s| ^ p) ^ (1 / p)` are written out, with real powers. The
discounted state distribution after at least one transition of `σ` from `s` is
`∑ x, visitation _ _ _ s x * p (x, σ x, y)`, where the discounted state visitation is
`(1 - γ) ∑ₜ γᵗ (P^σ)ᵗ`. The proof starts from the signed residual bound
`optimalValue_sub_policyValue_le_signed_residual`, `V* - V^π ≤ R_{π*}(e) - R_π(e)`: the terms of
order zero of the two discounted sums cancel, which gives the factor `γ`, and so do the constants,
which gives the shift `m`. Jensen's inequality for `t ↦ t ^ p` and Minkowski's inequality give the
weighted bounds.

## References

* R. J. Williams and L. C. Baird III, *Tight Performance Bounds on Greedy Policies Based on
  Imperfect Value Functions*, Technical Report NU-CCS-93-14, College of Computer Science,
  Northeastern University, 1993 (not read; unverified).
* R. Munos, *Error Bounds for Approximate Policy Iteration*, Proceedings of the 20th International
  Conference on Machine Learning, 2003 (not read; unverified).
* [R. Munos, *Performance Bounds in Lp-norm for Approximate Value Iteration*][munos2007lpavi] (not
  read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Simplex

variable {S A : Type*} [Fintype S] [DecidableEq S]

-- From the `p`-th power of a weighted norm inequality to the inequality itself.
private theorem rpow_le_mul_rpow {X Y a C p : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (ha : 0 ≤ a)
    (hp : 1 ≤ p) (h : X ≤ a ^ p * C * Y) (hC : C < 0 → Y = 0) :
    X ^ (1 / p) ≤ a * C ^ (1 / p) * Y ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 / p ≠ 0 := one_div_ne_zero hp0.ne'
  rcases lt_or_ge C 0 with hC0 | hC0
  · have hY0 := hC hC0
    rw [hY0, mul_zero] at h
    rw [le_antisymm h hX, hY0, Real.zero_rpow hp1, mul_zero]
  · calc X ^ (1 / p) ≤ (a ^ p * C * Y) ^ (1 / p) := Real.rpow_le_rpow hX h (by positivity)
      _ = a * C ^ (1 / p) * Y ^ (1 / p) := by
        rw [Real.mul_rpow (by positivity) hY, Real.mul_rpow (by positivity) hC0, one_div,
          Real.rpow_rpow_inv ha hp0.ne']

omit [DecidableEq S] in
-- Minkowski's inequality for a weighted `p`-norm with nonnegative weights.
private theorem weighted_Lp_add_le {μ u v : S → ℝ} (hμ : ∀ s, 0 ≤ μ s) {p : ℝ} (hp : 1 ≤ p) :
    (∑ s, μ s * |u s + v s| ^ p) ^ (1 / p) ≤
      (∑ s, μ s * |u s| ^ p) ^ (1 / p) + (∑ s, μ s * |v s| ^ p) ^ (1 / p) := by
  have hp0 : p ≠ 0 := by linarith
  have key : ∀ s (x : ℝ), |μ s ^ (1 / p) * x| ^ p = μ s * |x| ^ p := fun s x => by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (hμ s) _),
      Real.mul_rpow (Real.rpow_nonneg (hμ s) _) (abs_nonneg _), ← Real.rpow_mul (hμ s),
      one_div_mul_cancel hp0, Real.rpow_one]
  have h := Real.Lp_add_le Finset.univ (fun s => μ s ^ (1 / p) * u s)
    (fun s => μ s ^ (1 / p) * v s) hp
  simp only [← mul_add, key] at h
  exact h

variable {M : MDP S A ℝ} {γ : ℝ}

-- The discounted average of `g` after one transition of `σ`, from `s`:
-- `∑ x, d_σ (s, x) ∑ y, p (x, σ x, y) g y`, with `d_σ` the discounted state visitation of `σ`.
private noncomputable def stepAvg (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (σ : S → A)
    (g : S → ℝ) (s : S) : ℝ :=
  ∑ x, visitation (transitionMatrix_mem_rowStochastic hM σ) hγ0 hγ1 s x *
    ∑ y, M.prob x (σ x) y * g y

-- A bound on every one-step average bounds the discounted average.
private theorem stepAvg_le (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (σ : S → A)
    {g : S → ℝ} {b : ℝ} (h : ∀ x, ∑ y, M.prob x (σ x) y * g y ≤ b) (s : S) :
    stepAvg hM hγ0 hγ1 σ g s ≤ b :=
  calc stepAvg hM hγ0 hγ1 σ g s
      ≤ ∑ x, visitation (transitionMatrix_mem_rowStochastic hM σ) hγ0 hγ1 s x * b :=
        Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (h x) (visitation_nonneg _ hγ0 hγ1 s x)
    _ = b := by rw [← Finset.sum_mul, sum_visitation, one_mul]

-- The discounted average controls its absolute value.
private theorem abs_stepAvg_le (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (σ : S → A)
    {g h : S → ℝ} (hgh : ∀ y, |g y| ≤ h y) (s : S) :
    |stepAvg hM hγ0 hγ1 σ g s| ≤ stepAvg hM hγ0 hγ1 σ h s := by
  unfold stepAvg
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul, abs_of_nonneg (visitation_nonneg _ hγ0 hγ1 s x)]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun y _ => ?_)) (visitation_nonneg _ hγ0 hγ1 s x)
  rw [abs_mul, abs_of_nonneg (hM.1 x (σ x) y)]
  exact mul_le_mul_of_nonneg_left (hgh y) (hM.1 x (σ x) y)

-- Jensen's inequality for `t ↦ t ^ p`, applied to the two averages of a nonnegative `g`.
private theorem stepAvg_rpow_le (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (σ : S → A)
    {g : S → ℝ} (hg : ∀ y, 0 ≤ g y) {p : ℝ} (hp : 1 ≤ p) (s : S) :
    stepAvg hM hγ0 hγ1 σ g s ^ p ≤ stepAvg hM hγ0 hγ1 σ (fun y => g y ^ p) s := by
  set hP := transitionMatrix_mem_rowStochastic hM σ
  have hB : ∀ x, 0 ≤ ∑ y, M.prob x (σ x) y * g y := fun x =>
    Finset.sum_nonneg fun y _ => mul_nonneg (hM.1 x (σ x) y) (hg y)
  calc stepAvg hM hγ0 hγ1 σ g s ^ p
      ≤ ∑ x, visitation hP hγ0 hγ1 s x * (∑ y, M.prob x (σ x) y * g y) ^ p :=
        Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ (fun x => visitation hP hγ0 hγ1 s x)
          (fun x => ∑ y, M.prob x (σ x) y * g y) (fun x _ => visitation_nonneg hP hγ0 hγ1 s x)
          (sum_visitation hP hγ0 hγ1 s) (fun x _ => hB x) hp
    _ ≤ stepAvg hM hγ0 hγ1 σ (fun y => g y ^ p) s :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ (fun y => M.prob x (σ x) y) g
            (fun y _ => hM.1 x (σ x) y) (hM.2 x (σ x)) (fun y _ => hg y) hp)
          (visitation_nonneg hP hγ0 hγ1 s x)

-- The discounted average as a sum against the state distribution after one transition.
private theorem stepAvg_eq_sum (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (σ : S → A)
    (g : S → ℝ) (s : S) :
    stepAvg hM hγ0 hγ1 σ g s = ∑ y, (∑ x, visitation (transitionMatrix_mem_rowStochastic hM σ)
      hγ0 hγ1 s x * M.prob x (σ x) y) * g y := by
  unfold stepAvg
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring

-- One transition followed by the discounted value is the discounted average after one transition,
-- divided by `1 - γ`.
private theorem sum_prob_mul_mrpValue (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (σ : S → A) (c : S → ℝ) (s : S) :
    ∑ x, M.prob s (σ s) x *
        mrpValue (transitionMatrix M σ) (transitionMatrix_mem_rowStochastic hM σ) hγ0 hγ1 c x =
      stepAvg hM hγ0 hγ1 σ c s / (1 - γ) := by
  set hP := transitionMatrix_mem_rowStochastic hM σ
  set R := mrpValue (transitionMatrix M σ) hP hγ0 hγ1 c with hRdef
  have hR : ∀ x, R x = c x + γ * ∑ y, M.prob x (σ x) y * R y := fun x =>
    mrpValue_eq hP hγ0 hγ1 c x
  have hcomm : (fun s => ∑ x, M.prob s (σ s) x * R x) =
      mrpValue (transitionMatrix M σ) hP hγ0 hγ1 (fun x => ∑ y, M.prob x (σ x) y * c y) := by
    refine eq_mrpValue hP hγ0 hγ1 fun s => ?_
    change ∑ x, M.prob s (σ s) x * R x = ∑ y, M.prob s (σ s) y * c y +
      γ * ∑ x, M.prob s (σ s) x * ∑ y, M.prob x (σ x) y * R y
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hR x]
    ring
  have h1γ : (1 - γ) ≠ 0 := by linarith
  unfold stepAvg
  rw [sum_visitation_mul hP hγ0 hγ1 (fun x => ∑ y, M.prob x (σ x) y * c y) s, ← hcomm]
  field_simp

variable [Fintype A] [Nonempty A]

omit [Fintype A] [Nonempty A] in
-- Bounds on every one-step average bound the discounted average from below.
private theorem le_stepAvg (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (σ : S → A)
    {g : S → ℝ} {b : ℝ} (h : ∀ x, b ≤ ∑ y, M.prob x (σ x) y * g y) (s : S) :
    b ≤ stepAvg hM hγ0 hγ1 σ g s :=
  calc b = ∑ x, visitation (transitionMatrix_mem_rowStochastic hM σ) hγ0 hγ1 s x * b := by
        rw [← Finset.sum_mul, sum_visitation, one_mul]
    _ ≤ stepAvg hM hγ0 hγ1 σ g s := Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (h x) (visitation_nonneg _ hγ0 hγ1 s x)

-- The loss of a policy greedy for `W` is at most `γ / (1 - γ)` times the difference of the
-- discounted averages after one transition of `T W - W`, under an optimal policy and the policy.
private theorem loss_le_stepAvg_sub (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {W : S → ℝ} {π πstar : S → A} (hgreedy : policyBellman M γ π W = bellman M γ W)
    (hstar : policyValue M γ hM hγ0 hγ1 πstar = optimalValue M γ hM hγ0 hγ1) (s : S) :
    optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 π s ≤
      γ / (1 - γ) * (stepAvg hM hγ0 hγ1 πstar (bellman M γ W - W) s -
        stepAvg hM hγ0 hγ1 π (bellman M γ W - W) s) := by
  have h := optimalValue_sub_policyValue_le_signed_residual hM hγ0 hγ1 W π πstar hgreedy hstar s
  simp only [Pi.sub_apply] at h
  have hR : ∀ σ : S → A, mrpValue (transitionMatrix M σ) (transitionMatrix_mem_rowStochastic hM σ)
      hγ0 hγ1 (bellman M γ W - W) s = (bellman M γ W - W) s +
        γ * (stepAvg hM hγ0 hγ1 σ (bellman M γ W - W) s / (1 - γ)) := fun σ => by
    rw [mrpValue_eq (transitionMatrix_mem_rowStochastic hM σ) hγ0 hγ1 _ s,
      ← sum_prob_mul_mrpValue hM hγ0 hγ1 σ _ s]
    rfl
  rw [hR, hR] at h
  exact h.trans (le_of_eq (by ring))

omit [Fintype A] [Nonempty A] in
-- Subtracting a constant from `g` subtracts it from the discounted average.
private theorem stepAvg_sub_const (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (σ : S → A)
    (g : S → ℝ) (m : ℝ) (s : S) :
    stepAvg hM hγ0 hγ1 σ (fun y => g y - m) s = stepAvg hM hγ0 hγ1 σ g s - m := by
  unfold stepAvg
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hM.2, one_mul, sum_visitation]

-- The same bound with the absolute residual, shifted by a constant `m`, and a sum.
private theorem loss_le_stepAvg (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {W : S → ℝ}
    {π πstar : S → A} (hgreedy : policyBellman M γ π W = bellman M γ W)
    (hstar : policyValue M γ hM hγ0 hγ1 πstar = optimalValue M γ hM hγ0 hγ1) (m : ℝ) (s : S) :
    optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 π s ≤
      γ / (1 - γ) * (stepAvg hM hγ0 hγ1 πstar (fun y => |bellman M γ W y - W y - m|) s +
        stepAvg hM hγ0 hγ1 π (fun y => |bellman M γ W y - W y - m|) s) := by
  have h1γ : 0 < 1 - γ := by linarith
  have h := loss_le_stepAvg_sub hM hγ0 hγ1 hgreedy hstar s
  have hσ : ∀ σ : S → A, |stepAvg hM hγ0 hγ1 σ (bellman M γ W - W) s - m| ≤
      stepAvg hM hγ0 hγ1 σ (fun y => |bellman M γ W y - W y - m|) s := fun σ => by
    rw [← stepAvg_sub_const]
    exact abs_stepAvg_le hM hγ0 hγ1 σ (fun y => le_rfl) s
  exact h.trans (mul_le_mul_of_nonneg_left
    (by linarith [(abs_le.1 (hσ πstar)).2, (abs_le.1 (hσ π)).1]) (div_nonneg hγ0 h1γ.le))

-- The `p`-th power of the loss, bounded by discounted averages of `|T W - W - m| ^ p`.
private theorem loss_rpow_le (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {W : S → ℝ}
    {π πstar : S → A} (hgreedy : policyBellman M γ π W = bellman M γ W)
    (hstar : policyValue M γ hM hγ0 hγ1 πstar = optimalValue M γ hM hγ0 hγ1) {p : ℝ}
    (hp : 1 ≤ p) (m : ℝ) (s : S) :
    |optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 π s| ^ p ≤
      (2 * γ / (1 - γ)) ^ p *
        ((stepAvg hM hγ0 hγ1 πstar (fun y => |bellman M γ W y - W y - m| ^ p) s +
          stepAvg hM hγ0 hγ1 π (fun y => |bellman M γ W y - W y - m| ^ p) s) / 2) := by
  have h1γ : 0 < 1 - γ := by linarith
  have hg : ∀ y, 0 ≤ |bellman M γ W y - W y - m| := fun y => abs_nonneg _
  have hnn : ∀ σ, 0 ≤ stepAvg hM hγ0 hγ1 σ (fun y => |bellman M γ W y - W y - m|) s := fun σ =>
    Finset.sum_nonneg fun x _ => mul_nonneg (visitation_nonneg _ hγ0 hγ1 s x)
      (Finset.sum_nonneg fun y _ => mul_nonneg (hM.1 x (σ x) y) (hg y))
  set A₁ := stepAvg hM hγ0 hγ1 πstar (fun y => |bellman M γ W y - W y - m|) s
  set A₂ := stepAvg hM hγ0 hγ1 π (fun y => |bellman M γ W y - W y - m|) s
  have hA₁ : 0 ≤ A₁ := hnn πstar
  have hA₂ : 0 ≤ A₂ := hnn π
  have h0 := sub_nonneg.2 (policyValue_le_optimalValue hM hγ0 hγ1 π s)
  have hloss := loss_le_stepAvg hM hγ0 hγ1 hgreedy hstar m s
  have ha : 0 ≤ 2 * γ / (1 - γ) := by positivity
  have hJ : ((A₁ + A₂) / 2) ^ p ≤ (A₁ ^ p + A₂ ^ p) / 2 := by
    have := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin 2))
      (fun _ => 1 / 2) ![A₁, A₂] (fun _ _ => by norm_num) (by rw [Fin.sum_univ_two]; norm_num)
      (fun i _ => by fin_cases i <;> simp [hA₁, hA₂]) hp
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at this
    have e1 : (A₁ + A₂) / 2 = 1 / 2 * A₁ + 1 / 2 * A₂ := by ring
    rw [e1]
    linarith
  rw [abs_of_nonneg h0]
  calc _ ≤ (2 * γ / (1 - γ) * ((A₁ + A₂) / 2)) ^ p :=
        Real.rpow_le_rpow h0 (hloss.trans (le_of_eq (by ring))) (by linarith)
    _ = (2 * γ / (1 - γ)) ^ p * ((A₁ + A₂) / 2) ^ p := Real.mul_rpow ha (by positivity)
    _ ≤ (2 * γ / (1 - γ)) ^ p * ((A₁ ^ p + A₂ ^ p) / 2) :=
        mul_le_mul_of_nonneg_left hJ (by positivity)
    _ ≤ _ := by
        gcongr
        · exact stepAvg_rpow_le hM hγ0 hγ1 πstar hg hp s
        · exact stepAvg_rpow_le hM hγ0 hγ1 π hg hp s

/-- **Loss of a greedy policy and its Bellman residual.** Let $M$ be a Markov decision process with
finitely many states, a nonempty finite set of actions, real rewards $r(s, a)$ and transition
probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, and let
$0 \le \gamma < 1$. Let $T$ be the Bellman optimality operator,
$(TV)(s) = \max_a \bigl(r(s, a) + \gamma \sum_{s'} P(s, a, s') V(s')\bigr)$, let $V^*$ be the
optimal value and $V^\sigma$ the value of a deterministic policy $\sigma$, and let $P^\sigma$ be the
matrix with entries $P^\sigma(s, s') = P(s, \sigma(s), s')$. Let $W$ be a real function on the
states, $\pi$ a policy greedy for $W$, that is, $\pi(s)$ maximizes
$r(s, a) + \gamma \sum_{s'} P(s, a, s') W(s')$ for every state $s$, and $e = TW - W$. Then:

1. if $\ell \le e(s) \le h$ for every state $s$, then
   $0 \le V^*(s) - V^\pi(s) \le \gamma (h - \ell) / (1 - \gamma)$ for every state $s$;
2. let $p \ge 1$, let $\pi^*$ be an optimal policy ($V^{\pi^*} = V^*$), let $\nu$ and $\mu$ be
   nonnegative functions on the states, $C$ and $m$ real numbers, and
   $D_\sigma(s, y) = (1 - \gamma) \sum_{t \ge 0} \gamma^t (P^\sigma)^{t+1}(s, y)$. If
   $\sum_s \nu(s) \bigl(D_{\pi^*}(s, y) + D_\pi(s, y)\bigr) / 2 \le C \mu(y)$ for every state $y$,
   then
   $$\Bigl(\sum_s \nu(s) |V^*(s) - V^\pi(s)|^p\Bigr)^{1/p} \le \frac{2\gamma}{1 - \gamma}
   C^{1/p} \Bigl(\sum_s \mu(s) |e(s) - m|^p\Bigr)^{1/p};$$
   if $C < 0$, the hypothesis forces $\mu = 0$ and $\nu = 0$, and both sums are $0$;
3. let $p \ge 1$, let $\mu$ be a nonnegative function on the states, and $C$ and $m$ real numbers
   with $P(s, a, y) \le C \mu(y)$ for all $s$, $a$ and $y$ (then $C > 0$ as soon as there is a
   state); then for every state $s$
   $$V^*(s) - V^\pi(s) \le \frac{2\gamma}{1 - \gamma} C^{1/p}
   \Bigl(\sum_y \mu(y) |e(y) - m|^p\Bigr)^{1/p}.$$

Source: derived here. Background: R. J. Williams and L. C. Baird III, *Tight Performance Bounds
on Greedy Policies Based on Imperfect Value Functions*, Technical Report NU-CCS-93-14, College of
Computer Science, Northeastern University, 1993 (not read; unverified); [R. Munos, *Performance
Bounds in Lp-norm for Approximate Value Iteration*][munos2007lpavi] (not read; unverified). -/
theorem optimalValue_sub_policyValue_le_bellmanResidual (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) {W : S → ℝ} {π : S → A} (hgreedy : policyBellman M γ π W = bellman M γ W) :
    (∀ lo hi : ℝ, (∀ s, lo ≤ bellman M γ W s - W s ∧ bellman M γ W s - W s ≤ hi) → ∀ s,
      0 ≤ optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 π s ∧
        optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 π s ≤
          γ * (hi - lo) / (1 - γ)) ∧
    (∀ p : ℝ, 1 ≤ p → ∀ πstar : S → A,
      policyValue M γ hM hγ0 hγ1 πstar = optimalValue M γ hM hγ0 hγ1 →
      ∀ (ν μ : S → ℝ) (C m : ℝ), (∀ s, 0 ≤ ν s) → (∀ s, 0 ≤ μ s) →
      (∀ y, ∑ s, ν s * ((∑ x, visitation (transitionMatrix_mem_rowStochastic hM πstar) hγ0 hγ1 s x *
          M.prob x (πstar x) y + ∑ x, visitation (transitionMatrix_mem_rowStochastic hM π) hγ0 hγ1
          s x * M.prob x (π x) y) / 2) ≤ C * μ y) →
      (∑ s, ν s * |optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 π s| ^ p) ^
          (1 / p) ≤
        2 * γ / (1 - γ) * C ^ (1 / p) * (∑ s, μ s * |bellman M γ W s - W s - m| ^ p) ^ (1 / p)) ∧
    (∀ p : ℝ, 1 ≤ p → ∀ (μ : S → ℝ) (C m : ℝ), (∀ s, 0 ≤ μ s) →
      (∀ s a y, M.prob s a y ≤ C * μ y) →
      ∀ s, optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 π s ≤
        2 * γ / (1 - γ) * C ^ (1 / p) *
          (∑ y, μ y * |bellman M γ W y - W y - m| ^ p) ^ (1 / p)) := by
  have h1γ : 0 < 1 - γ := by linarith
  have ha : 0 ≤ 2 * γ / (1 - γ) := by positivity
  have hπg := policyValue_greedy hM hγ0 hγ1 (M := M)
  refine ⟨fun lo hi hd s => ⟨sub_nonneg.2 (policyValue_le_optimalValue hM hγ0 hγ1 π s), ?_⟩,
    fun p hp πstar hstar ν μ C m hν hμ hD => ?_, fun p hp μ C m hμ hC s => ?_⟩
  · -- the span of the residual
    have hhi := stepAvg_le hM hγ0 hγ1 (greedy M γ (optimalValue M γ hM hγ0 hγ1))
      (g := bellman M γ W - W) (b := hi) (fun x =>
        (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hd y).2 (hM.1 _ _ y)).trans_eq
          (by rw [← Finset.sum_mul, hM.2, one_mul])) s
    have hlo := le_stepAvg hM hγ0 hγ1 π (g := bellman M γ W - W) (b := lo) (fun x =>
        (by rw [← Finset.sum_mul, hM.2, one_mul] : lo = ∑ y, M.prob x (π x) y * lo).trans_le
          (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hd y).1 (hM.1 _ _ y))) s
    calc _ ≤ _ := loss_le_stepAvg_sub hM hγ0 hγ1 hgreedy hπg s
      _ ≤ γ / (1 - γ) * (hi - lo) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hγ0 h1γ.le)
      _ = γ * (hi - lo) / (1 - γ) := by ring
  · -- weighted norms
    have hDnn : ∀ σ s y, 0 ≤ ∑ x, visitation (transitionMatrix_mem_rowStochastic hM σ) hγ0 hγ1
        s x * M.prob x (σ x) y := fun σ s y => Finset.sum_nonneg fun x _ =>
      mul_nonneg (visitation_nonneg _ hγ0 hγ1 s x) (hM.1 x (σ x) y)
    have hX : ∑ s, ν s * |optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 π s| ^ p ≤
        (2 * γ / (1 - γ)) ^ p * C * ∑ s, μ s * |bellman M γ W s - W s - m| ^ p := by
      calc _ ≤ ∑ s, ν s * ((2 * γ / (1 - γ)) ^ p *
            ((stepAvg hM hγ0 hγ1 πstar (fun y => |bellman M γ W y - W y - m| ^ p) s +
              stepAvg hM hγ0 hγ1 π (fun y => |bellman M γ W y - W y - m| ^ p) s) / 2)) :=
            Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
              (loss_rpow_le hM hγ0 hγ1 hgreedy hstar hp m s) (hν s)
        _ = ∑ y, (2 * γ / (1 - γ)) ^ p * ((∑ s, ν s * ((∑ x, visitation
              (transitionMatrix_mem_rowStochastic hM πstar) hγ0 hγ1 s x * M.prob x (πstar x) y +
              ∑ x, visitation (transitionMatrix_mem_rowStochastic hM π) hγ0 hγ1 s x *
              M.prob x (π x) y) / 2)) * |bellman M γ W y - W y - m| ^ p) := by
            have hs : ∀ s, ν s * ((2 * γ / (1 - γ)) ^ p *
                ((stepAvg hM hγ0 hγ1 πstar (fun y => |bellman M γ W y - W y - m| ^ p) s +
                  stepAvg hM hγ0 hγ1 π (fun y => |bellman M γ W y - W y - m| ^ p) s) / 2)) =
                ∑ y, (2 * γ / (1 - γ)) ^ p * (ν s * ((∑ x, visitation
                  (transitionMatrix_mem_rowStochastic hM πstar) hγ0 hγ1 s x * M.prob x (πstar x) y +
                  ∑ x, visitation (transitionMatrix_mem_rowStochastic hM π) hγ0 hγ1 s x *
                  M.prob x (π x) y) / 2) * |bellman M γ W y - W y - m| ^ p) := fun s => by
              rw [stepAvg_eq_sum, stepAvg_eq_sum, ← Finset.sum_add_distrib, Finset.sum_div,
                Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun y _ => by ring
            rw [Finset.sum_congr rfl fun s _ => hs s, Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
        _ ≤ ∑ y, (2 * γ / (1 - γ)) ^ p * (C * μ y * |bellman M γ W y - W y - m| ^ p) := by
            gcongr with y
            exact hD y
        _ = _ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun y _ => by ring
    refine rpow_le_mul_rpow (Finset.sum_nonneg fun s _ => mul_nonneg (hν s) (by positivity))
      (Finset.sum_nonneg fun s _ => mul_nonneg (hμ s) (by positivity)) ha hp hX fun hC0 => ?_
    refine Finset.sum_eq_zero fun y _ => ?_
    have h1 := (Finset.sum_nonneg fun s _ => mul_nonneg (hν s)
      (div_nonneg (add_nonneg (hDnn πstar s y) (hDnn π s y)) zero_le_two)).trans (hD y)
    have : μ y = 0 := le_antisymm (by nlinarith [hμ y]) (hμ y)
    rw [this, zero_mul]
  · -- transition concentration
    have hY : 0 ≤ ∑ y, μ y * |bellman M γ W y - W y - m| ^ p :=
      Finset.sum_nonneg fun y _ => mul_nonneg (hμ y) (by positivity)
    have hstep : ∀ σ, stepAvg hM hγ0 hγ1 σ (fun y => |bellman M γ W y - W y - m| ^ p) s ≤
        C * ∑ y, μ y * |bellman M γ W y - W y - m| ^ p := fun σ => stepAvg_le hM hγ0 hγ1 σ
          (fun x => by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun y _ => by
              have := mul_le_mul_of_nonneg_right (hC x (σ x) y)
                (Real.rpow_nonneg (abs_nonneg (bellman M γ W y - W y - m)) p)
              linarith) s
    have hX : |optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 π s| ^ p ≤
        (2 * γ / (1 - γ)) ^ p * C * ∑ y, μ y * |bellman M γ W y - W y - m| ^ p := by
      refine (loss_rpow_le hM hγ0 hγ1 hgreedy hπg hp m s).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith [hstep (greedy M γ
        (optimalValue M γ hM hγ0 hγ1)), hstep π]) (by positivity)
    have h := rpow_le_mul_rpow (Real.rpow_nonneg (abs_nonneg _) p) hY ha hp hX fun hC0 => by
      exfalso
      have h1 := hM.2 s (π s)
      have h2 : ∑ y, M.prob s (π s) y ≤ 0 := Finset.sum_nonpos fun y _ =>
        (hC s (π s) y).trans (mul_nonpos_of_nonpos_of_nonneg hC0.le (hμ y))
      linarith
    rw [one_div, Real.rpow_rpow_inv (abs_nonneg _) (by linarith), ← one_div] at h
    exact (le_abs_self _).trans h

/-- **Bellman residual minimisation.** Let $M$ be a Markov decision process with finitely many
states, a nonempty finite set of actions, real rewards $r(s, a)$ and transition probabilities
$P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, and let $0 \le \gamma < 1$. Let $T$
be the Bellman optimality operator,
$(TV)(s) = \max_a \bigl(r(s, a) + \gamma \sum_{s'} P(s, a, s') V(s')\bigr)$, $V^*$ the optimal
value and $V^\sigma$ the value of a deterministic policy $\sigma$. Let $p \ge 1$, let $\mu$ be a
nonnegative function on the states and $K$ a real number with
$\sum_s \mu(s) P(s, \sigma(s), y) \le K \mu(y)$ for every deterministic policy $\sigma$ and every
state $y$, and write $\|u\|_{p,\mu} = \bigl(\sum_s \mu(s) |u(s)|^p\bigr)^{1/p}$. If $K < 0$, this
hypothesis forces $\mu = 0$, and all these norms are $0$. Then:

1. for every real function $f$ on the states,
   $\|Tf - f\|_{p,\mu} \le (1 + \gamma K^{1/p}) \|V^* - f\|_{p,\mu}$;
2. let $W$ be a real function on the states, $\pi$ a policy with $\pi(s)$ maximizing
   $r(s, a) + \gamma \sum_{s'} P(s, a, s') W(s')$ for every state $s$, $\pi^*$ an optimal policy,
   $\nu$ a nonnegative function on the states, $C \ge 0$ with
   $\sum_s \nu(s) \bigl(D_{\pi^*}(s, y) + D_\pi(s, y)\bigr) / 2 \le C \mu(y)$ for every state $y$,
   where $D_\sigma(s, y) = (1 - \gamma) \sum_{t \ge 0} \gamma^t (P^\sigma)^{t+1}(s, y)$ and
   $P^\sigma(s, s') = P(s, \sigma(s), s')$; let $F$ be a set of real functions on the states and
   $\eta$ a real number such that $W$ minimises the residual over $F$ up to $\eta$, that is,
   $\|TW - W\|_{p,\mu} \le \|Tf - f\|_{p,\mu} + \eta$ for every $f$ in $F$; then for every $f$
   in $F$
   $$\Bigl(\sum_s \nu(s) |V^*(s) - V^\pi(s)|^p\Bigr)^{1/p} \le \frac{2\gamma}{1 - \gamma} C^{1/p}
   \bigl((1 + \gamma K^{1/p}) \|V^* - f\|_{p,\mu} + \eta\bigr).$$

Source: derived here. Background: R. Munos, *Error Bounds for Approximate Policy Iteration*,
Proceedings of the 20th International Conference on Machine Learning, 2003 (not read; unverified);
[R. Munos, *Performance Bounds in Lp-norm for Approximate Value Iteration*][munos2007lpavi] (not
read; unverified). -/
theorem bellmanResidualMinimisation_spec (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {p : ℝ}
    (hp : 1 ≤ p) {μ : S → ℝ} (hμ : ∀ s, 0 ≤ μ s) {K : ℝ}
    (hK : ∀ (σ : S → A) y, ∑ s, μ s * M.prob s (σ s) y ≤ K * μ y) :
    (∀ f : S → ℝ, (∑ s, μ s * |bellman M γ f s - f s| ^ p) ^ (1 / p) ≤
      (1 + γ * K ^ (1 / p)) * (∑ s, μ s * |optimalValue M γ hM hγ0 hγ1 s - f s| ^ p) ^ (1 / p)) ∧
    ∀ (W : S → ℝ) (π πstar : S → A), policyBellman M γ π W = bellman M γ W →
      policyValue M γ hM hγ0 hγ1 πstar = optimalValue M γ hM hγ0 hγ1 →
      ∀ (ν : S → ℝ) (C : ℝ), (∀ s, 0 ≤ ν s) → 0 ≤ C →
      (∀ y, ∑ s, ν s * ((∑ x, visitation (transitionMatrix_mem_rowStochastic hM πstar) hγ0 hγ1 s x *
          M.prob x (πstar x) y + ∑ x, visitation (transitionMatrix_mem_rowStochastic hM π) hγ0 hγ1
          s x * M.prob x (π x) y) / 2) ≤ C * μ y) →
      ∀ (F : Set (S → ℝ)) (η : ℝ), (∀ f ∈ F, (∑ s, μ s * |bellman M γ W s - W s| ^ p) ^ (1 / p) ≤
        (∑ s, μ s * |bellman M γ f s - f s| ^ p) ^ (1 / p) + η) → ∀ f ∈ F,
      (∑ s, ν s * |optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 π s| ^ p) ^
          (1 / p) ≤
        2 * γ / (1 - γ) * C ^ (1 / p) * ((1 + γ * K ^ (1 / p)) *
          (∑ s, μ s * |optimalValue M γ hM hγ0 hγ1 s - f s| ^ p) ^ (1 / p) + η) := by
  have h1γ : 0 < 1 - γ := by linarith
  have item1 : ∀ f : S → ℝ, (∑ s, μ s * |bellman M γ f s - f s| ^ p) ^ (1 / p) ≤
      (1 + γ * K ^ (1 / p)) *
        (∑ s, μ s * |optimalValue M γ hM hγ0 hγ1 s - f s| ^ p) ^ (1 / p) := by
    intro f
    set Vs := optimalValue M γ hM hγ0 hγ1
    set g : S → ℝ := fun y => |f y - Vs y|
    have hg : ∀ y, 0 ≤ g y := fun y => abs_nonneg _
    choose σ hσ using fun s => Finset.exists_max_image Finset.univ
      (fun a => ∑ y, M.prob s a y * g y) Finset.univ_nonempty
    have hσ' : ∀ s a, ∑ y, M.prob s a y * g y ≤ ∑ y, M.prob s (σ s) y * g y := fun s a =>
      (hσ s).2 a (Finset.mem_univ a)
    have hPle : ∀ s a (u : S → ℝ), (∀ y, u y ≤ g y) →
        ∑ y, M.prob s a y * u y ≤ ∑ y, M.prob s (σ s) y * g y := fun s a u hu =>
      (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hu y) (hM.1 s a y)).trans
        (hσ' s a)
    -- one Bellman step: `|T f - V*| ≤ γ P^σ |f - V*|`
    have hT : ∀ s, |bellman M γ f s - Vs s| ≤ γ * ∑ y, M.prob s (σ s) y * g y := by
      intro s
      have hVs : bellman M γ Vs s = Vs s := congrFun (bellman_optimalValue hM hγ0 hγ1) s
      have hq : ∀ (V : S → ℝ) a, qValue M γ V s a ≤ bellman M γ V s := fun V a =>
        Finset.le_sup' (qValue M γ V s) (Finset.mem_univ a)
      have e1 := qValue_greedy (M := M) (γ := γ) f s
      have e2 := qValue_greedy (M := M) (γ := γ) Vs s
      have u1 := hPle s (greedy M γ f s) (fun y => f y - Vs y) fun y => le_abs_self _
      have u2 := hPle s (greedy M γ Vs s) (fun y => Vs y - f y) fun y => by
        simp only [g]; rw [abs_sub_comm]; exact le_abs_self _
      have l1 := hq Vs (greedy M γ f s)
      have l2 := hq f (greedy M γ Vs s)
      simp only [qValue] at e1 e2 l1 l2
      rw [← hVs, abs_le]
      have d1 : ∑ s', M.prob s (greedy M γ f s) s' * f s' -
          ∑ s', M.prob s (greedy M γ f s) s' * Vs s' =
          ∑ y, M.prob s (greedy M γ f s) y * (f y - Vs y) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun y _ => by ring
      have d2 : ∑ s', M.prob s (greedy M γ Vs s) s' * Vs s' -
          ∑ s', M.prob s (greedy M γ Vs s) s' * f s' =
          ∑ y, M.prob s (greedy M γ Vs s) y * (Vs y - f y) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun y _ => by ring
      have m1 := mul_le_mul_of_nonneg_left u1 hγ0
      have m2 := mul_le_mul_of_nonneg_left u2 hγ0
      constructor <;> nlinarith
    -- summing the `p`-th powers against `μ`
    have hX : ∑ s, μ s * |bellman M γ f s - Vs s| ^ p ≤ γ ^ p * K * ∑ y, μ y * g y ^ p := by
      calc _ ≤ ∑ s, μ s * (γ ^ p * ∑ y, M.prob s (σ s) y * g y ^ p) := by
            refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (hμ s)
            calc |bellman M γ f s - Vs s| ^ p ≤ (γ * ∑ y, M.prob s (σ s) y * g y) ^ p :=
                  Real.rpow_le_rpow (abs_nonneg _) (hT s) (by linarith)
              _ = γ ^ p * (∑ y, M.prob s (σ s) y * g y) ^ p :=
                  Real.mul_rpow hγ0 (Finset.sum_nonneg fun y _ => mul_nonneg (hM.1 _ _ _) (hg y))
              _ ≤ γ ^ p * ∑ y, M.prob s (σ s) y * g y ^ p :=
                  mul_le_mul_of_nonneg_left (Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
                    (fun y => M.prob s (σ s) y) g (fun y _ => hM.1 _ _ _) (hM.2 s (σ s))
                    (fun y _ => hg y) hp) (by positivity)
        _ = γ ^ p * ∑ y, (∑ s, μ s * M.prob s (σ s) y) * g y ^ p := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun s _ => by ring
        _ ≤ γ ^ p * ∑ y, K * μ y * g y ^ p := by
            gcongr with y
            exact hK σ y
        _ = _ := by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun y _ => by ring
    have hstep := rpow_le_mul_rpow (Finset.sum_nonneg fun s _ => mul_nonneg (hμ s)
      (Real.rpow_nonneg (abs_nonneg _) p)) (Finset.sum_nonneg fun y _ => mul_nonneg (hμ y)
      (Real.rpow_nonneg (hg y) p)) hγ0 hp hX fun hK0 => Finset.sum_eq_zero fun y _ => by
        have h1 := (Finset.sum_nonneg fun s _ => mul_nonneg (hμ s) (hM.1 s (σ s) y)).trans
          (hK σ y)
        have : μ y = 0 := le_antisymm (by nlinarith [hμ y]) (hμ y)
        rw [this, zero_mul]
    have hgV : ∑ y, μ y * g y ^ p = ∑ s, μ s * |Vs s - f s| ^ p :=
      Finset.sum_congr rfl fun y _ => by simp only [g]; rw [abs_sub_comm]
    have hmink := weighted_Lp_add_le hμ hp (u := fun s => bellman M γ f s - Vs s)
      (v := fun s => Vs s - f s)
    simp only [sub_add_sub_cancel] at hmink
    rw [hgV] at hstep
    calc _ ≤ _ := hmink
      _ ≤ γ * K ^ (1 / p) * (∑ s, μ s * |Vs s - f s| ^ p) ^ (1 / p) +
          (∑ s, μ s * |Vs s - f s| ^ p) ^ (1 / p) := by linarith
      _ = _ := by ring
  refine ⟨item1, fun W π πstar hgreedy hstar ν C hν hC hD F η hW f hf => ?_⟩
  have hb := (optimalValue_sub_policyValue_le_bellmanResidual hM hγ0 hγ1 hgreedy).2.1 p hp πstar
    hstar ν μ C 0 hν hμ hD
  simp only [sub_zero] at hb
  have hc : 0 ≤ 2 * γ / (1 - γ) * C ^ (1 / p) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg hC _)
  calc _ ≤ _ := hb
    _ ≤ 2 * γ / (1 - γ) * C ^ (1 / p) *
        ((∑ s, μ s * |bellman M γ f s - f s| ^ p) ^ (1 / p) + η) :=
        mul_le_mul_of_nonneg_left (hW f hf) hc
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [item1 f]) hc

end Cslib.Algorithms.Lean.MarkovDecision
