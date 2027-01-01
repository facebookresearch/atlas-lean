/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The value–advantage recursion

Learning a value $V$ and an advantage $A$ with a fixed policy $\mu$ as centre: for a map $T$ on
action-value functions that is Lipschitz with constant $\gamma \ge 0$ in the maximum norm and has a
fixed point, the value–advantage recursion $V_{t+1} = \mu T \tilde Q_t$, $A_{t+1} = T \tilde Q_t -
V_t$ with $\tilde Q_t = V_t + A_t - \mu A_t$ has geometric error bounds, with the rate $\gamma^t$,
relative to the value and the advantage of the fixed point relative to $\mu$.

* `valueAdvantage_recursion`: $\tilde Q_{t+1} = T \tilde Q_t$, the value error is at most $\gamma^t
  C$ and the advantage error after $t \ge 1$ steps at most $\gamma^{t-1}(1 + \gamma) C$, with $C =
  \|\tilde Q_0 - \hat Q\|_\infty$, and two bounds on $C$ by the initial errors.

## References

* [Y. Tang, R. Munos, M. Rowland and M. Valko, *VA-learning as a more efficient alternative to
  Q-learning* (§3.3, Theorem 1, p. 4; Appendix A, proof of Theorem 1,
  pp. 10–11)][tang2023valearning]
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.ValueAdvantage

open Finset

variable {S A : Type*} [Fintype S] [Fintype A]

-- Averaging over actions with probability weights does not increase the maximum distance.
private lemma dist_avg_le {μ : S → A → ℝ} (hμ0 : ∀ s a, 0 ≤ μ s a) (hμ1 : ∀ s, ∑ a, μ s a = 1)
    (Q Q' : S × A → ℝ) :
    dist (fun s => ∑ a, μ s a * Q (s, a)) (fun s => ∑ a, μ s a * Q' (s, a)) ≤ dist Q Q' := by
  refine (dist_pi_le_iff dist_nonneg).2 fun s => ?_
  rw [Real.dist_eq, ← sum_sub_distrib]
  calc |∑ a, (μ s a * Q (s, a) - μ s a * Q' (s, a))|
      ≤ ∑ a, |μ s a * Q (s, a) - μ s a * Q' (s, a)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, μ s a * dist Q Q' := sum_le_sum fun a _ => by
        rw [← mul_sub, abs_mul, abs_of_nonneg (hμ0 s a)]
        exact mul_le_mul_of_nonneg_left (by
          rw [← Real.dist_eq]; exact dist_le_pi_dist Q Q' (s, a)) (hμ0 s a)
    _ = dist Q Q' := by rw [← sum_mul, hμ1, one_mul]

-- Centring a function of the actions by `μ` multiplies its maximum by at most `2 (1 - m)`.
omit [Fintype S] in
private lemma abs_sub_avg_le {μ : S → A → ℝ} (hμ0 : ∀ s a, 0 ≤ μ s a)
    (hμ1 : ∀ s, ∑ a, μ s a = 1) {m : ℝ} (hm : ∀ s a, m ≤ μ s a) {X : S × A → ℝ} {B : ℝ}
    (hX : ∀ p, |X p| ≤ B) (s : S) (a : A) :
    |X (s, a) - ∑ b, μ s b * X (s, b)| ≤ 2 * (1 - m) * B := by
  classical
  have e : X (s, a) - ∑ b, μ s b * X (s, b) = ∑ b, μ s b * (X (s, a) - X (s, b)) := by
    have h1 : ∑ b, μ s b * (X (s, a) - X (s, b)) =
        (∑ b, μ s b) * X (s, a) - ∑ b, μ s b * X (s, b) := by
      rw [sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun b _ => by ring
    rw [h1, hμ1, one_mul]
  rw [e]
  calc |∑ b, μ s b * (X (s, a) - X (s, b))|
      ≤ ∑ b, μ s b * (if b = a then 0 else 2 * B) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
        rw [abs_mul, abs_of_nonneg (hμ0 s b)]
        refine mul_le_mul_of_nonneg_left ?_ (hμ0 s b)
        split_ifs with h
        · rw [h, sub_self, abs_zero]
        · calc |X (s, a) - X (s, b)| ≤ |X (s, a)| + |X (s, b)| := abs_sub _ _
            _ ≤ 2 * B := by linarith [hX (s, a), hX (s, b)]
    _ = 2 * B * (1 - μ s a) := by
        have : ∑ b, μ s b * (if b = a then 0 else 2 * B) =
            ∑ b, (2 * B * μ s b - if b = a then 2 * B * μ s b else 0) := by
          refine sum_congr rfl fun b _ => ?_
          split_ifs <;> ring
        rw [this, sum_sub_distrib, ← mul_sum, hμ1, sum_ite_eq']
        simp only [mem_univ, ↓reduceIte]
        ring
    _ ≤ 2 * (1 - m) * B := by
        nlinarith [hm s a, (abs_nonneg (X (s, a))).trans (hX (s, a))]


/-- **Geometric error bounds for the value–advantage recursion.** Let $S$ and $A$ be finite sets,
let $\mu(\cdot \mid s)$ be a probability vector on $A$ for every $s \in S$, and for a function $Q$
on $S \times A$ let $(\mu Q)(s) = \sum_a \mu(a \mid s) Q(s, a)$. Let $\gamma \ge 0$ and let $T$ be a
map on the real functions on $S \times A$ with $\|T Q - T Q'\|_\infty \le \gamma \|Q - Q'\|_\infty$
for all $Q, Q'$, where $\|\cdot\|_\infty$ is the maximum norm, and let $\hat Q$ satisfy $T \hat Q =
\hat Q$; let $\hat V = \mu \hat Q$ and $\hat A(s, a) = \hat Q(s, a) - \hat V(s)$. Let $V_t$ on $S$
and $A_t$ on $S \times A$ satisfy, for every $t$,

$$V_{t+1} = \mu T \tilde Q_t, \qquad A_{t+1}(s, a) = (T \tilde Q_t)(s, a) - V_t(s),$$

where $\tilde Q_t(s, a) = V_t(s) + A_t(s, a) - (\mu A_t)(s)$, and let
$C = \|\tilde Q_0 - \hat Q\|_\infty$. Then:

1. $\tilde Q_{t+1} = T \tilde Q_t$ for every $t$;
2. $\|V_t - \hat V\|_\infty \le \gamma^t C$ for every $t \ge 0$;
3. $\|A_{t+1} - \hat A\|_\infty \le \gamma^t (1 + \gamma) C$ for every $t \ge 0$;
4. if $\mu(a \mid s) \ge m$ for all $s$ and $a$, then
   $C \le \|V_0 - \hat V\|_\infty + 2 (1 - m) \|A_0 - \hat A\|_\infty$;
5. if $\mu A_0 = 0$, then $C \le \|V_0 - \hat V\|_\infty + \|A_0 - \hat A\|_\infty$.

The source states items 2 and 3 with $\|V_0 - \hat V\|_\infty + \|A_0 - \hat A\|_\infty$ in place of
$C$. That constant is used here only under the condition $\mu A_0 = 0$ of item 5, because the bound
of $C$ in the source's proof leaves out the term $\mu A_0$; without the condition, item 2 can fail
with that constant (see the tests), while the rate $\gamma^t$ is the same.

Source: [Y. Tang, R. Munos, M. Rowland and M. Valko, *VA-learning as a more efficient alternative to
Q-learning* (§3.3, Theorem 1, p. 4; Appendix A, proof of Theorem 1, pp. 10–11)][tang2023valearning],
by the argument of that proof. Derived here: items 4 and 5. -/
theorem valueAdvantage_recursion {μ : S → A → ℝ} (hμ0 : ∀ s a, 0 ≤ μ s a)
    (hμ1 : ∀ s, ∑ a, μ s a = 1) {γ : ℝ} (hγ : 0 ≤ γ) {T : (S × A → ℝ) → S × A → ℝ}
    (hT : ∀ Q Q', dist (T Q) (T Q') ≤ γ * dist Q Q') {Qh : S × A → ℝ} (hQh : T Qh = Qh)
    {Vh : S → ℝ} (hVh : ∀ s, Vh s = ∑ a, μ s a * Qh (s, a))
    {Ah : S × A → ℝ} (hAh : ∀ p, Ah p = Qh p - Vh p.1)
    {V : ℕ → S → ℝ} {Adv Qt : ℕ → S × A → ℝ}
    (hQt : ∀ t p, Qt t p = V t p.1 + Adv t p - ∑ b, μ p.1 b * Adv t (p.1, b))
    (hV : ∀ t s, V (t + 1) s = ∑ a, μ s a * T (Qt t) (s, a))
    (hA : ∀ t p, Adv (t + 1) p = T (Qt t) p - V t p.1) :
    (∀ t, Qt (t + 1) = T (Qt t)) ∧
    (∀ t, dist (V t) Vh ≤ γ ^ t * dist (Qt 0) Qh) ∧
    (∀ t, dist (Adv (t + 1)) Ah ≤ γ ^ t * (1 + γ) * dist (Qt 0) Qh) ∧
    (∀ m, (∀ s a, m ≤ μ s a) →
      dist (Qt 0) Qh ≤ dist (V 0) Vh + 2 * (1 - m) * dist (Adv 0) Ah) ∧
    ((∀ s, ∑ b, μ s b * Adv 0 (s, b) = 0) →
      dist (Qt 0) Qh ≤ dist (V 0) Vh + dist (Adv 0) Ah) := by
  -- The average of `Qt t` is `V t`.
  have havg : ∀ t s, ∑ a, μ s a * Qt t (s, a) = V t s := by
    intro t s
    simp only [hQt, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, ← sum_mul, hμ1,
      one_mul]
    ring
  have hstep : ∀ t, Qt (t + 1) = T (Qt t) := by
    intro t
    funext p
    have : ∑ b, μ p.1 b * (T (Qt t) (p.1, b) - V t p.1) =
        ∑ b, μ p.1 b * T (Qt t) (p.1, b) - V t p.1 := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hμ1, one_mul]
    rw [hQt, hV]
    simp only [hA]
    rw [this]
    ring
  have hQ : ∀ t, dist (Qt t) Qh ≤ γ ^ t * dist (Qt 0) Qh := by
    intro t
    induction t with
    | zero => rw [pow_zero, one_mul]
    | succ t ih =>
      rw [hstep, pow_succ]
      calc dist (T (Qt t)) Qh = dist (T (Qt t)) (T Qh) := by rw [hQh]
        _ ≤ γ * dist (Qt t) Qh := hT _ _
        _ ≤ γ * (γ ^ t * dist (Qt 0) Qh) := mul_le_mul_of_nonneg_left ih hγ
        _ = γ ^ t * γ * dist (Qt 0) Qh := by ring
  have hVt : ∀ t, dist (V t) Vh ≤ γ ^ t * dist (Qt 0) Qh := by
    intro t
    have e1 : V t = fun s => ∑ a, μ s a * Qt t (s, a) := funext fun s => (havg t s).symm
    have e2 : Vh = fun s => ∑ a, μ s a * Qh (s, a) := funext hVh
    rw [e1, e2]
    exact (dist_avg_le hμ0 hμ1 _ _).trans (hQ t)
  -- The decomposition of the initial error.
  have hAvg : ∀ s, ∑ b, μ s b * Ah (s, b) = 0 := by
    intro s
    simp only [hAh, mul_sub, sum_sub_distrib, ← sum_mul, hμ1, one_mul, ← hVh, sub_self]
  have hdec : ∀ p, Qt 0 p - Qh p = (V 0 p.1 - Vh p.1) + ((Adv 0 p - Ah p) -
      ∑ b, μ p.1 b * (Adv 0 (p.1, b) - Ah (p.1, b))) := by
    intro p
    rw [hQt, show Qh p = Vh p.1 + Ah p by rw [hAh]; ring]
    simp only [mul_sub, sum_sub_distrib, hAvg, sub_zero]
    ring
  have hVp : ∀ s, |V 0 s - Vh s| ≤ dist (V 0) Vh := fun s => by
    rw [← Real.dist_eq]; exact dist_le_pi_dist (V 0) Vh s
  refine ⟨hstep, hVt, fun t => ?_, fun m hm => ?_, fun h0 => ?_⟩
  · refine (dist_pi_le_iff (by positivity)).2 fun p => ?_
    rw [Real.dist_eq, hA, hAh, ← hstep]
    have h1 : |Qt (t + 1) p - Qh p| ≤ γ ^ (t + 1) * dist (Qt 0) Qh := by
      rw [← Real.dist_eq]; exact (dist_le_pi_dist _ _ p).trans (hQ (t + 1))
    have h2 : |V t p.1 - Vh p.1| ≤ γ ^ t * dist (Qt 0) Qh := by
      rw [← Real.dist_eq]; exact (dist_le_pi_dist _ _ p.1).trans (hVt t)
    calc |Qt (t + 1) p - V t p.1 - (Qh p - Vh p.1)|
        = |(Qt (t + 1) p - Qh p) - (V t p.1 - Vh p.1)| := by ring_nf
      _ ≤ |Qt (t + 1) p - Qh p| + |V t p.1 - Vh p.1| := abs_sub _ _
      _ ≤ γ ^ (t + 1) * dist (Qt 0) Qh + γ ^ t * dist (Qt 0) Qh := add_le_add h1 h2
      _ = γ ^ t * (1 + γ) * dist (Qt 0) Qh := by ring
  · rcases isEmpty_or_nonempty (S × A) with hE | ⟨⟨s₀, a₀⟩⟩
    · have h1 : Qt 0 = Qh := Subsingleton.elim _ _
      have h2 : Adv 0 = Ah := Subsingleton.elim _ _
      rw [h1, h2, dist_self, dist_self, mul_zero, add_zero]
      exact dist_nonneg
    have hm1 : m ≤ 1 := (hm s₀ a₀).trans (by
      rw [← hμ1 s₀]; exact single_le_sum (fun b _ => hμ0 s₀ b) (mem_univ a₀))
    refine (dist_pi_le_iff (add_nonneg dist_nonneg
      (mul_nonneg (by linarith) dist_nonneg))).2 fun p => ?_
    obtain ⟨s, a⟩ := p
    rw [Real.dist_eq, hdec]
    have hc := abs_sub_avg_le hμ0 hμ1 hm (X := fun q => Adv 0 q - Ah q)
      (B := dist (Adv 0) Ah) (fun q => by
        rw [← Real.dist_eq]; exact dist_le_pi_dist (Adv 0) Ah q) s a
    exact (abs_add_le _ _).trans (add_le_add (hVp s) hc)
  · refine (dist_pi_le_iff (add_nonneg dist_nonneg dist_nonneg)).2 fun p => ?_
    obtain ⟨s, a⟩ := p
    rw [Real.dist_eq, hdec]
    have hz : ∑ b, μ s b * (Adv 0 (s, b) - Ah (s, b)) = 0 := by
      simp only [mul_sub, sum_sub_distrib, h0, hAvg, sub_self]
    rw [hz, sub_zero]
    have hA0 : |Adv 0 (s, a) - Ah (s, a)| ≤ dist (Adv 0) Ah := by
      rw [← Real.dist_eq]; exact dist_le_pi_dist (Adv 0) Ah (s, a)
    exact (abs_add_le _ _).trans (add_le_add (hVp s) hA0)

end Cslib.Algorithms.Lean.MarkovDecision.ValueAdvantage
