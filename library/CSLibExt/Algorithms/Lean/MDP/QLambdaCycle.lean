/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.QBellman
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Cycles of Q*(λ) for a behavior close to greedy

The expected updates of $Q^*(\lambda)$ with full steps, $Q_{k+1} = Q_k + (I - \lambda\gamma
P^{\mu_k})^{-1}(TQ_k - Q_k)$, converge to the optimal action value $Q^*$ when each behavior $\mu_k$
puts mass at least $1 - \delta$ on the greedy actions of $Q_k$, with $\delta > 0$ and $\gamma(1 +
\lambda(\delta + \sqrt\delta)) < 1$ (`QLambdaControl`). With $\sigma = (1 -
\gamma)/(\lambda\gamma)$, this module shows that the condition is sharp up to lower-order terms in
$\delta$.

* `qLambda_cycle`: for $0 < \gamma < 1$, $0 < \lambda \le 1$ and $\sigma^2/(1 + \sigma) < \delta \le
  1/2$ there are processes and behaviors with greedy mass at least $1 - \delta$ on which the full
  steps are periodic and stay at distance $\gamma$ from $Q^*$.

## Implementation notes

The process lives on the cycle $\mathbb{Z}/n$ with the actions "move" ($i \mapsto i - 1$,
reward $0$), "stay" (reward $-s$) and "back" ($i \mapsto i - 2$, reward $-1$), so that
$Q^*(i, b)$ is the reward of $b$. The iterates are
$Q_k(i, b) = r(b) + \gamma \varphi(i - k + 1 - o(b))$, where $o(b)$ is the shift of $b$ and
$\varphi$ a fixed profile on $\mathbb{Z}/n$: the error profile moves by one state at each step.
The equation of the correction then reduces to one identity for each relative state.

## References

* A. Harutyunyan, M. G. Bellemare, T. Stepleton and R. Munos, *Q(λ) with Off-Policy Corrections*
  (§5, (10), p. 7; §8, p. 13)
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.QLambdaCycle

open Finset

variable {n : ℕ}

-- The shift of each action: "move" goes one state down, "stay" stays, "back" goes two down.
private def off (n : ℕ) : Fin 3 → ZMod n := ![1, 0, 2]

-- The rewards of "move", "stay" and "back".
private noncomputable def rew (s : ℝ) : Fin 3 → ℝ := ![0, -s, -1]

-- The error profile: `-1` at `0` and `κ ^ (j - 1) φ₁` elsewhere.
private noncomputable def phi (n : ℕ) (κ φ₁ : ℝ) (j : ZMod n) : ℝ :=
  if j = 0 then -1 else κ ^ (j.val - 1) * φ₁

-- The action values in the frame that moves with the iteration.
private noncomputable def pv (n : ℕ) (γ s κ φ₁ : ℝ) (j : ZMod n) (a : Fin 3) : ℝ :=
  rew s a + γ * phi n κ φ₁ (j - off n a)

-- The process on the cycle `ZMod n`.
private noncomputable def cyc (n : ℕ) (s : ℝ) : MDP (ZMod n) (Fin 3) ℝ :=
  ⟨fun _ a => rew s a, fun i a y => if y = i - off n a then 1 else 0⟩

-- The behavior in the moving frame: "stay" at `0`, mostly "move" with some "back" at `1`, and
-- "move" elsewhere.
private noncomputable def murel (n : ℕ) (δ : ℝ) (j : ZMod n) : Fin 3 → ℝ :=
  if j = 0 then ![0, 1, 0] else if j = 1 then ![1 - δ, 0, δ] else ![1, 0, 0]

-- The maximum over three actions.
private lemma sup'_fin3 (f : Fin 3 → ℝ) :
    univ.sup' univ_nonempty f = max (max (f 0) (f 1)) (f 2) := by
  apply le_antisymm
  · exact sup'_le _ _ fun b _ => by
      fin_cases b <;> simp
  · exact max_le (max_le (le_sup' f (mem_univ _)) (le_sup' f (mem_univ _)))
      (le_sup' f (mem_univ _))

-- Sums against the deterministic transitions of the process.
private lemma sum_prob [NeZero n] (s : ℝ) (i : ZMod n) (a : Fin 3) (f : ZMod n → ℝ) :
    ∑ y, (cyc n s).prob i a y * f y = f (i - off n a) := by
  simp only [cyc, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]

-- The profile is `-1` at `0`.
private lemma phi_zero (κ φ₁ : ℝ) : phi n κ φ₁ 0 = -1 := by simp [phi]

-- The profile is `φ₁` at `1`.
private lemma phi_one (hn : 2 ≤ n) (κ φ₁ : ℝ) : phi n κ φ₁ 1 = φ₁ := by
  have : Fact (1 < n) := ⟨by omega⟩
  simp [phi, ZMod.val_one]

-- The profile is `κ ^ (n - 2) φ₁` at `-1`.
private lemma phi_neg_one (hn : 2 ≤ n) (κ φ₁ : ℝ) :
    phi n κ φ₁ (-1) = κ ^ (n - 2) * φ₁ := by
  have : Fact (1 < n) := ⟨by omega⟩
  have h1 : (-1 : ZMod n) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have hv : (-1 : ZMod n).val = n - 1 := by
    have e : (-1 : ZMod n) = ((n - 1 : ℕ) : ZMod n) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self]
      simp
    rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  simp only [phi, h1, ↓reduceIte, hv]
  congr 2

-- Along the profile, each step away from `0` multiplies by `κ`.
private lemma phi_succ [NeZero n] (κ φ₁ : ℝ) {j : ZMod n} (hj : j ≠ 0) (hj1 : j + 1 ≠ 0) :
    phi n κ φ₁ (j + 1) = κ * phi n κ φ₁ j := by
  have hv0 : j.val ≠ 0 := fun h => hj ((ZMod.val_eq_zero j).1 h)
  have hcast : j + 1 = ((j.val + 1 : ℕ) : ZMod n) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  have hlt : j.val + 1 < n := by
    by_contra h
    have hjv : j.val + 1 = n := by have := ZMod.val_lt j; omega
    exact hj1 (by rw [hcast, hjv, ZMod.natCast_self])
  have hv : (j + 1).val = j.val + 1 := by
    rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  simp only [phi, hj, hj1, ↓reduceIte, hv]
  rw [show j.val + 1 - 1 = (j.val - 1) + 1 by omega, pow_succ]
  ring

-- Away from `0` the profile is at least `φ₁`.
private lemma phi_ge (κ φ₁ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hφ0 : φ₁ ≤ 0) {j : ZMod n}
    (hj : j ≠ 0) : φ₁ ≤ phi n κ φ₁ j := by
  simp only [phi, hj, ↓reduceIte]
  nlinarith [pow_le_one₀ hκ0 hκ1 (n := j.val - 1), pow_nonneg hκ0 (j.val - 1)]

-- The profile is nonpositive.
private lemma phi_le (κ φ₁ : ℝ) (hκ0 : 0 ≤ κ) (hφ0 : φ₁ ≤ 0) (j : ZMod n) :
    phi n κ φ₁ j ≤ 0 := by
  unfold phi
  split_ifs
  · norm_num
  · exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hκ0 _) hφ0

-- The profile is at least `-1`.
private lemma phi_ge_neg_one (κ φ₁ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hφ0 : φ₁ ≤ 0)
    (hφ1 : -1 ≤ φ₁) (j : ZMod n) : -1 ≤ phi n κ φ₁ j := by
  by_cases hj : j = 0
  · rw [hj, phi_zero]
  · linarith [phi_ge κ φ₁ hκ0 hκ1 hφ0 hj]

-- The value of "move" in the moving frame.
private lemma pv_move (γ s κ φ₁ : ℝ) (j : ZMod n) :
    pv n γ s κ φ₁ j 0 = γ * phi n κ φ₁ (j - 1) := by simp [pv, rew, off]

-- The value of "stay" in the moving frame.
private lemma pv_stay (γ s κ φ₁ : ℝ) (j : ZMod n) :
    pv n γ s κ φ₁ j 1 = -s + γ * phi n κ φ₁ j := by simp [pv, rew, off]

-- The value of "back" in the moving frame.
private lemma pv_back (γ s κ φ₁ : ℝ) (j : ZMod n) :
    pv n γ s κ φ₁ j 2 = -1 + γ * phi n κ φ₁ (j - 2) := by simp [pv, rew, off]

-- At `1`, "stay" is greedy.
private lemma pv_le_one (hn : 2 ≤ n) {γ s κ φ₁ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hκ0 : 0 ≤ κ) (hφ0 : φ₁ ≤ 0) (hS : -γ ≤ -s + γ * φ₁) (b : Fin 3) :
    pv n γ s κ φ₁ 1 b ≤ pv n γ s κ φ₁ 1 1 := by
  rw [pv_stay, phi_one hn]
  fin_cases b
  · simp only [Fin.zero_eta, Fin.isValue]
    rw [pv_move, sub_self, phi_zero]
    linarith
  · simp only [Fin.mk_one, Fin.isValue]
    rw [pv_stay, phi_one hn]
  · simp only [Fin.reduceFinMk, Fin.isValue]
    rw [pv_back]
    have := phi_le (n := n) κ φ₁ hκ0 hφ0 (1 - 2)
    nlinarith

-- Away from `1`, "move" is greedy.
private lemma pv_le_move [NeZero n] {γ s κ φ₁ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hφ0 : φ₁ ≤ 0) (hφ1 : -1 ≤ φ₁) (hs : 0 ≤ s)
    (hK : γ * (1 - κ) * -φ₁ ≤ s) {j : ZMod n} (hj : j ≠ 1) (b : Fin 3) :
    pv n γ s κ φ₁ j b ≤ pv n γ s κ φ₁ j 0 := by
  have hm := phi_ge_neg_one (n := n) κ φ₁ hκ0 hκ1 hφ0 hφ1 (j - 1)
  rw [pv_move]
  fin_cases b
  · simp only [Fin.zero_eta, Fin.isValue]
    rw [pv_move]
  · simp only [Fin.mk_one, Fin.isValue]
    rw [pv_stay]
    by_cases hj0 : j = 0
    · rw [hj0, phi_zero]
      rw [hj0] at hm
      nlinarith
    · have hj1 : j - 1 ≠ 0 := fun h => hj (sub_eq_zero.1 h)
      have hsucc := phi_succ (n := n) κ φ₁ hj1 (by rwa [sub_add_cancel])
      rw [sub_add_cancel] at hsucc
      rw [hsucc]
      have hge := phi_ge (n := n) κ φ₁ hκ0 hκ1 hφ0 hj1
      have h1 : γ * (1 - κ) * -phi n κ φ₁ (j - 1) ≤ γ * (1 - κ) * -φ₁ :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hγ0 (by linarith))
      nlinarith
  · simp only [Fin.reduceFinMk, Fin.isValue]
    rw [pv_back]
    have := phi_le (n := n) κ φ₁ hκ0 hφ0 (j - 2)
    nlinarith

-- The equation of the correction in the moving frame, at every relative state `j`.
private lemma rel_eq [NeZero n] (hn : 2 ≤ n) {γ lam δ s κ φ₁ σ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hφ0 : φ₁ ≤ 0) (hφ1 : -1 ≤ φ₁) (hs0 : 0 ≤ s)
    (hS : -γ ≤ -s + γ * φ₁) (hK : γ * (1 - κ) * -φ₁ ≤ s)
    (hφeq : φ₁ * (1 + σ - δ - δ * κ ^ (n - 2)) = -(1 - 2 * δ))
    (hσ : σ * (lam * γ) = 1 - γ) (hκ : κ * (lam * γ + 1 - γ) = lam * γ)
    (hs : s = 1 - lam * γ + γ * (1 - lam) * φ₁) (j : ZMod n) :
    phi n κ φ₁ j = univ.sup' univ_nonempty (pv n γ s κ φ₁ (j + 1)) +
      lam * ∑ b, murel n δ j b * (pv n γ s κ φ₁ j b - pv n γ s κ φ₁ (j + 1) b) := by
  have : Fact (1 < n) := ⟨by omega⟩
  have hV1 : univ.sup' univ_nonempty (pv n γ s κ φ₁ 1) = pv n γ s κ φ₁ 1 1 :=
    le_antisymm (sup'_le _ _ fun b _ => pv_le_one hn hγ0 hγ1 hκ0 hφ0 hS b)
      (le_sup' _ (mem_univ 1))
  have hV : ∀ j' : ZMod n, j' ≠ 1 →
      univ.sup' univ_nonempty (pv n γ s κ φ₁ j') = pv n γ s κ φ₁ j' 0 := fun j' hj' =>
    le_antisymm (sup'_le _ _ fun b _ => pv_le_move hγ0 hγ1 hκ0 hκ1 hφ0 hφ1 hs0 hK hj' b)
      (le_sup' _ (mem_univ 0))
  by_cases hj0 : j = 0
  · subst hj0
    rw [zero_add, hV1, Fin.sum_univ_three]
    simp only [murel, ↓reduceIte, pv_move, pv_stay, pv_back, phi_zero, phi_one hn]
    simp only [Fin.isValue, Matrix.cons_val_zero, zero_sub, sub_self, zero_mul,
      Matrix.cons_val_one, mul_neg, mul_one, add_sub_add_left_eq_sub, one_mul, zero_add,
      Matrix.cons_val, add_zero]
    rw [hs]
    ring
  by_cases hj1 : j = 1
  · subst hj1
    have h11 : (1 : ZMod n) + 1 ≠ 1 := by
      intro h
      exact one_ne_zero (by linear_combination h)
    rw [hV _ h11, Fin.sum_univ_three]
    have e1 : (1 : ZMod n) + 1 - 1 = 1 := by ring
    have e2 : (1 : ZMod n) - 2 = -1 := by ring
    have e3 : (1 : ZMod n) + 1 - 2 = 0 := by ring
    simp only [murel, one_ne_zero, ↓reduceIte, pv_move, pv_stay, pv_back, sub_self, e1, e2,
      e3, phi_zero, phi_one hn, phi_neg_one hn]
    simp
    linear_combination (lam * γ) * hφeq - φ₁ * hσ
  · have hj' : j + 1 ≠ 1 := fun h => hj0 (by linear_combination h)
    rw [hV _ hj', Fin.sum_univ_three]
    have hjm : j - 1 ≠ 0 := fun h => hj1 (sub_eq_zero.1 h)
    have hsucc := phi_succ (n := n) κ φ₁ hjm (by rwa [sub_add_cancel])
    rw [sub_add_cancel] at hsucc
    simp only [murel, hj0, hj1, ↓reduceIte, pv_move, pv_stay, pv_back, add_sub_cancel_right]
    simp only [Fin.isValue, Matrix.cons_val_zero, one_mul, Matrix.cons_val_one,
      add_sub_add_left_eq_sub, zero_mul, add_zero, Matrix.cons_val]
    rw [hsucc]
    linear_combination phi n κ φ₁ (j - 1) * hκ

-- Uniqueness of the correction: two solutions of the same equation coincide.
private lemma eq_of_resolvent {S A : Type*} [Fintype S] [Fintype A] {M : MDP S A ℝ}
    (hM : M.Stochastic) {μ : S → A → ℝ} (hμ0 : ∀ y b, 0 ≤ μ y b) (hμ1 : ∀ y, ∑ b, μ y b = 1)
    {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l < 1) {F D D' : S × A → ℝ}
    (hD : ∀ p, D p = F p + l * ∑ y, M.prob p.1 p.2 y * ∑ b, μ y b * D (y, b))
    (hD' : ∀ p, D' p = F p + l * ∑ y, M.prob p.1 p.2 y * ∑ b, μ y b * D' (y, b)) :
    D = D' := by
  rcases isEmpty_or_nonempty (S × A) with h | ⟨⟨p⟩⟩
  · funext q; exact (IsEmpty.false q).elim
  obtain ⟨p₀, -, hp₀⟩ := exists_max_image univ (fun q => |D q - D' q|) ⟨p, mem_univ p⟩
  have hbound : ∀ q, |D q - D' q| ≤ l * |D p₀ - D' p₀| := by
    intro q
    have e : D q - D' q = l * ∑ y, M.prob q.1 q.2 y * ∑ b, μ y b * (D (y, b) - D' (y, b)) := by
      rw [hD q, hD' q]
      simp only [mul_sub, sum_sub_distrib]
      ring
    rw [e, abs_mul, abs_of_nonneg hl0]
    refine mul_le_mul_of_nonneg_left ?_ hl0
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ y, |M.prob q.1 q.2 y * ∑ b, μ y b * (D (y, b) - D' (y, b))|
        ≤ ∑ y, M.prob q.1 q.2 y * |D p₀ - D' p₀| := sum_le_sum fun y _ => by
          rw [abs_mul, abs_of_nonneg (hM.1 _ _ _)]
          refine mul_le_mul_of_nonneg_left ?_ (hM.1 _ _ _)
          refine (abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ b, |μ y b * (D (y, b) - D' (y, b))| ≤ ∑ b, μ y b * |D p₀ - D' p₀| :=
                sum_le_sum fun b _ => by
                  rw [abs_mul, abs_of_nonneg (hμ0 y b)]
                  exact mul_le_mul_of_nonneg_left (hp₀ _ (mem_univ _)) (hμ0 y b)
            _ = |D p₀ - D' p₀| := by rw [← sum_mul, hμ1, one_mul]
      _ = |D p₀ - D' p₀| := by rw [← sum_mul, hM.2, one_mul]
  have h0 : |D p₀ - D' p₀| = 0 := by
    have := hbound p₀
    have := abs_nonneg (D p₀ - D' p₀)
    nlinarith
  funext q
  have := (hp₀ q (mem_univ q)).trans h0.le
  have := abs_nonneg (D q - D' q)
  have : |D q - D' q| = 0 := by linarith
  linarith [abs_eq_zero.1 this]

/-- **The full steps of Q*(λ) can cycle for a behavior close to greedy.** Let $0 < \gamma < 1$,
$0 < \lambda \le 1$ and $0 \le \delta \le 1/2$, and let $\sigma = (1 - \gamma)/(\lambda\gamma)$ and
$\kappa = 1/(1 + \sigma)$. For a Markov decision process with rewards $r(s, b)$ and transition
probabilities $P(y \mid s, b)$, let
$(TQ)(s, b) = r(s, b) + \gamma \sum_y P(y \mid s, b) \max_{b'} Q(y, b')$ be its optimality
operator, $Q^*$ the fixed point of $T$ and $\|\cdot\|$ the maximum norm over the pairs. For
behaviors $\mu_k$, giving a probability vector $\mu_k(\cdot \mid y)$ on the actions for every
state $y$ and every $k \ge 0$, call $(Q_k)$ a sequence of full steps from $Q_0$ if
$Q_{k+1} = Q_k + D_k$ for every $k$, where
$$D_k(s, b) = (TQ_k)(s, b) - Q_k(s, b) +
  \lambda\gamma \sum_y P(y \mid s, b) \sum_{b'} \mu_k(b' \mid y)\, D_k(y, b')$$
for every pair $(s, b)$. Then:

1. for every $n \ge 2$ with $\sigma^2 \le \delta(1 + \sigma - (1 - \sigma)\kappa^{n-2})$, there
   are a process with $n$ states and $3$ actions, rewards in $[-1, 0]$ and transition
   probabilities in $\{0, 1\}$, behaviors $\mu_k$ and action values $Q_0$ such that a sequence
   of full steps from $Q_0$ exists, and every such sequence satisfies, for every $k$: $\mu_k$
   puts mass at least $1 - \delta$ on the actions $b$ with $Q_k(y, b) = \max_{b'} Q_k(y, b')$ at
   every state $y$, $Q_{k+n} = Q_k$, and $\|Q_k - Q^*\| = \gamma$;
2. if $\sigma^2/(1 + \sigma) < \delta$, then some $n \ge 2$ satisfies
   $\sigma^2 \le \delta(1 + \sigma - (1 - \sigma)\kappa^{n-2})$.

Source: derived here. The operator whose expected updates are iterated is from A. Harutyunyan, M. G.
Bellemare, T. Stepleton and R. Munos, *Q(λ) with Off-Policy Corrections* (§5, (10), p. 7). -/
theorem qLambda_cycle {γ lam δ σ κ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) (hσ : σ = (1 - γ) / (lam * γ))
    (hκ : κ = 1 / (1 + σ)) :
    (∀ (n : ℕ) [NeZero n], 2 ≤ n → σ ^ 2 ≤ δ * (1 + σ - (1 - σ) * κ ^ (n - 2)) →
      ∃ (M : MDP (ZMod n) (Fin 3) ℝ) (hM : M.Stochastic) (μ : ℕ → ZMod n → Fin 3 → ℝ)
        (Q₀ : ZMod n × Fin 3 → ℝ),
        (∀ i a, -1 ≤ M.reward i a ∧ M.reward i a ≤ 0) ∧
        (∀ i a y, M.prob i a y = 0 ∨ M.prob i a y = 1) ∧
        (∀ k y b, 0 ≤ μ k y b) ∧ (∀ k y, ∑ b, μ k y b = 1) ∧
        (∃ Q D : ℕ → ZMod n × Fin 3 → ℝ, Q 0 = Q₀ ∧
          (∀ k p, D k p = qBellman M γ (Q k) p - Q k p +
            lam * γ * ∑ y, M.prob p.1 p.2 y * ∑ b, μ k y b * D k (y, b)) ∧
          ∀ k p, Q (k + 1) p = Q k p + D k p) ∧
        ∀ Q D : ℕ → ZMod n × Fin 3 → ℝ, Q 0 = Q₀ →
          (∀ k p, D k p = qBellman M γ (Q k) p - Q k p +
            lam * γ * ∑ y, M.prob p.1 p.2 y * ∑ b, μ k y b * D k (y, b)) →
          (∀ k p, Q (k + 1) p = Q k p + D k p) →
          (∀ k y, 1 - δ ≤ ∑ b ∈ univ.filter (fun b => Q k (y, b) = qMax (Q k) y), μ k y b) ∧
          (∀ k, Q (k + n) = Q k) ∧
          ∀ k, dist (Q k) (optimalQ M γ hM hγ0.le hγ1) = γ) ∧
    (σ ^ 2 / (1 + σ) < δ → ∃ n, 2 ≤ n ∧ σ ^ 2 ≤ δ * (1 + σ - (1 - σ) * κ ^ (n - 2))) := by
  set L := lam * γ with hL
  have hL0 : 0 < L := mul_pos hlam0 hγ0
  have hL1 : L < 1 := by nlinarith
  have hσ0 : 0 < σ := by rw [hσ]; exact div_pos (by linarith) hL0
  have hσL : σ * L = 1 - γ := by rw [hσ]; field_simp
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hκ1 : κ < 1 := by rw [hκ, div_lt_one (by linarith)]; linarith
  have hLσ : L + 1 - γ = L * (1 + σ) := by linear_combination -hσL
  have hκL : κ * (L + 1 - γ) = L := by
    rw [hκ, hLσ]
    field_simp
  have hLc : 0 < L + 1 - γ := by linarith
  have hκ' : κ = L / (L + 1 - γ) := by
    rw [eq_div_iff hLc.ne']
    exact hκL
  have hσ' : σ = (1 - γ) / L := hσ
  refine ⟨fun n _ hn hcond => ?_, fun hδ => ?_⟩
  · have : Fact (1 < n) := ⟨by omega⟩
    set K := κ ^ (n - 2) with hK
    have hK0 : 0 ≤ K := pow_nonneg hκ0.le _
    have hK1 : K ≤ 1 := pow_le_one₀ hκ0.le hκ1.le
    set den := 1 + σ - δ - δ * K with hden
    have hden0 : 0 < den := by nlinarith
    set φ₁ := -(1 - 2 * δ) / den with hφ₁
    have hφeq : φ₁ * den = -(1 - 2 * δ) := by rw [hφ₁]; field_simp
    have hφ0 : φ₁ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hden0.le
    have hx : -φ₁ ≤ 1 - σ := by
      have h1 : (1 - σ) * den - (1 - 2 * δ) = δ * (1 + σ - (1 - σ) * K) - σ ^ 2 := by
        rw [hden]; ring
      have h2 : -φ₁ = (1 - 2 * δ) / den := by rw [hφ₁]; ring
      rw [h2, div_le_iff₀ hden0]
      linarith
    have hφ1 : -1 ≤ φ₁ := by linarith
    set s := 1 - L + γ * (1 - lam) * φ₁ with hs
    have hγl : 0 ≤ γ * (1 - lam) := mul_nonneg hγ0.le (by linarith)
    have hs0 : 1 - γ ≤ s := by nlinarith
    have hs1 : s ≤ 1 := by nlinarith
    have hS : -γ ≤ -s + γ * φ₁ := by
      have : -s + γ * φ₁ + γ = L * (1 - σ + φ₁) := by rw [hs]; linear_combination hσL
      nlinarith
    have hKey : γ * (1 - κ) * -φ₁ ≤ s := by
      have hE : 1 - L - (1 - σ) * (γ * (1 - lam) + γ * (1 - κ)) =
          2 * (1 - γ) ^ 2 * γ / (L * (L + 1 - γ)) := by
        rw [hκ', hσ']
        field_simp
        rw [hL]
        ring
      have hE0 : 0 ≤ 2 * (1 - γ) ^ 2 * γ / (L * (L + 1 - γ)) := by
        apply div_nonneg (by positivity) (mul_nonneg hL0.le (by linarith))
      have hslope : 0 ≤ (1 - σ + φ₁) * (γ * (1 - lam) + γ * (1 - κ)) :=
        mul_nonneg (by linarith) (add_nonneg hγl (mul_nonneg hγ0.le (by linarith)))
      rw [hs]
      nlinarith
    have hrel := rel_eq (n := n) (lam := lam) (δ := δ) (σ := σ) hn hγ0.le hγ1.le hκ0.le hκ1.le
      hφ0 hφ1 (by linarith) hS hKey hφeq hσL hκL rfl
    -- The process, the behaviors and the orbit.
    set M := cyc n s with hMdef
    have hM : M.Stochastic := ⟨fun i a y => by simp only [hMdef, cyc]; split_ifs <;> norm_num,
      fun i a => by simp [hMdef, cyc]⟩
    set μ : ℕ → ZMod n → Fin 3 → ℝ := fun k y => murel n δ (y - k) with hμ
    have hμ0 : ∀ k y b, 0 ≤ μ k y b := fun k y b => by
      simp only [hμ, murel]
      split_ifs <;> fin_cases b <;> simp <;> linarith
    have hμ1 : ∀ k y, ∑ b, μ k y b = 1 := fun k y => by
      simp only [hμ, murel]
      split_ifs <;> simp [Fin.sum_univ_three]
    set P : ℕ → ZMod n × Fin 3 → ℝ := fun k q => pv n γ s κ φ₁ (q.1 - k + 1) q.2 with hP
    set Qs : ZMod n × Fin 3 → ℝ := fun q => rew s q.2 with hQs
    have hqMaxQs : ∀ y, qMax Qs y = 0 := fun y => by
      have e : qMax Qs y = max (max (rew s 0) (rew s 1)) (rew s 2) := sup'_fin3 _
      rw [e]
      simp only [rew, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [max_eq_left (by linarith [le_max_left (0 : ℝ) (-s)]), max_eq_left (by linarith)]
    have hopt : optimalQ M γ hM hγ0.le hγ1 = Qs := by
      refine (eq_optimalQ_of_qBellman_eq hM hγ0.le hγ1 (funext fun q => ?_)).symm
      change qValue M γ (qMax Qs) q.1 q.2 = Qs q
      simp only [qValue]
      rw [hMdef, sum_prob, hqMaxQs, mul_zero, add_zero]
      rfl
    -- The correction of the orbit solves the equation.
    have hstepD : ∀ k q, P (k + 1) q - P k q = qBellman M γ (P k) q - P k q +
        L * ∑ y, M.prob q.1 q.2 y * ∑ b, μ k y b * (P (k + 1) (y, b) - P k (y, b)) := by
      intro k q
      obtain ⟨i, a⟩ := q
      have hqB : qBellman M γ (P k) (i, a) = rew s a +
          γ * univ.sup' univ_nonempty (pv n γ s κ φ₁ (i - off n a - k + 1)) := by
        change qValue M γ (qMax (P k)) i a = _
        simp only [qValue, hMdef, sum_prob, qMax, hP]
        rfl
      rw [hqB, hMdef, sum_prob]
      have e1 : ∀ b, P (k + 1) (i - off n a, b) = pv n γ s κ φ₁ (i - off n a - k) b := by
        intro b
        simp only [hP]
        congr 1
        push_cast
        ring
      have e2 : ∀ b, P k (i - off n a, b) = pv n γ s κ φ₁ (i - off n a - k + 1) b :=
        fun b => rfl
      simp only [e1, e2, hμ]
      have e3 : P (k + 1) (i, a) = rew s a + γ * phi n κ φ₁ (i - off n a - k) := by
        simp only [hP, pv]
        congr 3
        push_cast
        ring
      rw [e3]
      have h := hrel (i - off n a - k)
      rw [h]
      ring
    have hV1 : univ.sup' univ_nonempty (pv n γ s κ φ₁ 1) = pv n γ s κ φ₁ 1 1 :=
      le_antisymm (sup'_le _ _ fun b _ => pv_le_one hn hγ0.le hγ1.le hκ0.le hφ0 hS b)
        (le_sup' _ (mem_univ 1))
    have hV : ∀ j' : ZMod n, j' ≠ 1 →
        univ.sup' univ_nonempty (pv n γ s κ φ₁ j') = pv n γ s κ φ₁ j' 0 := fun j' hj' =>
      le_antisymm (sup'_le _ _ fun b _ =>
          pv_le_move hγ0.le hγ1.le hκ0.le hκ1.le hφ0 hφ1 (by linarith) hKey hj' b)
        (le_sup' _ (mem_univ 0))
    refine ⟨M, hM, μ, P 0, fun i a => ?_, fun i a y => ?_, hμ0, hμ1,
      ⟨P, fun k q => P (k + 1) q - P k q, rfl, hstepD, fun k q => by ring⟩,
      fun Q D hQ0 hD hQ => ?_⟩
    · change -1 ≤ rew s a ∧ rew s a ≤ 0
      fin_cases a <;> simp only [rew, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] <;> constructor <;> linarith
    · simp only [hMdef, cyc]
      split_ifs <;> simp
    -- Every run from the start follows the orbit.
    have hQP : ∀ k, Q k = P k := by
      intro k
      induction k with
      | zero => exact hQ0
      | succ k ih =>
        have hDk : D k = fun q => P (k + 1) q - P k q := by
          refine eq_of_resolvent hM (hμ0 k) (hμ1 k) hL0.le hL1
            (F := fun q => qBellman M γ (P k) q - P k q) (fun q => ?_) (fun q => hstepD k q)
          rw [hD k q, ih]
        funext q
        rw [hQ k q, ih, hDk]
        ring
    refine ⟨fun k y => ?_, fun k => ?_, fun k => ?_⟩
    · rw [hQP k]
      have hq : qMax (P k) y = univ.sup' univ_nonempty (pv n γ s κ φ₁ (y - k + 1)) := rfl
      have hnn : ∀ b ∈ univ.filter (fun b => P k (y, b) = qMax (P k) y), 0 ≤ μ k y b :=
        fun b _ => hμ0 k y b
      by_cases hj0 : y - (k : ZMod n) = 0
      · have h1 : y - (k : ZMod n) + 1 = 1 := by rw [hj0, zero_add]
        have hmem : (1 : Fin 3) ∈ univ.filter (fun b => P k (y, b) = qMax (P k) y) := by
          simp only [mem_filter, mem_univ, true_and, hq, h1, hV1]
          change pv n γ s κ φ₁ (y - k + 1) 1 = _
          rw [h1]
        refine le_trans ?_ (single_le_sum hnn hmem)
        simp only [hμ, murel, hj0, ↓reduceIte]
        simp
        linarith
      · have h1 : y - (k : ZMod n) + 1 ≠ 1 := fun h => hj0 (by linear_combination h)
        have hmem : (0 : Fin 3) ∈ univ.filter (fun b => P k (y, b) = qMax (P k) y) := by
          simp only [mem_filter, mem_univ, true_and, hq, hV _ h1]
          rfl
        refine le_trans ?_ (single_le_sum hnn hmem)
        simp only [hμ, murel, hj0, ↓reduceIte]
        split_ifs <;> simp
        linarith
    · rw [hQP (k + n), hQP k]
      funext q
      simp only [hP]
      congr 2
      push_cast
      rw [ZMod.natCast_self, add_zero]
    · rw [hQP k, hopt]
      apply le_antisymm
      · refine (dist_pi_le_iff hγ0.le).2 fun q => ?_
        rw [Real.dist_eq]
        have e : P k q - Qs q = γ * phi n κ φ₁ (q.1 - k + 1 - off n q.2) := by
          simp only [hP, hQs, pv]
          ring
        rw [e, abs_mul, abs_of_pos hγ0]
        have h1 := phi_le (n := n) κ φ₁ hκ0.le hφ0 (q.1 - k + 1 - off n q.2)
        have h2 := phi_ge_neg_one (n := n) κ φ₁ hκ0.le hκ1.le hφ0 hφ1 (q.1 - k + 1 - off n q.2)
        rw [abs_of_nonpos h1]
        calc γ * -phi n κ φ₁ (q.1 - k + 1 - off n q.2) ≤ γ * 1 :=
              mul_le_mul_of_nonneg_left (by linarith) hγ0.le
          _ = γ := mul_one γ
      · have h := dist_le_pi_dist (P k) Qs ((k : ZMod n), 0)
        have e : P k ((k : ZMod n), 0) - Qs ((k : ZMod n), 0) = -γ := by
          simp only [hP, hQs, pv, rew, off]
          simp only [Matrix.cons_val_zero, sub_self, zero_add, phi_zero]
          ring
        rw [Real.dist_eq, e, abs_neg, abs_of_pos hγ0] at h
        exact h
  · -- Long enough cycles satisfy the condition.
    have hδ0' : 0 < δ := lt_of_le_of_lt (div_nonneg (sq_nonneg σ) (by linarith)) hδ
    have hgap : 0 < δ * (1 + σ) - σ ^ 2 := by
      rw [div_lt_iff₀ (by linarith)] at hδ
      linarith
    by_cases h1σ : 1 - σ ≤ 0
    · refine ⟨2, le_rfl, ?_⟩
      have h3 := mul_nonneg hδ0 (by linarith : (0 : ℝ) ≤ -(1 - σ))
      have h4 : δ * (1 + σ - (1 - σ) * κ ^ (2 - 2)) =
          (δ * (1 + σ) - σ ^ 2) + σ ^ 2 + δ * -(1 - σ) := by
        simp only [Nat.sub_self, pow_zero]
        ring
      rw [h4]
      linarith
    · replace h1σ : 0 < 1 - σ := not_le.1 h1σ
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one
        (div_pos hgap (mul_pos hδ0' h1σ)) hκ1
      refine ⟨k + 2, by omega, ?_⟩
      rw [show k + 2 - 2 = k by omega]
      rw [lt_div_iff₀ (mul_pos hδ0' h1σ)] at hk
      have h4 : δ * (1 + σ - (1 - σ) * κ ^ k) = δ * (1 + σ) - κ ^ k * (δ * (1 - σ)) := by ring
      rw [h4]
      linarith

end Cslib.Algorithms.Lean.MarkovDecision.QLambdaCycle
