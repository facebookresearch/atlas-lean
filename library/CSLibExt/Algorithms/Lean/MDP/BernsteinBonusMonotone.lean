/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.TabularEpisodicMDP

/-!
# Optimistic backups with a Bernstein bonus are monotone

For weights `p : S → ℝ` on a finite set `S` and reals `a`, `H`, `c₁`, `c₂`, the optimistic backup
of a function `v : S → ℝ` is

  `F(v) = ∑ s, p s * v s + max (c₁ * a * √(Var_p v)) (c₂ * a ^ 2 * H)`,

with `Var_p v = ∑ s, p s * v s ^ 2 - (∑ s, p s * v s) ^ 2` (`bernsteinBackup`). When `p` is the
empirical law of `n` sampled next states and `a ^ 2 = L / n` for a logarithmic factor `L`, the
maximum is a Bernstein bonus. The mean plus a multiple of the standard deviation alone is not
monotone in `v`; with the maximum it is:

* `bernsteinBackup_mono`: if `p ≥ 0`, `c₁ ^ 2 ≤ c₂`, `0 ≤ v ≤ w` and `v ≤ H` pointwise, then
  `F(v) ≤ F(w)`.
* `CountableEpisodicMDP.optimalValue_le_of_bernsteinBackup`: in a tabular episodic Markov decision
  process, optimistic value iteration with these backups dominates the optimal values as soon as
  the bonus covers the true transition at the optimal values themselves, a fixed function, rather
  than at the data-dependent estimates.

## Implementation notes

Write `δ = w - v`, `e = ∑ s, p s * δ s`, `k = c₁ a` and `K = c₂ a² H ≥ k² H`. It suffices that
`k √(Var_p v)` is at most `e` plus the bonus `M` at `w`.

* If `∑ s, p s * w s ≤ H`, then `Var_p v - Var_p w ≤ 2 H e`, since `δ ≥ 0` and `v + w ≥ 0`. If
  `k √(Var_p v) - M > e`, multiplying by `k √(Var_p v) + M ≥ 2 K` gives
  `2 K (k √(Var_p v) - M) ≤ 2 H k² e`, that is `c₂ a² (k √(Var_p v) - M) ≤ c₁² a² e ≤ c₂ a² e`, a
  contradiction.
* Otherwise, with `m = ∑ s, p s * v s`, the bound `v ≤ H` gives `Var_p v ≤ m (H - m)`, and
  `H - m < e`; so `k² Var_p v ≤ k² H (H - m) ≤ K e ≤ (K + e)²`.

The second theorem is a backward induction over the stages with `Fin.reverseInduction`, from main's
Bellman optimality recursion (`optimalValue_bellman`) and the bounds `0 ≤ V_h^⋆ ≤ H` of the values
(`value_mem_Icc`).

## References

* Z. Zhang, X. Ji and S. S. Du, *Is Reinforcement Learning More Difficult Than Bandits? A
  Near-optimal Algorithm Escaping the Curse of Horizon*, arXiv:2009.13503, 2020 (not read;
  unverified).
* M. Gheshlaghi Azar, I. Osband and R. Munos, *Minimax Regret Bounds for Reinforcement Learning*,
  International Conference on Machine Learning, 2017 (not read; unverified).
-/

@[expose] public section

open Finset

namespace Cslib.Algorithms.Lean.MarkovDecision

variable {S : Type*} [Fintype S]

/-- **Optimistic backup with a Bernstein bonus.** Let $S$ be a finite set, let
$p : S \to \mathbb{R}$ be weights and let $a$, $H$, $c_1$, $c_2$ be real numbers. For
$v : S \to \mathbb{R}$ write $p \cdot v = \sum_{s \in S} p(s) v(s)$ and
$\operatorname{Var}_p(v) = \sum_{s \in S} p(s) v(s)^2 - (p \cdot v)^2$. The optimistic backup of
$v$ is

$$F(v) = p \cdot v + \max\Big(c_1 a \sqrt{\operatorname{Var}_p(v)},\ c_2 a^2 H\Big),$$

where the square root of a negative number is taken to be $0$.

Source: introduced here. Background: Z. Zhang, X. Ji and S. S. Du, *Is Reinforcement Learning
More Difficult Than Bandits? A Near-optimal Algorithm Escaping the Curse of Horizon*,
arXiv:2009.13503, 2020 (not read; unverified); M. Gheshlaghi Azar, I. Osband and R. Munos,
*Minimax Regret Bounds for Reinforcement Learning*, International Conference on Machine Learning,
2017 (not read; unverified). -/
noncomputable def bernsteinBackup (p : S → ℝ) (a H c₁ c₂ : ℝ) (v : S → ℝ) : ℝ :=
  ∑ s, p s * v s +
    max (c₁ * a * √(∑ s, p s * v s ^ 2 - (∑ s, p s * v s) ^ 2)) (c₂ * a ^ 2 * H)

/-- **Optimistic backups with a Bernstein bonus are monotone.** Let $S$ be a finite set, let
$p : S \to \mathbb{R}$ be weights with $p(s) \ge 0$ for every $s$, and let $a$, $H$, $c_1$, $c_2$ be
real numbers with $c_1^2 \le c_2$. For $v : S \to \mathbb{R}$ write
$p \cdot v = \sum_{s \in S} p(s) v(s)$,
$\operatorname{Var}_p(v) = \sum_{s \in S} p(s) v(s)^2 - (p \cdot v)^2$ and

$$F(v) = p \cdot v + \max\Big(c_1 a \sqrt{\operatorname{Var}_p(v)},\ c_2 a^2 H\Big),$$

where the square root of a negative number is taken to be $0$. If $v, w : S \to \mathbb{R}$
satisfy $0 \le v(s) \le w(s)$ and $v(s) \le H$ for every $s \in S$, then $F(v) \le F(w)$.

Source: derived here. Background: Z. Zhang, X. Ji and S. S. Du, *Is Reinforcement Learning More
Difficult Than Bandits? A Near-optimal Algorithm Escaping the Curse of Horizon*,
arXiv:2009.13503, 2020 (not read; unverified); M. Gheshlaghi Azar, I. Osband and R. Munos,
*Minimax Regret Bounds for Reinforcement Learning*, International Conference on Machine Learning,
2017 (not read; unverified). -/
theorem bernsteinBackup_mono {p : S → ℝ} (hp : ∀ s, 0 ≤ p s) {a H c₁ c₂ : ℝ} (hc : c₁ ^ 2 ≤ c₂)
    {v w : S → ℝ} (hv : ∀ s, 0 ≤ v s) (hvw : ∀ s, v s ≤ w s) (hvH : ∀ s, v s ≤ H) :
    bernsteinBackup p a H c₁ c₂ v ≤ bernsteinBackup p a H c₁ c₂ w := by
  rcases isEmpty_or_nonempty S with hS | ⟨⟨s₀⟩⟩
  · rw [Subsingleton.elim v w]
  have hH : 0 ≤ H := (hv s₀).trans (hvH s₀)
  set pv := ∑ s, p s * v s
  set pw := ∑ s, p s * w s
  set Vv := ∑ s, p s * v s ^ 2 - pv ^ 2
  set Vw := ∑ s, p s * w s ^ 2 - pw ^ 2
  set e := pw - pv
  have hpv : 0 ≤ pv := sum_nonneg fun s _ ↦ mul_nonneg (hp s) (hv s)
  have he : 0 ≤ e := by
    rw [sub_nonneg]
    exact sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hvw s) (hp s)
  -- Reduce to the bonuses.
  set k := c₁ * a
  set K := c₂ * a ^ 2 * H
  set x := √Vv
  set y := √Vw
  set M := max (k * y) K
  change pv + max (k * x) K ≤ pw + M
  have hkK : k ^ 2 * H ≤ K := by
    have : k ^ 2 = c₁ ^ 2 * a ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg a)) hH
  have hK0 : 0 ≤ K := (mul_nonneg (sq_nonneg k) hH).trans hkK
  have hM1 : k * y ≤ M := le_max_left _ _
  have hM2 : K ≤ M := le_max_right _ _
  suffices hx : k * x ≤ e + M by
    have h2 : max (k * x) K ≤ e + M := max_le hx (by linarith)
    linarith
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  by_contra hlt
  push Not at hlt
  -- Here `k > 0` and `x > 0`, so `x² = Var_p v`, while `Var_p w ≤ y²`.
  have hk : 0 < k := by
    by_contra hk
    push Not at hk
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hk hx0]
  have hxpos : 0 < x := by nlinarith
  have hx2 : x ^ 2 = Vv := Real.sq_sqrt (Real.sqrt_pos.1 hxpos).le
  rcases lt_or_ge H pw with hpw | hpw
  · -- `Var_p v ≤ pv (H - pv)`, so `(k x)² ≤ K e ≤ (K + e)²`.
    have hVv : Vv ≤ pv * (H - pv) := by
      have h : ∑ s, p s * v s ^ 2 ≤ pv * H := by
        rw [sum_mul]
        exact sum_le_sum fun s _ ↦ by nlinarith [mul_nonneg (hp s) (hv s), hvH s]
      simp only [Vv]
      linarith
    have hpos : 0 < pv * (H - pv) := by nlinarith
    have hHv : 0 < H - pv := pos_of_mul_pos_right hpos hpv
    have h1 : (k * x) ^ 2 ≤ K * e := by
      calc (k * x) ^ 2 = k ^ 2 * Vv := by rw [mul_pow, hx2]
        _ ≤ k ^ 2 * (H * (H - pv)) := mul_le_mul_of_nonneg_left
            (hVv.trans (mul_le_mul_of_nonneg_right (by linarith) hHv.le)) (sq_nonneg k)
        _ = k ^ 2 * H * (H - pv) := by ring
        _ ≤ K * e := mul_le_mul hkK (by simp only [e]; linarith) hHv.le hK0
    nlinarith [mul_pos hk hxpos, mul_nonneg hK0 he]
  · -- `Var_p v - Var_p w ≤ 2 H e`.
    have hcross : 0 ≤ ∑ s, p s * ((w s - v s) * (w s + v s)) := sum_nonneg fun s _ ↦
      mul_nonneg (hp s) (mul_nonneg (sub_nonneg.2 (hvw s)) (by linarith [hv s, hvw s]))
    have hvar : Vv - Vw ≤ 2 * H * e := by
      have h1 : ∑ s, p s * w s ^ 2 - ∑ s, p s * v s ^ 2 =
          ∑ s, p s * ((w s - v s) * (w s + v s)) := by
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun s _ ↦ by ring
      have h2 : Vv - Vw = -(∑ s, p s * ((w s - v s) * (w s + v s))) + e * (pv + pw) := by
        simp only [Vv, Vw, e]
        linear_combination -h1
      have h3 : pv + pw ≤ 2 * H := by simp only [e] at he; linarith
      rw [h2]
      nlinarith [mul_le_mul_of_nonneg_left h3 he]
    have hy2 : Vw ≤ y ^ 2 := by
      rcases le_or_gt Vw 0 with h | h
      · exact h.trans (sq_nonneg y)
      · exact (Real.sq_sqrt h.le).ge
    -- `(k x - M)(k x + M) ≤ 2 H k² e` and `k x + M ≥ 2 K`.
    have hMk : (k * y) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (mul_nonneg hk.le hy0) hM1 2
    have hsq : (k * x - M) * (k * x + M) ≤ 2 * H * k ^ 2 * e := by
      nlinarith [mul_le_mul_of_nonneg_left (show x ^ 2 - y ^ 2 ≤ 2 * H * e by nlinarith)
        (sq_nonneg k)]
    have hD : (k * x - M) * (2 * K) ≤ 2 * H * k ^ 2 * e :=
      (mul_le_mul_of_nonneg_left (by linarith) (by linarith)).trans hsq
    -- `H > 0`, since otherwise `v = 0`; so `c₂ a² (k x - M) ≤ c₁² a² e ≤ c₂ a² e`.
    have hH0 : 0 < H := by
      rcases hH.eq_or_lt with h | h
      · have hv0 : ∀ s, v s = 0 := fun s ↦ le_antisymm ((hvH s).trans h.ge) (hv s)
        have : Vv = 0 := by simp [Vv, pv, hv0]
        nlinarith
      · exact h
    have hca : 0 < c₂ * a ^ 2 := by
      have : 0 < c₁ ^ 2 * a ^ 2 := by rw [← mul_pow]; positivity
      nlinarith [sq_nonneg a]
    have h3 : c₂ * a ^ 2 * (k * x - M) ≤ c₂ * a ^ 2 * e := by
      have h4 : H * (c₂ * a ^ 2 * (k * x - M)) ≤ H * (c₁ ^ 2 * a ^ 2 * e) := by
        have : k ^ 2 = c₁ ^ 2 * a ^ 2 := by ring
        simp only [K] at hD
        rw [this] at hD
        nlinarith
      have h5 := le_of_mul_le_mul_left h4 hH0
      nlinarith [mul_le_mul_of_nonneg_right hc (mul_nonneg (sq_nonneg a) he)]
    have := le_of_mul_le_mul_left h3 hca
    linarith

namespace CountableEpisodicMDP

variable {A : Type*} [Finite A] {H : ℕ}

/-- **Optimism propagates through optimistic backups with a Bernstein bonus.** Let $M$ be an
episodic Markov decision process on a finite set of states $\mathcal{S}$ and a finite set of
actions $\mathcal{A}$ with horizon $H$, whose stages $h = 0, \dots, H - 1$ have rewards
$r_h : \mathcal{S} \times \mathcal{A} \to [0, 1]$ and transition probabilities
$P_h(\cdot \mid x, a)$, and let $V_h^\star$ ($h \le H$) and $Q_h^\star$ ($h < H$) be its optimal
value and optimal action value, the suprema of the value and the action value over the
deterministic Markov policies. Let $c_1$, $c_2$ be real numbers with $c_1^2 \le c_2$, and for each
stage $h < H$, state $x$ and action $a$ let $p_h(\cdot \mid x, a) : \mathcal{S} \to \mathbb{R}$ be
weights with $p_h(y \mid x, a) \ge 0$, and let $\alpha_h(x, a)$ be a real number. For
$v : \mathcal{S} \to \mathbb{R}$ write

$$F_{h,x,a}(v) = \sum_y p_h(y \mid x, a) v(y)
  + \max\Big(c_1 \alpha_h(x, a) \sqrt{\operatorname{Var}_{h,x,a}(v)},\
    c_2 \alpha_h(x, a)^2 H\Big),$$

with $\operatorname{Var}_{h,x,a}(v) = \sum_y p_h(y \mid x, a) v(y)^2
- \big(\sum_y p_h(y \mid x, a) v(y)\big)^2$ and the square root of a negative number taken to be
$0$. Let $\widehat V_h$ ($h \le H$) and $\widehat Q_h$ ($h < H$) be the values of optimistic value
iteration: $\widehat V_H = 0$,
$\widehat Q_h(x, a) = \min\big(H,\ r_h(x, a) + F_{h,x,a}(\widehat V_{h+1})\big)$ and
$\widehat V_h(x) = \max_{a} \widehat Q_h(x, a)$, the maximum being $0$ when there is no action.
If the bonus covers the true transition at the optimal values, that is,

$$\sum_y P_h(y \mid x, a) V_{h+1}^\star(y) \le F_{h,x,a}(V_{h+1}^\star)$$

for all $h < H$, $x$ and $a$, then $V_h^\star(x) \le \widehat V_h(x)$ for all $h \le H$ and $x$,
and $Q_h^\star(x, a) \le \widehat Q_h(x, a)$ for all $h < H$, $x$ and $a$.

Stages are numbered from $0$.

Source: derived here. Background: Z. Zhang, X. Ji and S. S. Du, *Is Reinforcement Learning More
Difficult Than Bandits? A Near-optimal Algorithm Escaping the Curse of Horizon*,
arXiv:2009.13503, 2020 (not read; unverified); M. Gheshlaghi Azar, I. Osband and R. Munos,
*Minimax Regret Bounds for Reinforcement Learning*, International Conference on Machine Learning,
2017 (not read; unverified). -/
theorem optimalValue_le_of_bernsteinBackup (M : CountableEpisodicMDP S A H)
    (p : Fin H → S → A → S → ℝ) (hp : ∀ h x a y, 0 ≤ p h x a y) (α : Fin H → S → A → ℝ)
    {c₁ c₂ : ℝ} (hc : c₁ ^ 2 ≤ c₂) (V : Fin (H + 1) → S → ℝ) (Q : Fin H → S → A → ℝ)
    (hV : ∀ x, V (Fin.last H) x = 0)
    (hQ : ∀ h x a, Q h x a =
      min (H : ℝ) (M.reward h x a + bernsteinBackup (p h x a) (α h x a) H c₁ c₂ (V h.succ)))
    (hVQ : ∀ h x, V h.castSucc x = ⨆ a, Q h x a)
    (hbonus : ∀ h x a, ∑ y, (M.trans h x a y).toReal * M.optimalValue h.succ y ≤
      bernsteinBackup (p h x a) (α h x a) H c₁ c₂ (M.optimalValue h.succ)) :
    (∀ h x, M.optimalValue h x ≤ V h x) ∧ ∀ h x a, M.optimalActionValue h x a ≤ Q h x a := by
  obtain ⟨hlast, hQs, hVs, -⟩ := M.optimalValue_bellman
  -- `0 ≤ V_h^⋆ ≤ H`.
  have hbd : ∀ h x, 0 ≤ M.optimalValue h x ∧ M.optimalValue h x ≤ H := fun h x ↦
    ⟨Real.iSup_nonneg fun π ↦ (M.value_mem_Icc π h x).1,
      Real.iSup_le (fun π ↦ (M.value_mem_Icc π h x).2.trans
        (sub_le_self _ (Nat.cast_nonneg _))) (Nat.cast_nonneg H)⟩
  -- One stage: if `V_{h+1}^⋆ ≤ V̂_{h+1}`, then `Q_h^⋆ ≤ Q̂_h`.
  have hstep : ∀ h : Fin H, (∀ x, M.optimalValue h.succ x ≤ V h.succ x) →
      ∀ x a, M.optimalActionValue h x a ≤ Q h x a := by
    intro h ih x a
    have hQH : M.optimalActionValue h x a ≤ H :=
      (le_ciSup (Set.finite_range _).bddAbove a).trans ((hVs h x).symm ▸ (hbd _ x).2)
    have hmono := bernsteinBackup_mono (a := α h x a) (hp h x a) hc (fun y ↦ (hbd _ y).1) ih
      (fun y ↦ (hbd _ y).2)
    rw [hQ]
    refine le_min hQH ?_
    rw [hQs]
    linarith [hbonus h x a]
  have hV' : ∀ h x, M.optimalValue h x ≤ V h x := by
    intro h
    induction h using Fin.reverseInduction with
    | last => exact fun x ↦ (hlast x).trans_le (hV x).ge
    | cast h ih =>
      intro x
      rw [hVs, hVQ]
      exact ciSup_mono (Set.finite_range _).bddAbove (hstep h ih x)
  exact ⟨hV', fun h ↦ hstep h (hV' h.succ)⟩

end CountableEpisodicMDP

end Cslib.Algorithms.Lean.MarkovDecision
