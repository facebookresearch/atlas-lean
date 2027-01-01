/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.QBellman

/-!
# Span contraction of the Q-form Bellman operator

For a finite stochastic Markov decision process, `γ ≥ 0` and the Q-form Bellman optimality
operator `T = qBellman M γ`, write `sp f = max f - min f` for the span of a function on
state-action pairs. If every two transition rows overlap in mass at least `1 - α`, that is
`∑ y, min (P(y | p)) (P(y | q)) ≥ 1 - α` for all pairs `p` and `q` (the least such `α` is
Dobrushin's ergodicity coefficient of the rows), then

* `qBellman_span_contraction`, part 1: `sp (T Q - T Q') ≤ γ α sp (Q - Q')` for all `Q`, `Q'`;
* part 2: for `γ < 1` and `α ≤ 1`, the optimal action values satisfy
  `sp Q* ≤ sp r / (1 - γ α)`, where `r` is the reward on state-action pairs.

Part 1 does not need `γ < 1`, and the bound of part 2 stays finite as `γ → 1` when `α < 1`.
`MathlibExt/InformationTheory/DobrushinContraction.lean` proves the dual statement for measures:
a Markov kernel contracts total variation by Dobrushin's coefficient.

## Implementation notes

* For vectors `u`, `v` summing to `1` and `lo ≤ g ≤ hi`, writing `m = min u v` pointwise,
  `∑ u g - ∑ v g = ∑ (u - m) g - ∑ (v - m) g ≤ (1 - ∑ m) (hi - lo)`.
* If `lo ≤ Q - Q' ≤ hi`, then `lo ≤ max_b Q (y, b) - max_b Q' (y, b) ≤ hi` for every state `y`;
  and `T Q (p) - T Q' (p) = γ ∑ y, P(y | p) (max_b Q (y, b) - max_b Q' (y, b))`.
* Part 2 applies part 1 to `Q*` and the zero function, whose image under `T` is `r`, and uses
  `sp Q* ≤ sp (Q* - r) + sp r`.

The spans are written with `Finset.sup'` and `Finset.inf'` over all pairs, so the theorem takes
a nonempty set of states.

## References

* M. L. Puterman, *Markov Decision Processes: Discrete Stochastic Dynamic Programming*, Wiley,
  1994 (not read; unverified), as background.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Finset

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ} {γ : ℝ}

omit [Fintype A] [Nonempty A] in
-- For vectors `u`, `v` summing to one and `lo ≤ g ≤ hi`,
-- `∑ u g - ∑ v g ≤ (1 - ∑ min (u, v)) (hi - lo)`.
private theorem sum_mul_le_overlap {u v g : S → ℝ} (hu : ∑ y, u y = 1) (hv : ∑ y, v y = 1)
    {lo hi : ℝ} (hlo : ∀ y, lo ≤ g y) (hhi : ∀ y, g y ≤ hi) :
    ∑ y, u y * g y - ∑ y, v y * g y ≤ (1 - ∑ y, min (u y) (v y)) * (hi - lo) := by
  set m : S → ℝ := fun y => min (u y) (v y) with hm
  have h1 : ∑ y, (u y - m y) * g y ≤ ∑ y, (u y - m y) * hi :=
    sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hhi y) (sub_nonneg.2 (min_le_left _ _))
  have h2 : ∑ y, (v y - m y) * lo ≤ ∑ y, (v y - m y) * g y :=
    sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hlo y) (sub_nonneg.2 (min_le_right _ _))
  have e1 : ∑ y, (u y - m y) * hi = (1 - ∑ y, m y) * hi := by
    rw [← sum_mul, sum_sub_distrib, hu]
  have e2 : ∑ y, (v y - m y) * lo = (1 - ∑ y, m y) * lo := by
    rw [← sum_mul, sum_sub_distrib, hv]
  have e3 : ∑ y, u y * g y - ∑ y, v y * g y =
      ∑ y, (u y - m y) * g y - ∑ y, (v y - m y) * g y := by
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun y _ => by ring
  have e4 : (1 - ∑ y, m y) * (hi - lo) = (1 - ∑ y, m y) * hi - (1 - ∑ y, m y) * lo := by ring
  rw [e3, e4]
  linarith

omit [Fintype S] in
-- If `lo ≤ Q - Q' ≤ hi` at every pair, then `lo ≤ max_b Q (y, b) - max_b Q' (y, b) ≤ hi`.
private theorem qMax_diff_bounds {Q Q' : S × A → ℝ} {lo hi : ℝ} (hlo : ∀ p, lo ≤ Q p - Q' p)
    (hhi : ∀ p, Q p - Q' p ≤ hi) (y : S) :
    lo ≤ qMax Q y - qMax Q' y ∧ qMax Q y - qMax Q' y ≤ hi := by
  obtain ⟨b, -, hb⟩ := exists_mem_eq_sup' univ_nonempty fun b => Q (y, b)
  obtain ⟨b', -, hb'⟩ := exists_mem_eq_sup' univ_nonempty fun b => Q' (y, b)
  have h1 : Q' (y, b) ≤ qMax Q' y := le_sup' (fun b => Q' (y, b)) (mem_univ b)
  have h2 : Q (y, b') ≤ qMax Q y := le_sup' (fun b => Q (y, b)) (mem_univ b')
  have e1 : qMax Q y = Q (y, b) := hb
  have e2 : qMax Q' y = Q' (y, b') := hb'
  exact ⟨by linarith [hlo (y, b')], by linarith [hhi (y, b)]⟩

-- At two pairs `p`, `q`, the difference `T Q - T Q'` varies by at most `γ α (hi - lo)` when
-- `lo ≤ Q - Q' ≤ hi` and every two rows overlap in mass at least `1 - α`.
private theorem qBellman_pair_le (hM : M.Stochastic) (hγ0 : 0 ≤ γ) {α : ℝ}
    (hdob : ∀ p q : S × A, 1 - α ≤ ∑ y, min (M.prob p.1 p.2 y) (M.prob q.1 q.2 y))
    {Q Q' : S × A → ℝ} {lo hi : ℝ} (hlo : ∀ p, lo ≤ Q p - Q' p) (hhi : ∀ p, Q p - Q' p ≤ hi)
    (p q : S × A) :
    (qBellman M γ Q p - qBellman M γ Q' p) - (qBellman M γ Q q - qBellman M γ Q' q) ≤
      γ * α * (hi - lo) := by
  have hlohi : lo ≤ hi := (hlo p).trans (hhi p)
  set g : S → ℝ := fun y => qMax Q y - qMax Q' y with hg_def
  have hg := qMax_diff_bounds hlo hhi
  have e : ∀ r : S × A, qBellman M γ Q r - qBellman M γ Q' r =
      γ * ∑ y, M.prob r.1 r.2 y * g y := by
    intro r
    simp only [qBellman, qValue, hg_def, mul_sub, sum_sub_distrib]
    ring
  rw [e p, e q, ← mul_sub]
  have hosc := sum_mul_le_overlap (hM.2 p.1 p.2) (hM.2 q.1 q.2) (fun y => (hg y).1)
    (fun y => (hg y).2)
  have hα : (1 - ∑ y, min (M.prob p.1 p.2 y) (M.prob q.1 q.2 y)) * (hi - lo) ≤ α * (hi - lo) :=
    mul_le_mul_of_nonneg_right (by linarith [hdob p q]) (sub_nonneg.2 hlohi)
  calc γ * (∑ y, M.prob p.1 p.2 y * g y - ∑ y, M.prob q.1 q.2 y * g y)
      ≤ γ * (α * (hi - lo)) := mul_le_mul_of_nonneg_left (hosc.trans hα) hγ0
    _ = γ * α * (hi - lo) := by ring

/-- **Span contraction of the Q-form Bellman operator.** Consider a Markov decision process with
a finite nonempty set of states, a nonempty finite set of actions, real rewards $r(s,a)$ and
transition probabilities $P(s,a,s')$ that are nonnegative and sum to $1$ over $s'$, and let
$\gamma \ge 0$. Let $T$ be the Bellman optimality operator on action-value functions,
$(TQ)(s,a) = r(s,a) + \gamma \sum_{s'} P(s,a,s') \max_b Q(s',b)$, and for a real function $f$ on
state-action pairs let $\operatorname{sp}(f) = \max f - \min f$ be its span. Let $\alpha$ be a real
number such that any two transition rows overlap in mass at least $1 - \alpha$:
$\sum_{s'} \min\bigl(P(s,a,s'), P(t,b,s')\bigr) \ge 1 - \alpha$ for all states $s$, $t$ and actions
$a$, $b$. Then:

1. for all action-value functions $Q$ and $Q'$,
   $\operatorname{sp}(TQ - TQ') \le \gamma \alpha \operatorname{sp}(Q - Q')$;
2. if moreover $\gamma < 1$ and $\alpha \le 1$, the fixed point $Q^*$ of $T$, the optimal
   action-value function, satisfies
   $\operatorname{sp}(Q^*) \le \operatorname{sp}(r) / (1 - \gamma \alpha)$, where $r$ is the reward
   as a function on state-action pairs.

Source: derived here. Background: M. L. Puterman, *Markov Decision Processes: Discrete
Stochastic Dynamic Programming*, Wiley, 1994 (not read; unverified). -/
theorem qBellman_span_contraction [Nonempty S] (hM : M.Stochastic) (hγ0 : 0 ≤ γ) {α : ℝ}
    (hdob : ∀ p q : S × A, 1 - α ≤ ∑ y, min (M.prob p.1 p.2 y) (M.prob q.1 q.2 y)) :
    (∀ Q Q' : S × A → ℝ,
      univ.sup' univ_nonempty (fun p => qBellman M γ Q p - qBellman M γ Q' p) -
          univ.inf' univ_nonempty (fun p => qBellman M γ Q p - qBellman M γ Q' p) ≤
        γ * α * (univ.sup' univ_nonempty (fun p => Q p - Q' p) -
          univ.inf' univ_nonempty (fun p => Q p - Q' p))) ∧
    ∀ (hγ1 : γ < 1), α ≤ 1 →
      univ.sup' univ_nonempty (optimalQ M γ hM hγ0 hγ1) -
          univ.inf' univ_nonempty (optimalQ M γ hM hγ0 hγ1) ≤
        (univ.sup' univ_nonempty (fun p : S × A => M.reward p.1 p.2) -
          univ.inf' univ_nonempty (fun p : S × A => M.reward p.1 p.2)) / (1 - γ * α) := by
  -- part 1, at a pair attaining the maximum and a pair attaining the minimum
  have part1 : ∀ Q Q' : S × A → ℝ,
      univ.sup' univ_nonempty (fun p => qBellman M γ Q p - qBellman M γ Q' p) -
          univ.inf' univ_nonempty (fun p => qBellman M γ Q p - qBellman M γ Q' p) ≤
        γ * α * (univ.sup' univ_nonempty (fun p => Q p - Q' p) -
          univ.inf' univ_nonempty (fun p => Q p - Q' p)) := by
    intro Q Q'
    have hlo : ∀ p, univ.inf' univ_nonempty (fun p => Q p - Q' p) ≤ Q p - Q' p := fun p =>
      inf'_le (fun p => Q p - Q' p) (mem_univ p)
    have hhi : ∀ p, Q p - Q' p ≤ univ.sup' univ_nonempty (fun p => Q p - Q' p) := fun p =>
      le_sup' (fun p => Q p - Q' p) (mem_univ p)
    obtain ⟨p, -, hp⟩ := exists_mem_eq_sup' univ_nonempty
      fun p => qBellman M γ Q p - qBellman M γ Q' p
    obtain ⟨q, -, hq⟩ := exists_mem_eq_inf' univ_nonempty
      fun p => qBellman M γ Q p - qBellman M γ Q' p
    rw [hp, hq]
    exact qBellman_pair_le hM hγ0 hdob hlo hhi p q
  refine ⟨part1, fun hγ1 hα1 => ?_⟩
  set Qs := optimalQ M γ hM hγ0 hγ1 with hQs
  set R : S × A → ℝ := fun p => M.reward p.1 p.2 with hR
  have hfix : qBellman M γ Qs = Qs := qBellman_optimalQ hM hγ0 hγ1
  -- the image of the zero function is the reward
  have hT0 : qBellman M γ (fun _ => 0) = R := by
    funext p
    simp [qBellman, qValue, qMax, hR]
  have h1 := part1 Qs (fun _ => 0)
  rw [hfix, hT0] at h1
  simp only [sub_zero] at h1
  -- `sp Q* ≤ sp (Q* - R) + sp R`
  have hsup : univ.sup' univ_nonempty Qs ≤
      univ.sup' univ_nonempty (fun p => Qs p - R p) + univ.sup' univ_nonempty R :=
    sup'_le _ _ fun p _ => by
      have := le_sup' (fun p => Qs p - R p) (mem_univ p)
      have := le_sup' R (mem_univ p)
      linarith
  have hinf : univ.inf' univ_nonempty (fun p => Qs p - R p) + univ.inf' univ_nonempty R ≤
      univ.inf' univ_nonempty Qs :=
    le_inf' _ _ fun p _ => by
      have := inf'_le (fun p => Qs p - R p) (mem_univ p)
      have := inf'_le R (mem_univ p)
      linarith
  have hγα : γ * α ≤ γ := mul_le_of_le_one_right hγ0 hα1
  have hpos : 0 < 1 - γ * α := by linarith
  rw [le_div_iff₀ hpos]
  nlinarith [h1, hsup, hinf]

end Cslib.Algorithms.Lean.MarkovDecision
