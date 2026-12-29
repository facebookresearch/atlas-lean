/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.AverageReward
public import MathlibExt.Probability.MarkovMixing
import MathlibExt.Probability.FiniteStatisticalDistance
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Relative value iteration for the average reward

For a finite stochastic Markov decision process with nonempty state and action sets, let `T` be the
undiscounted Bellman operator and `sp u = max u - min u`. Assume that any two rows `p(s, a, ·)` and
`p(s', a', ·)` with `s ≠ s'` are within `α` in total variation
(`MathlibExt.Probability.MarkovMixing.tvDist`).

* `span_contraction_of_overlap`: `sp (T u - T v) ≤ α sp (u - v)`; if `α < 1`, the equation
  `ρ + h = T h` has a solution, `ρ` is unique and is the optimal gain, and `h` is unique up to an
  additive constant.
* `relativeValueIteration_converges`: for a solution `(ρ, h)`, value iteration satisfies `sp (Tⁿ
  V₀ - h) ≤ αⁿ sp (V₀ - h)` and `|Tⁿ⁺¹ V₀ - Tⁿ V₀ - ρ| ≤ αⁿ sp (T V₀ - V₀)`. For `w (n + 1) = T (w
  n) - (T (w n))(s₀)` and `k ≥ 1`, the sup distance of `w k` from `h - h(s₀)` is at most `αᵏ sp (w
  0 - h)` and `|(T (w k))(s₀) - ρ| ≤ αᵏ sp (T (w 0) - w 0)`. These bounds give geometric decay for
  `0 ≤ α < 1`.
-/

@[expose] public section

open Finset Filter Topology

namespace Cslib.Algorithms.Lean.MarkovDecision

universe u

variable {S A : Type u} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] {M : MDP S A ℝ}

-- A difference of two values is at most the span.
omit [Fintype A] [Nonempty A] in
private lemma diff_le_span (f : S → ℝ) (s s' : S) :
    f s - f s' ≤ univ.sup' univ_nonempty f - univ.inf' univ_nonempty f :=
  sub_le_sub (le_sup' f (mem_univ s)) (inf'_le f (mem_univ s'))

-- The span is at most any bound on all differences.
omit [Fintype A] [Nonempty A] in
private lemma span_le {f : S → ℝ} {c : ℝ} (h : ∀ s s', f s - f s' ≤ c) :
    univ.sup' univ_nonempty f - univ.inf' univ_nonempty f ≤ c := by
  have : univ.sup' univ_nonempty f ≤ c + univ.inf' univ_nonempty f :=
    sup'_le _ _ fun s _ ↦ by
      have : f s - c ≤ univ.inf' univ_nonempty f :=
        le_inf' _ _ fun s' _ ↦ by linarith [h s s']
      linarith
  linarith

-- The span is nonnegative.
omit [Fintype A] [Nonempty A] in
private lemma span_nonneg (f : S → ℝ) :
    0 ≤ univ.sup' univ_nonempty f - univ.inf' univ_nonempty f := by
  have := diff_le_span f (Classical.arbitrary S) (Classical.arbitrary S)
  rwa [sub_self] at this

-- Adding a constant does not change the span.
omit [Fintype A] [Nonempty A] in
private lemma span_add_const (f : S → ℝ) (c : ℝ) :
    univ.sup' univ_nonempty (fun s ↦ f s + c) - univ.inf' univ_nonempty (fun s ↦ f s + c) =
      univ.sup' univ_nonempty f - univ.inf' univ_nonempty f :=
  le_antisymm (span_le fun s s' ↦ by linarith [diff_le_span f s s'])
    (span_le fun s s' ↦ by linarith [diff_le_span (fun s ↦ f s + c) s s'])

-- Two averages of `f` with weights of total mass one differ by at most the total variation
-- distance of the weights times the span of `f`.
omit [Fintype A] [Nonempty A] in
private lemma sum_sub_sum_le {p q : S → ℝ} (hp : ∑ y, p y = 1) (hq : ∑ y, q y = 1)
    (f : S → ℝ) :
    ∑ y, p y * f y - ∑ y, q y * f y ≤ MathlibExt.Probability.MarkovMixing.tvDist p q *
      (univ.sup' univ_nonempty f - univ.inf' univ_nonempty f) := by
  set m := (univ.sup' univ_nonempty f + univ.inf' univ_nonempty f) / 2 with hm
  have hB : ∀ y, |f y - m| ≤ (univ.sup' univ_nonempty f - univ.inf' univ_nonempty f) / 2 :=
    fun y ↦ by
      have h1 := le_sup' f (mem_univ y)
      have h2 := inf'_le f (mem_univ y)
      rw [abs_le, hm]
      constructor <;> linarith
  have h := MathlibExt.Probability.FiniteStatisticalDistance.abs_score_difference_le p q
    (fun y ↦ f y - m) hB
  have e : ∑ y, p y * (f y - m) - ∑ y, q y * (f y - m) = ∑ y, p y * f y - ∑ y, q y * f y := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp, hq]
    ring
  rw [e] at h
  calc _ ≤ |∑ y, p y * f y - ∑ y, q y * f y| := le_abs_self _
    _ ≤ _ := h
    _ = _ := by ring

-- Adding a constant to the argument of the undiscounted Bellman operator adds it to the value.
omit [Nonempty S] in
private lemma bellman_add_const (hM : M.Stochastic) (v : S → ℝ) (c : ℝ) :
    bellman M 1 (fun s ↦ v s + c) = fun s ↦ bellman M 1 v s + c := by
  funext s
  have hq : ∀ a, qValue M 1 (fun s ↦ v s + c) s a = qValue M 1 v s a + c := fun a ↦ by
    simp only [qValue, one_mul, mul_add, sum_add_distrib, ← sum_mul, hM.2 s a]
    ring
  simp only [bellman, hq]
  apply le_antisymm
  · exact sup'_le _ _ fun a ha ↦ add_le_add_left (le_sup' (qValue M 1 v s) ha) _
  · have : univ.sup' univ_nonempty (qValue M 1 v s) ≤
        univ.sup' univ_nonempty (fun a ↦ qValue M 1 v s a + c) - c :=
      sup'_le _ _ fun a ha ↦ le_sub_iff_add_le.2 (le_sup' (fun a ↦ qValue M 1 v s a + c) ha)
    linarith

-- Either `α ≥ 0`, or there is only one state and every span is `0`.
omit [Fintype A] in
private lemma nonneg_or_span_zero {α : ℝ}
    (hP : ∀ s a s' a', s ≠ s' →
      MathlibExt.Probability.MarkovMixing.tvDist (M.prob s a) (M.prob s' a') ≤ α) :
    0 ≤ α ∨ ∀ f : S → ℝ, univ.sup' univ_nonempty f - univ.inf' univ_nonempty f = 0 := by
  by_cases h : ∃ s s' : S, s ≠ s'
  · obtain ⟨s, s', hss⟩ := h
    obtain ⟨a⟩ := (inferInstance : Nonempty A)
    refine Or.inl (le_trans ?_ (hP s a s' a hss))
    unfold MathlibExt.Probability.MarkovMixing.tvDist
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ ↦ abs_nonneg _)
  · push Not at h
    exact Or.inr fun f ↦ le_antisymm (span_le fun s s' ↦ by rw [h s s', sub_self])
      (span_nonneg f)

-- A sequence whose span shrinks by `α` at each step has span at most `αⁿ` times the first.
omit [Fintype A] [Nonempty A] in
private lemma span_le_pow {α : ℝ}
    (hα : 0 ≤ α ∨ ∀ f : S → ℝ, univ.sup' univ_nonempty f - univ.inf' univ_nonempty f = 0)
    {f : ℕ → S → ℝ}
    (h : ∀ n, univ.sup' univ_nonempty (f (n + 1)) - univ.inf' univ_nonempty (f (n + 1)) ≤
      α * (univ.sup' univ_nonempty (f n) - univ.inf' univ_nonempty (f n))) (n : ℕ) :
    univ.sup' univ_nonempty (f n) - univ.inf' univ_nonempty (f n) ≤
      α ^ n * (univ.sup' univ_nonempty (f 0) - univ.inf' univ_nonempty (f 0)) := by
  rcases hα with hα0 | hsp
  · induction n with
    | zero => simp
    | succ n ih =>
      calc _ ≤ α * (univ.sup' univ_nonempty (f n) - univ.inf' univ_nonempty (f n)) := h n
        _ ≤ α * (α ^ n * (univ.sup' univ_nonempty (f 0) - univ.inf' univ_nonempty (f 0))) :=
          mul_le_mul_of_nonneg_left ih hα0
        _ = _ := by ring
  · rw [hsp, hsp, mul_zero]

-- The undiscounted Bellman operator contracts the span by `α`.
private lemma span_bellman_sub_le (hM : M.Stochastic) {α : ℝ}
    (hP : ∀ s a s' a', s ≠ s' →
      MathlibExt.Probability.MarkovMixing.tvDist (M.prob s a) (M.prob s' a') ≤ α)
    (u v : S → ℝ) :
    univ.sup' univ_nonempty (fun s ↦ bellman M 1 u s - bellman M 1 v s) -
        univ.inf' univ_nonempty (fun s ↦ bellman M 1 u s - bellman M 1 v s) ≤
      α * (univ.sup' univ_nonempty (fun s ↦ u s - v s) -
        univ.inf' univ_nonempty (fun s ↦ u s - v s)) := by
  rcases nonneg_or_span_zero hP with hα0 | hsp
  · refine span_le fun s s' ↦ ?_
    by_cases hss : s = s'
    · rw [hss, sub_self]
      exact mul_nonneg hα0 (span_nonneg _)
    set a := greedy M 1 u s
    set b := greedy M 1 v s'
    have hlin : ∀ (t : S) (c : A), qValue M 1 u t c - qValue M 1 v t c =
        ∑ y, M.prob t c y * (u y - v y) := fun t c ↦ by
      simp only [qValue, one_mul, mul_sub, sum_sub_distrib]
      ring
    have h1 : bellman M 1 u s = qValue M 1 u s a := (qValue_greedy (M := M) (γ := 1) u s).symm
    have h2 : qValue M 1 v s a ≤ bellman M 1 v s := le_sup' _ (mem_univ a)
    have h3 : bellman M 1 v s' = qValue M 1 v s' b := (qValue_greedy (M := M) (γ := 1) v s').symm
    have h4 : qValue M 1 u s' b ≤ bellman M 1 u s' := le_sup' _ (mem_univ b)
    have h5 := sum_sub_sum_le (hM.2 s a) (hM.2 s' b) (fun y ↦ u y - v y)
    have h6 := mul_le_mul_of_nonneg_right (hP s a s' b hss) (span_nonneg (fun y ↦ u y - v y))
    linarith [hlin s a, hlin s' b]
  · rw [hsp, hsp, mul_zero]

-- For a solution `(ρ, h)`, `ρ` lies between the smallest and the largest value of `T u - u`.
private lemma gain_mem (hM : M.Stochastic) {ρ : ℝ} {h : S → ℝ}
    (hsol : ∀ s, ρ + h s = bellman M 1 h s) (u : S → ℝ) :
    univ.inf' univ_nonempty (fun s ↦ bellman M 1 u s - u s) ≤ ρ ∧
      ρ ≤ univ.sup' univ_nonempty (fun s ↦ bellman M 1 u s - u s) := by
  obtain ⟨s₁, -, hs₁⟩ := exists_max_image univ (fun s ↦ u s - h s) univ_nonempty
  obtain ⟨s₂, -, hs₂⟩ := exists_min_image univ (fun s ↦ u s - h s) univ_nonempty
  have hle : u ≤ fun s ↦ h s + (u s₁ - h s₁) := fun s ↦ by
    have := hs₁ s (mem_univ s)
    change u s ≤ h s + (u s₁ - h s₁)
    linarith
  have hge : (fun s ↦ h s + (u s₂ - h s₂)) ≤ u := fun s ↦ by
    have := hs₂ s (mem_univ s)
    change h s + (u s₂ - h s₂) ≤ u s
    linarith
  have h1 := bellman_mono hM zero_le_one hle s₁
  have h2 := bellman_mono hM zero_le_one hge s₂
  rw [bellman_add_const hM] at h1 h2
  constructor
  · refine (inf'_le (fun s ↦ bellman M 1 u s - u s) (mem_univ s₁)).trans ?_
    linarith [hsol s₁]
  · refine le_trans ?_ (le_sup' (fun s ↦ bellman M 1 u s - u s) (mem_univ s₂))
    linarith [hsol s₂]

/-- **Span contraction and the average-reward optimality equation.** Let $M$ be a Markov decision
process with finitely many states (at least one), finitely many actions (at least one), real
rewards $r(s, a)$ and transition probabilities $p(s, a, y)$ that are nonnegative and sum to $1$
over $y$. Let $T v(s) = \max_a \big( r(s, a) + \sum_y p(s, a, y) v(y) \big)$ be the undiscounted
Bellman operator and $\operatorname{sp} v = \max_s v(s) - \min_s v(s)$. Let $\alpha$ be a real
number such that $\frac12 \sum_y |p(s, a, y) - p(s', a', y)| \le \alpha$ for all states
$s \ne s'$ and all actions $a$, $a'$. Then:

1. $\operatorname{sp}(T u - T v) \le \alpha \operatorname{sp}(u - v)$ for all functions $u$, $v$
   on the states;

and if moreover $\alpha < 1$:

2. there are a real $\rho$ and a function $h$ with $\rho + h(s) = T h(s)$ for every state $s$, and
   $\rho$ is the optimal gain: the maximum over initial states of the supremum over all
   history-dependent randomized policies of the upper limit of the expected average reward over $N$
   steps;
3. if $(\rho, h)$ and $(\rho', h')$ are two such solutions, then $\rho' = \rho$ and
   $h' = h + c$ for a constant $c$.

Source: For the one-step overlap condition, item 1 is the $J=1$ case of Theorem 2.2.5, inequality
(2.2.7), of A. Federgruen, *Markovian Control Problems: Functional Equations and Algorithms*,
Mathematical Centre Tracts 97, Mathematisch Centrum, Amsterdam, 1983, Chapter 2. For a strict span
contraction, existence in item 2 follows by the fixed-point argument modulo constants; uniqueness up
to a constant in item 3 is Theorem 2.2.2(1) there. The chapter is based on A. Federgruen, P. J.
Schweitzer and H. C. Tijms, *Contraction mappings underlying undiscounted Markov decision problems*,
Journal of Mathematical Analysis and Applications 65(3), 711–730, 1978 (not read; unverified).
Optimality given a solution: T. Lattimore and C. Szepesvári, *Bandit Algorithms*, Cambridge
University Press, 2020, §38.2, Theorem 38.2(b), p. 518 (not read; unverified), and, for costs and
deterministic Markov policies, *2.997 Decision-Making in Large-Scale Systems*, Lecture Note 4
(Handout #6), MIT, Spring 2004, §2, Theorem 1 (not read; unverified). -/
theorem span_contraction_of_overlap [DecidableEq S] (hM : M.Stochastic)
    {α : ℝ}
    (hP : ∀ s a s' a', s ≠ s' →
      MathlibExt.Probability.MarkovMixing.tvDist (M.prob s a) (M.prob s' a') ≤ α) :
    (∀ u v : S → ℝ,
      univ.sup' univ_nonempty (fun s ↦ bellman M 1 u s - bellman M 1 v s) -
          univ.inf' univ_nonempty (fun s ↦ bellman M 1 u s - bellman M 1 v s) ≤
        α * (univ.sup' univ_nonempty (fun s ↦ u s - v s) -
          univ.inf' univ_nonempty (fun s ↦ u s - v s))) ∧
    (α < 1 →
      (∃ (ρ : ℝ) (h : S → ℝ), (∀ s, ρ + h s = bellman M 1 h s) ∧ ρ = optimalGain M hM) ∧
      ∀ (ρ : ℝ) (h : S → ℝ) (ρ' : ℝ) (h' : S → ℝ), (∀ s, ρ + h s = bellman M 1 h s) →
        (∀ s, ρ' + h' s = bellman M 1 h' s) → ρ' = ρ ∧ ∃ c : ℝ, ∀ s, h' s = h s + c) := by
  have item1 := span_bellman_sub_le hM hP
  refine ⟨item1, fun hα ↦ ?_⟩
  obtain ⟨s₀⟩ := (inferInstance : Nonempty S)
  set T := bellman M 1 with hT
  -- A function with `sp (T h - h) ≤ 0`, as the limit of relative value iterates.
  obtain ⟨h, hh⟩ : ∃ h : S → ℝ, univ.sup' univ_nonempty (fun s ↦ T h s - h s) -
      univ.inf' univ_nonempty (fun s ↦ T h s - h s) ≤ 0 := by
    rcases nonneg_or_span_zero hP with hα0 | hsp
    swap
    · exact ⟨0, (hsp _).le⟩
    set V : ℕ → S → ℝ := fun n ↦ T^[n] 0 with hVdef
    have hV : ∀ n, V (n + 1) = T (V n) := fun n ↦ Function.iterate_succ_apply' T n 0
    set d : ℕ → S → ℝ := fun n s ↦ V (n + 1) s - V n s with hddef
    have hd : ∀ n, univ.sup' univ_nonempty (d n) - univ.inf' univ_nonempty (d n) ≤
        α ^ n * (univ.sup' univ_nonempty (d 0) - univ.inf' univ_nonempty (d 0)) :=
      span_le_pow (Or.inl hα0) fun n ↦ by
        have e : d (n + 1) = fun s ↦ T (V (n + 1)) s - T (V n) s := by
          funext s
          simp only [hddef]
          rw [hV (n + 1), hV n]
        rw [e]
        exact item1 (V (n + 1)) (V n)
    set C := univ.sup' univ_nonempty (d 0) - univ.inf' univ_nonempty (d 0) with hC
    set w : ℕ → S → ℝ := fun n s ↦ V n s - V n s₀ with hwdef
    have hw : ∀ n, dist (w n) (w (n + 1)) ≤ C * α ^ n := fun n ↦ by
      refine (dist_pi_le_iff (mul_nonneg (span_nonneg _) (pow_nonneg hα0 n))).2 fun s ↦ ?_
      rw [Real.dist_eq, abs_le]
      have h1 := diff_le_span (d n) s s₀
      have h2 := diff_le_span (d n) s₀ s
      have h3 := hd n
      simp only [hddef, hwdef] at h1 h2 h3 ⊢
      constructor <;> nlinarith
    obtain ⟨h, hlim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric α C hα hw)
    have hdist := dist_le_of_le_geometric_of_tendsto α C hα hw hlim
    have hTw : ∀ n, T (w n) = fun s ↦ V (n + 1) s - V n s₀ := fun n ↦ by
      have e : w n = fun s ↦ V n s + -V n s₀ := by
        funext s
        simp only [hwdef, sub_eq_add_neg]
      rw [e, hT, bellman_add_const hM, ← hT, ← hV n]
      funext s
      ring
    have hbound : ∀ n, univ.sup' univ_nonempty (fun s ↦ T h s - h s) -
        univ.inf' univ_nonempty (fun s ↦ T h s - h s) ≤ α ^ n * (4 * C / (1 - α) + C) := by
      intro n
      refine span_le fun s s' ↦ ?_
      have hd1 : ∀ x, |h x - w n x| ≤ dist (w n) h := fun x ↦ by
        rw [abs_sub_comm, ← Real.dist_eq]
        exact dist_le_pi_dist _ _ x
      have hT1 : ∀ x, |T h x - T (w n) x| ≤ dist (w n) h := fun x ↦ by
        have := abs_bellman_sub_le hM zero_le_one hd1 x
        rwa [one_mul] at this
      have e : ∀ x, T (w n) x - w n x = d n x := fun x ↦ by
        rw [hTw n]
        simp only [hwdef, hddef]
        ring
      have hdn := diff_le_span (d n) s s'
      have h1 := abs_le.1 (hT1 s)
      have h2 := abs_le.1 (hT1 s')
      have h3 := abs_le.1 (hd1 s)
      have h4 := abs_le.1 (hd1 s')
      have h5 := hdist n
      have h6 := hd n
      have e1 := e s
      have e2 := e s'
      have h7 : α ^ n * (4 * C / (1 - α) + C) = 4 * (C * α ^ n / (1 - α)) + α ^ n * C := by
        ring
      rw [h7]
      linarith
    have ht : Tendsto (fun n : ℕ ↦ α ^ n * (4 * C / (1 - α) + C)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα).mul_const (4 * C / (1 - α) + C)
    exact ⟨h, ge_of_tendsto' ht hbound⟩
  -- A zero span makes `T h - h` constant.
  have hconst : ∀ s, T h s - h s = T h s₀ - h s₀ := fun s ↦ by
    have h1 := diff_le_span (fun s ↦ T h s - h s) s s₀
    have h2 := diff_le_span (fun s ↦ T h s - h s) s₀ s
    linarith
  have hsol : ∀ s, (T h s₀ - h s₀) + h s = T h s := fun s ↦ by linarith [hconst s]
  refine ⟨⟨T h s₀ - h s₀, h, hsol, (average_reward_verification hM hsol).2.2.1⟩, ?_⟩
  -- Uniqueness.
  intro ρ h₁ ρ' h₂ hs₁ hs₂
  have hspan : univ.sup' univ_nonempty (fun s ↦ h₁ s - h₂ s) -
      univ.inf' univ_nonempty (fun s ↦ h₁ s - h₂ s) ≤ 0 := by
    have e : (fun s ↦ T h₁ s - T h₂ s) = fun s ↦ (h₁ s - h₂ s) + (ρ - ρ') := by
      funext s
      linarith [hs₁ s, hs₂ s]
    have := item1 h₁ h₂
    rw [e, span_add_const] at this
    nlinarith [span_nonneg (fun s ↦ h₁ s - h₂ s)]
  have hc : ∀ s, h₂ s = h₁ s + (h₂ s₀ - h₁ s₀) := fun s ↦ by
    have h1 := diff_le_span (fun s ↦ h₁ s - h₂ s) s s₀
    have h2 := diff_le_span (fun s ↦ h₁ s - h₂ s) s₀ s
    linarith
  refine ⟨?_, ⟨h₂ s₀ - h₁ s₀, hc⟩⟩
  have e : h₂ = fun s ↦ h₁ s + (h₂ s₀ - h₁ s₀) := funext hc
  have h1 := hs₂ s₀
  rw [e, hT, bellman_add_const hM, ← hT] at h1
  simp only at h1
  linarith [hs₁ s₀]

/-- **Error bounds for value iteration and relative value iteration given a solution of the
average-reward optimality equation.** Let $M$ be a Markov decision process with finitely many states
and actions, at least one of each, real rewards $r(s, a)$ and transition probabilities $p(s, a, y)$
that are nonnegative and sum to $1$ over $y$. Let $T v(s) = \max_a \big( r(s, a) + \sum_y p(s, a, y)
v(y) \big)$ be the undiscounted Bellman operator and $\operatorname{sp} v = \max_s v(s) - \min_s
v(s)$. Let $\alpha$ be a real number with $\frac12 \sum_y |p(s, a, y) - p(s', a', y)| \le \alpha$
for all states $s \ne s'$ and all actions $a$, $a'$, and let $\rho$ and $h$ satisfy $\rho + h(s) = T
h(s)$ for every state $s$. Then:

1. for every function $V_0$ on the states and every $n$:
   $\operatorname{sp}(T^n V_0 - h) \le \alpha^n \operatorname{sp}(V_0 - h)$, and
   $|T^{n+1} V_0(s) - T^n V_0(s) - \rho| \le \alpha^n \operatorname{sp}(T V_0 - V_0)$ for every
   state $s$;
2. for every state $s_0$ and every sequence of functions $w_0, w_1, \dots$ with
   $w_{n+1}(s) = T w_n(s) - T w_n(s_0)$ (relative value iteration), and every $n$:
   $\max_s |w_{n+1}(s) - (h(s) - h(s_0))| \le \alpha^{n+1} \operatorname{sp}(w_0 - h)$ and
   $|T w_{n+1}(s_0) - \rho| \le \alpha^{n+1} \operatorname{sp}(T w_0 - w_0)$.

Source: the first bound of item 1 is in the proof of Theorem 2.2.1 (the case $J = 1$) of A.
Federgruen, *Markovian Control Problems: Functional Equations and Algorithms*, Mathematical Centre
Tracts 97, Mathematisch Centrum, Amsterdam, 1983, Chapter 2. Relative value iteration is from D. J.
White, *Dynamic programming, Markov chains, and the method of successive approximations*, Journal of
Mathematical Analysis and Applications 6(3), 373–376, 1963 (not read; unverified). Derived here,
with their proofs: the second bound of item 1 and the bounds of item 2. -/
theorem relativeValueIteration_converges (hM : M.Stochastic) {α : ℝ}
    (hP : ∀ s a s' a', s ≠ s' →
      MathlibExt.Probability.MarkovMixing.tvDist (M.prob s a) (M.prob s' a') ≤ α)
    {ρ : ℝ} {h : S → ℝ} (hsol : ∀ s, ρ + h s = bellman M 1 h s) :
    (∀ (V₀ : S → ℝ) (n : ℕ),
      univ.sup' univ_nonempty (fun s ↦ valueIteration M 1 n V₀ s - h s) -
          univ.inf' univ_nonempty (fun s ↦ valueIteration M 1 n V₀ s - h s) ≤
        α ^ n * (univ.sup' univ_nonempty (fun s ↦ V₀ s - h s) -
          univ.inf' univ_nonempty (fun s ↦ V₀ s - h s)) ∧
      ∀ s, |valueIteration M 1 (n + 1) V₀ s - valueIteration M 1 n V₀ s - ρ| ≤
        α ^ n * (univ.sup' univ_nonempty (fun s ↦ bellman M 1 V₀ s - V₀ s) -
          univ.inf' univ_nonempty (fun s ↦ bellman M 1 V₀ s - V₀ s))) ∧
    ∀ (s₀ : S) (w : ℕ → S → ℝ),
      (∀ n s, w (n + 1) s = bellman M 1 (w n) s - bellman M 1 (w n) s₀) → ∀ n,
        dist (w (n + 1)) (fun s ↦ h s - h s₀) ≤
          α ^ (n + 1) * (univ.sup' univ_nonempty (fun s ↦ w 0 s - h s) -
            univ.inf' univ_nonempty (fun s ↦ w 0 s - h s)) ∧
        |bellman M 1 (w (n + 1)) s₀ - ρ| ≤
          α ^ (n + 1) * (univ.sup' univ_nonempty (fun s ↦ bellman M 1 (w 0) s - w 0 s) -
            univ.inf' univ_nonempty (fun s ↦ bellman M 1 (w 0) s - w 0 s)) := by
  set T := bellman M 1 with hT
  have hα := nonneg_or_span_zero hP
  have hVI : ∀ (V₀ : S → ℝ) n, valueIteration M 1 (n + 1) V₀ = T (valueIteration M 1 n V₀) :=
    fun V₀ n ↦ Function.iterate_succ_apply' _ n V₀
  -- The span of `Tⁿ V₀ - h`.
  have part1 : ∀ (V₀ : S → ℝ) n,
      univ.sup' univ_nonempty (fun s ↦ valueIteration M 1 n V₀ s - h s) -
          univ.inf' univ_nonempty (fun s ↦ valueIteration M 1 n V₀ s - h s) ≤
        α ^ n * (univ.sup' univ_nonempty (fun s ↦ V₀ s - h s) -
          univ.inf' univ_nonempty (fun s ↦ V₀ s - h s)) := fun V₀ ↦
    span_le_pow hα (f := fun n s ↦ valueIteration M 1 n V₀ s - h s) fun n ↦ by
      have e : (fun s ↦ valueIteration M 1 (n + 1) V₀ s - h s) =
          fun s ↦ (T (valueIteration M 1 n V₀) s - T h s) + ρ := by
        funext s
        rw [hVI]
        linarith [hsol s]
      rw [e, span_add_const]
      exact span_bellman_sub_le hM hP _ _
  -- The differences `Tⁿ⁺¹ V₀ - Tⁿ V₀`.
  have part2 : ∀ (V₀ : S → ℝ) n s,
      |valueIteration M 1 (n + 1) V₀ s - valueIteration M 1 n V₀ s - ρ| ≤
        α ^ n * (univ.sup' univ_nonempty (fun s ↦ T V₀ s - V₀ s) -
          univ.inf' univ_nonempty (fun s ↦ T V₀ s - V₀ s)) := by
    intro V₀ n s
    set d : ℕ → S → ℝ :=
      fun n s ↦ valueIteration M 1 (n + 1) V₀ s - valueIteration M 1 n V₀ s with hddef
    have hd := span_le_pow hα (f := d) fun n ↦ by
      have e : d (n + 1) = fun s ↦ T (valueIteration M 1 (n + 1) V₀) s -
          T (valueIteration M 1 n V₀) s := by
        funext s
        simp only [hddef]
        rw [hVI V₀ (n + 1), hVI V₀ n]
      rw [e]
      exact span_bellman_sub_le hM hP _ _
    have hd0 : d 0 = fun s ↦ T V₀ s - V₀ s := rfl
    have hg := gain_mem hM hsol (valueIteration M 1 n V₀)
    have e : (fun s ↦ T (valueIteration M 1 n V₀) s - valueIteration M 1 n V₀ s) = d n := by
      funext s
      simp only [hddef]
      rw [hVI]
    rw [e] at hg
    have h1 := le_sup' (d n) (mem_univ s)
    have h2 := inf'_le (d n) (mem_univ s)
    have h3 := hd n
    rw [hd0] at h3
    rw [abs_le]
    constructor <;> simp only [hddef] at h1 h2 hg ⊢ <;> linarith [hg.1, hg.2]
  refine ⟨fun V₀ n ↦ ⟨part1 V₀ n, part2 V₀ n⟩, fun s₀ w hw n ↦ ?_⟩
  -- Relative value iteration is value iteration shifted by constants.
  have hshift : ∀ n, ∃ c : ℝ, w n = fun s ↦ valueIteration M 1 n (w 0) s + c := by
    intro n
    induction n with
    | zero => exact ⟨0, funext fun s ↦ by simp [valueIteration]⟩
    | succ n ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨-valueIteration M 1 (n + 1) (w 0) s₀, funext fun s ↦ ?_⟩
      rw [hw n s, hc, hT, bellman_add_const hM, ← hT, hVI]
      ring
  have hwn : w (n + 1) = fun s ↦ valueIteration M 1 (n + 1) (w 0) s -
      valueIteration M 1 (n + 1) (w 0) s₀ := by
    obtain ⟨c, hc⟩ := hshift n
    funext s
    rw [hw n s, hc, hT, bellman_add_const hM, ← hT, hVI]
    ring
  have hp1 := part1 (w 0) (n + 1)
  constructor
  · refine (dist_pi_le_iff ((span_nonneg _).trans hp1)).2 fun s ↦ ?_
    rw [Real.dist_eq, hwn, abs_le]
    have h1 := diff_le_span (fun s ↦ valueIteration M 1 (n + 1) (w 0) s - h s) s s₀
    have h2 := diff_le_span (fun s ↦ valueIteration M 1 (n + 1) (w 0) s - h s) s₀ s
    constructor <;> linarith
  · have hTw : T (w (n + 1)) s₀ = valueIteration M 1 (n + 2) (w 0) s₀ -
        valueIteration M 1 (n + 1) (w 0) s₀ := by
      have e : w (n + 1) = fun s ↦ valueIteration M 1 (n + 1) (w 0) s +
          -valueIteration M 1 (n + 1) (w 0) s₀ := by
        rw [hwn]
        funext s
        ring
      rw [e, hT, bellman_add_const hM, ← hT, ← hVI]
      ring
    rw [hTw]
    exact part2 (w 0) (n + 1) s₀

end Cslib.Algorithms.Lean.MarkovDecision
