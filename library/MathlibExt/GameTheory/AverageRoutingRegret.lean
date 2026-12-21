/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SelfishRouting
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic

/-!
# Time-averaged regret and edge-load fluctuations for affine routing

Compare the average daily cost with the costs of keeping a fixed alternative route. The
comparison for the average flow is different: it evaluates edge costs only at mean load.
The difference is exactly a slope-weighted sum of edge variances. In particular this is an
average-user incentive bound, not a uniform bound for every path in the support.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SelfishRouting.RoutingInstance

open Finset
open scoped BigOperators

variable {D E I P : Type*} [Fintype D] [Nonempty D] [Fintype E] [Fintype P]
variable [DecidableEq E] [DecidableEq I] (N : RoutingInstance E I P)

/-- **Mean path flow over a finite collection of days.** Average the load of each path across
uniformly weighted days. Averaging feasible routings for a fixed demand preserves that demand.

Source: A. Blum and Y. Mansour, [*Learning, Regret Minimization, and Equilibria*](http://www.cs.cmu.edu/~avrim/ML10/regret-chapter.pdf),
*Algorithmic Game Theory* (2007), Chapter 4, Theorem 4.18, pp. 25–26 of the author-hosted chapter,
uses the average of finitely many unit-demand, single-commodity routings. The coordinate average
on arbitrary finite path and day types is defined here. -/
noncomputable def timeMean {D P : Type*} [Fintype D] (f : D → P → ℝ) (p : P) : ℝ := 𝔼 t, f t p

omit [Fintype E] [DecidableEq E] in
private theorem feasible_mean {f : D → P → ℝ} {r : I → ℝ} (hf : ∀ t, N.IsFeasible r (f t)) :
    N.IsFeasible r (timeMean f) := by
  refine ⟨fun p => expect_nonneg fun t _ => (hf t).1 p, ?_⟩
  intro i; unfold timeMean; rw [← expect_sum_comm]
  simp only [(hf _).2, Fintype.expect_const]

omit [Nonempty D] [Fintype E] [DecidableEq I] in
private theorem mean_edge (f : D → P → ℝ) (e : E) :
    N.edgeFlow (timeMean f) e = 𝔼 t, N.edgeFlow (f t) e := by
  unfold edgeFlow timeMean; rw [expect_sum_comm]

private theorem mean_quad (x : D → ℝ) (a b : ℝ) :
    (𝔼 t, (a * x t + b) * x t) = (a * (𝔼 t, x t) + b) * (𝔼 t, x t) +
      a * 𝔼 t, (x t - 𝔼 u, x u) ^ 2 := by
  let z := 𝔼 t, x t
  have one (t) : (a * x t + b) * x t =
      a * (x t - z) ^ 2 + ((2 * a * z + b) * x t - a * z ^ 2) := by ring
  simp_rw [one]; rw [expect_add_distrib, expect_sub_distrib, ← mul_expect, ← mul_expect,
    Fintype.expect_const]; change _ = (a * z + b) * z + a * 𝔼 t, (x t - z) ^ 2
  dsimp only [z]; ring

omit [Fintype E] [DecidableEq I] in
private theorem commute_path (f : D → P → ℝ) {a b : E → ℝ}
    (haff : ∀ e x, N.latency e x = a e * x + b e) (p : P) :
    (𝔼 t, N.pathLatency (f t) p) = N.pathLatency (timeMean f) p := by
  unfold pathLatency; rw [expect_sum_comm]; apply sum_congr rfl; intro e _
  simp_rw [haff]; rw [expect_add_distrib, ← mul_expect, Fintype.expect_const, N.mean_edge]

omit [DecidableEq I] in
/-- **Average total routing cost and the variance penalty.** On nonempty finitely many days let
flows be given on a finite routing instance, with affine edge latency $a_e x+b_e$. Average daily
cost exceeds cost at the mean flow by exactly the sum of $a_e$ times the mean squared variation
of each edge load. The identity requires neither nonnegative slopes nor a demand constraint.

Source: A. Blum and Y. Mansour, [*Learning, Regret Minimization, and Equilibria*](http://www.cs.cmu.edu/~avrim/ML10/regret-chapter.pdf),
*Algorithmic Game Theory* (2007), Chapter 4, Theorem 4.18 and its proof, pp. 25–26 of the
author-hosted chapter, uses a convexity inequality for total cost at the mean flow in the
unit-demand linear-latency model. The exact affine variance identity is proved here. -/
theorem mean_cost_variance (f : D → P → ℝ) {a b : E → ℝ}
    (haff : ∀ e x, N.latency e x = a e * x + b e) :
    (𝔼 t, N.cost (f t)) = N.cost (timeMean f) +
      ∑ e, a e * 𝔼 t, (N.edgeFlow (f t) e - N.edgeFlow (timeMean f) e) ^ 2 := by
  unfold cost; rw [expect_sum_comm, ← sum_add_distrib]; apply sum_congr rfl; intro e _
  simp_rw [haff, mean_edge]; exact mean_quad _ _ _

omit [DecidableEq I] in
/-- **When averaging leaves total cost unchanged.** For finitely many days with nondecreasing
affine edge latencies, mean cost equals cost at the mean flow exactly when each edge with
positive slope carries its mean load every day. Zero-slope edges may vary freely.

Source: A. Blum and Y. Mansour, [*Learning, Regret Minimization, and Equilibria*](http://www.cs.cmu.edu/~avrim/ML10/regret-chapter.pdf),
*Algorithmic Game Theory* (2007), Chapter 4, Theorem 4.18, p. 26 of the author-hosted chapter,
compares the two costs and discusses variations in edge loads. The equality criterion,
including the distinction between positive and zero slopes, is proved here. -/
theorem mean_cost_eq_iff (f : D → P → ℝ) {a b : E → ℝ} (ha : ∀ e, 0 ≤ a e)
    (haff : ∀ e x, N.latency e x = a e * x + b e) :
    (𝔼 t, N.cost (f t)) = N.cost (timeMean f) ↔
      ∀ e, 0 < a e → ∀ t, N.edgeFlow (f t) e = N.edgeFlow (timeMean f) e := by
  rw [N.mean_cost_variance f haff, add_eq_left]
  rw [sum_eq_zero_iff_of_nonneg fun e _ => mul_nonneg (ha e) (expect_nonneg fun _ _ => sq_nonneg _)]
  constructor
  · intro h e he
    have hz := (mul_eq_zero.mp (h e (mem_univ e))).resolve_left he.ne'
    have ez := (expect_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hz
    intro t; have ht := ez t (mem_univ t); nlinarith
  · intro h e _; by_cases he : a e = 0
    · rw [he, zero_mul]
    · simp [h e (lt_of_le_of_ne (ha e) (Ne.symm he))]

/-- **Aggregate routing regret bounds the incentive to switch at the average flow.**
Let finitely many nonempty days of single-commodity flows route one unit of demand, on finite
nonempty paths with nondecreasing affine edge latencies. If mean user cost minus the best
fixed path's mean latency is at most $\varepsilon$, then the mean flow is feasible and its
average user saves at most $\varepsilon$ by switching to a cheapest path. Regret is the sum of
this nonnegative saving and the slope-weighted edge-load variances.

Source: A. Blum and Y. Mansour, [*Learning, Regret Minimization, and Equilibria*](http://www.cs.cmu.edu/~avrim/ML10/regret-chapter.pdf),
*Algorithmic Game Theory* (2007), Chapter 4, Theorem 4.18, pp. 25–26 of the author-hosted chapter,
gives the mean-flow incentive bound for linear latencies and one unit of traffic between a
single pair of terminals. The exact decomposition with affine intercepts on abstract path sets
and the explicit finite-sample variance term are proved here. -/
theorem mean_flow_incentive {E P D : Type*} [Fintype E] [Fintype P] [Nonempty P]
    [Fintype D] [Nonempty D] [DecidableEq E] (N : RoutingInstance E Unit P) (f : D → P → ℝ)
    (hf : ∀ t, N.IsFeasible (fun _ => 1) (f t)) {a b : E → ℝ} (ha : ∀ e, 0 ≤ a e)
    (haff : ∀ e x, N.latency e x = a e * x + b e) (ε : ℝ) :
    let fixed := univ.inf' univ_nonempty fun p => 𝔼 t, N.pathLatency (f t) p
    let gap := N.cost (timeMean f) - univ.inf' univ_nonempty (N.pathLatency (timeMean f))
    let reg := (𝔼 t, N.cost (f t)) - fixed
    reg ≤ ε → N.IsFeasible (fun _ => 1) (timeMean f) ∧ 0 ≤ gap ∧ gap ≤ ε ∧
      reg = gap + ∑ e, a e * 𝔼 t, (N.edgeFlow (f t) e - N.edgeFlow (timeMean f) e) ^ 2 := by
  intro fixed gap reg hreg
  have feq : fixed = univ.inf' univ_nonempty (N.pathLatency (timeMean f)) := by
    dsimp [fixed]; simp_rw [N.commute_path f haff]
  have id : reg = gap + ∑ e, a e * 𝔼 t, (N.edgeFlow (f t) e - N.edgeFlow (timeMean f) e) ^ 2 := by
    dsimp [reg, gap]; rw [feq, N.mean_cost_variance f haff]; ring
  have vpos : 0 ≤ ∑ e, a e * 𝔼 t, (N.edgeFlow (f t) e - N.edgeFlow (timeMean f) e) ^ 2 :=
    sum_nonneg fun e _ => mul_nonneg (ha e) (expect_nonneg fun _ _ => sq_nonneg _)
  have feas := N.feasible_mean hf
  have mass : ∑ p, timeMean f p = 1 := by simpa using feas.2 ()
  have gap0 : 0 ≤ gap := by
    unfold gap; rw [sub_nonneg, N.cost_eq_sum_pathLatency_mul]
    let v := univ.inf' univ_nonempty (N.pathLatency (timeMean f))
    calc
      v = ∑ p, v * timeMean f p := by rw [← mul_sum, mass, mul_one]
      _ ≤ _ := sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (inf'_le _ hp) (feas.1 p)
  exact ⟨feas, gap0, by linarith, id⟩

end MathlibExt.GameTheory.SelfishRouting.RoutingInstance
