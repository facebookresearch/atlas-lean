/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.WardropExistence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Wardrop equilibria minimize total delay for common-degree power latencies

There is no edge-specific intercept. On any nonnegative flow the integral of each edge delay
is its contribution to total cost divided by the common degree plus one. In the linear case
the equilibrium variational inequality also controls the squared edge-load error.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SelfishRouting.RoutingInstance

open Finset

variable {E I P : Type*} [Fintype E] [Fintype P] [DecidableEq E] [DecidableEq I]
variable {N : SelfishRouting.RoutingInstance E I P}

omit [DecidableEq I] in
private theorem power_potential {a : E → ℝ} {p : ℝ} (hp : 0 ≤ p)
    (lat : ∀ e x, 0 ≤ x → N.latency e x = a e * x ^ p) {f : P → ℝ} (hf : ∀ i, 0 ≤ f i) :
    N.beckmannPotential f = N.cost f / (p + 1) := by
  rw [N.beckmannPotential_eq_sum_integral hf, cost, sum_div]
  apply sum_congr rfl; intro e _
  have hx := N.edgeFlow_nonneg hf e
  rw [intervalIntegral.integral_congr (g := fun x => a e * x ^ p) (by
    rw [Set.uIcc_of_le hx]; intro x h; exact lat e x h.1)]
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
    Real.zero_rpow (by linarith : p + 1 ≠ 0), sub_zero, lat e _ hx]
  by_cases z : N.edgeFlow f e = 0
  · rw [z, Real.zero_rpow (by linarith : p + 1 ≠ 0)]; ring
  · rw [Real.rpow_add_one z]; ring

/-- **Wardrop equilibria are exactly the minimum-cost flows for common-degree power delays.**
Take a finite nonatomic routing instance with commodities, paths and edges, and fix the demand
for each commodity. Every edge at nonnegative load $x$ has delay $a_e x^p$, with $a_e\ge0$
and the same real $p\ge0$ on every edge. For $p=0$ the power is one even at zero load.
A feasible path flow uses only minimum-delay paths for each commodity if and only if its total
travel time is minimal over all feasible flows for these demands. This includes the case of
zero optimal cost, without dividing by that cost.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 8.3, p. 166, asks for price of anarchy one with unit demand
between one origin and destination and linear delays without intercepts. The equivalence with
cost minimization for multiple commodities, zero cost and all common real degrees $p\ge0$
is proved here. -/
theorem isWardrop_iff_minimizes_cost_of_power [Finite I] {p : ℝ} {a : E → ℝ} (hp : 0 ≤ p)
    (ha : ∀ e, 0 ≤ a e) (lat : ∀ e x, 0 ≤ x → N.latency e x = a e * x ^ p)
    {r : I → ℝ} {f : P → ℝ} (hf : N.IsFeasible r f) :
    N.IsWardrop f ↔ ∀ g, N.IsFeasible r g → N.cost f ≤ N.cost g := by
  have cont (e) : ContinuousOn (N.latency e) (Set.Ici 0) :=
    (continuous_const.mul (Real.continuous_rpow_const hp)).continuousOn.congr
      (fun x hx => lat e x hx)
  have mono (e) : MonotoneOn (N.latency e) (Set.Ici 0) := by
    intro x hx y hy hxy; rw [lat e x hx, lat e y hy]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxy hp) (ha e)
  rw [N.isWardrop_iff_isMinOn_beckmannPotential cont mono hf, isMinOn_iff]
  have eqv (g : P → ℝ) (hg : N.IsFeasible r g) : N.beckmannPotential f ≤ N.beckmannPotential g ↔
      N.cost f ≤ N.cost g := by
    rw [power_potential hp lat hf.1, power_potential hp lat hg.1]
    exact div_le_div_iff_of_pos_right (by linarith)
  exact ⟨fun H g hg => (eqv g hg).mp (H g hg), fun H g hg => (eqv g hg).mpr (H g hg)⟩

/-- **Excess cost bounds squared load differences for linear delays.**
Suppose each edge of a finite nonatomic network has delay $a_e x$ at nonnegative load $x$,
where $a_e\ge0$. For any feasible Wardrop flow $f$ and any other flow $g$ feasible for the
same commodity demands, the increase in total cost from $f$ to $g$ is at least the sum of
$a_e(g_e-f_e) ^ 2$ over all edges, with $f_e,g_e$ their respective edge loads. Edges with
positive slope therefore have identical loads whenever the two flows have the same cost.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 8.3, p. 166, asks for efficiency of a unit-demand equilibrium
in a network with linear, zero-intercept delays. The multicommodity lower bound on excess
cost and the conclusion about positive-slope edge loads are proved here. -/
theorem IsWardrop.linear_load_gap [Finite I] {a : E → ℝ}
    (ha : ∀ e, 0 ≤ a e) (lat : ∀ e x, 0 ≤ x → N.latency e x = a e * x) {r : I → ℝ} {f g : P → ℝ}
    (hw : N.IsWardrop f) (hf : N.IsFeasible r f) (hg : N.IsFeasible r g) :
    (∑ e, a e * (N.edgeFlow g e - N.edgeFlow f e) ^ 2) ≤ N.cost g - N.cost f ∧
      (N.cost g = N.cost f → ∀ e, 0 < a e → N.edgeFlow g e = N.edgeFlow f e) := by
  have vi := hw.cost_le_sum_latency_mul_edgeFlow hf hg
  have sumId : (∑ e, a e * (N.edgeFlow g e - N.edgeFlow f e) ^ 2) =
      N.cost g + N.cost f - 2 * ∑ e, N.latency e (N.edgeFlow f e) * N.edgeFlow g e := by
    unfold cost; rw [← sum_add_distrib, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl; intro e _
    rw [lat e _ (N.edgeFlow_nonneg hf.1 e), lat e _ (N.edgeFlow_nonneg hg.1 e)]; ring
  have gap : (∑ e, a e * (N.edgeFlow g e - N.edgeFlow f e) ^ 2) ≤ N.cost g - N.cost f := by
    linarith
  refine ⟨gap, fun eq e pos => ?_⟩
  have lb := single_le_sum (s := univ) (f := fun j => a j * (N.edgeFlow g j - N.edgeFlow f j) ^ 2)
    (fun j _ => mul_nonneg (ha j) (sq_nonneg _)) (mem_univ e)
  have ze : a e * (N.edgeFlow g e - N.edgeFlow f e) ^ 2 ≤ 0 := by linarith
  have := nonpos_of_mul_nonpos_right ze pos; nlinarith [sq_nonneg (N.edgeFlow g e - N.edgeFlow f e)]

end MathlibExt.GameTheory.SelfishRouting.RoutingInstance
