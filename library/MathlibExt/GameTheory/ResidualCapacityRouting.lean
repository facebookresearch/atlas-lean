/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SelfishRouting
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Tactic

/-!
# Routing with reciprocal residual-capacity latencies

The real latency of a routing instance is needed only below capacity. For comparisons we charge
infinity for an inadmissible flow or a saturated edge, rather than using real division at zero.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 8.5, p. 166 (latency family and equilibrium slack condition). The finite multicommodity comparison with coefficient $(1+1/\sqrt\beta)/2$ is proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SelfishRouting.ResidualCapacity

open Finset RoutingInstance
open scoped ENNReal

/-- **Latency from an edge's unused capacity.**
For positive real capacity $c$ and nonnegative real traffic $x$, the latency per unit is
$1/(c-x)$ if $x<c$, and infinity otherwise. The formula also defines a function on real inputs.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 8.5, p. 166 (edge latency on nonnegative loads and positive capacities). The comparison results using this extended-nonnegative-real encoding are proved here. -/
noncomputable def latency (c x : ℝ) : ℝ≥0∞ :=
  if x < c then ENNReal.ofReal (1 / (c - x)) else ⊤

variable {E I P : Type*} [Fintype E] [Fintype P] [DecidableEq E] [DecidableEq I]

/-- **Total latency of a capacity-constrained multicommodity routing.**
For a finite edge set and a finite path set with designated commodities, take real edge
capacities, a real demand for each commodity, and a real flow on each path. Negative path
flow or failure to meet any demand gives infinite cost. Otherwise each edge contributes its
load times its residual-capacity latency. With positive capacities a load at or above capacity
therefore gives infinite total cost.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 8.5, p. 166 (infinite latency at capacity). The path-flow formulation with a demand-admission penalty and its comparison theorem are developed and proved here. -/
noncomputable def total (N : RoutingInstance E I P) (c : E → ℝ) (r : I → ℝ) (f : P → ℝ) :
    ℝ≥0∞ := open scoped Classical in
  if N.IsFeasible r f then ∑ e, ENNReal.ofReal (N.edgeFlow f e) * latency (c e) (N.edgeFlow f e)
  else ⊤

private lemma finite_total (N : RoutingInstance E I P) {c : E → ℝ} {r : I → ℝ} {f : P → ℝ}
    (law : ∀ e x, 0 ≤ x → x < c e → N.latency e x = 1 / (c e - x))
    (hf : N.IsFeasible r f) (room : ∀ e, N.edgeFlow f e < c e) :
    total N c r f = ENNReal.ofReal (N.cost f) := by
  classical
  have ht (e : E) := law e _ (edgeFlow_nonneg hf.1 e) (room e)
  have pos (e : E) : 0 ≤ N.latency e (N.edgeFlow f e) := by rw [ht]; positivity [room e]
  rw [total, ite_eq_left hf, cost, ENNReal.ofReal_sum_of_nonneg (fun e _ =>
    mul_nonneg (pos e) (edgeFlow_nonneg hf.1 e))]
  apply sum_congr rfl; intro e _
  rw [mul_comm (N.latency ..), ENNReal.ofReal_mul (edgeFlow_nonneg hf.1 e), ht,
    latency, ite_eq_left (room e)]

private lemma infinite_total (N : RoutingInstance E I P) {c : E → ℝ} {r : I → ℝ} {g : P → ℝ}
    (hc : ∀ e, 0 < c e) (h : ¬ (N.IsFeasible r g ∧ ∀ e, N.edgeFlow g e < c e)) :
    total N c r g = ⊤ := by
  classical
  by_cases feasible : N.IsFeasible r g
  · obtain ⟨e, he⟩ : ∃ e, ¬ N.edgeFlow g e < c e := not_forall.mp (fun hr => h ⟨feasible, hr⟩)
    rw [total, ite_eq_left feasible]; apply ENNReal.sum_eq_top.mpr
    exact ⟨e, mem_univ _, by rw [latency, ite_eq_right he, ENNReal.mul_top
      (ENNReal.ofReal_pos.mpr ((hc e).trans_le (le_of_not_gt he))).ne']⟩
  · simp [total, feasible]

-- Clearing the positive denominators leaves a square and the nonnegative slack term
-- x ((1-t²)c-x), with t the square root of the guaranteed residual fraction.
private lemma edge_estimate {c x y t : ℝ} (ht : 0 < t) (hx : 0 ≤ x)
    (xc : x < c) (yc : y < c) (reserve : x ≤ (1 - t ^ 2) * c) :
    (1 + t) * (1 / (c - x) * y) ≤ (1 + t) * (1 / (c - y) * y) +
      (1 - t) * (1 / (c - x) * x) := by
  have h := add_nonneg (sq_nonneg ((1 + t) * y - x)) (mul_nonneg hx (sub_nonneg.mpr reserve))
  have poly : (1 + t) * (y * (x - y)) ≤ (1 - t) * x * (c - y) := by
    apply le_of_sub_nonneg
    apply nonneg_of_mul_nonneg_right (a := 1 + t) _ (by linarith)
    nlinarith only [h]
  have a := sub_pos.mpr xc
  have b := sub_pos.mpr yc
  field_simp; nlinarith only [poly]

/-- **Efficiency bound for a Wardrop flow with a uniform fraction of unused capacity.**
Consider a finite nonatomic routing network with finitely many commodities and paths, positive
real edge capacities, and per-unit latency $1/(c_e-x)$ below capacity. A nonnegative path flow
$f$ meets each demand; each used path has least latency among its commodity's paths. Suppose
$0<\beta\le1$ and the equilibrium load on each edge is at most $(1-\beta)c_e$. Then the total
latency of $f$ is finite and at most $(1+1/\sqrt\beta)/2$ times the cost of every real comparison
flow. A flow violating nonnegativity or demand, or reaching any capacity, has infinite cost.
The real-valued network latencies need not satisfy any condition outside their physical domain.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 8.5, p. 166 (reciprocal latencies and the unused-capacity hypothesis). The positive-factor inequality, with explicit parameter range, finite multicommodity path sets and infinite-cost comparisons, is proved here. -/
theorem wardrop_comparison [Finite I] (N : RoutingInstance E I P) (c : E → ℝ) (hc : ∀ e, 0 < c e)
    (law : ∀ e x, 0 ≤ x → x < c e → N.latency e x = 1 / (c e - x))
    (r : I → ℝ) (f : P → ℝ) (hf : N.IsFeasible r f) (hw : N.IsWardrop f)
    (β : ℝ) (hβ : 0 < β) (hβ' : β ≤ 1) (load : ∀ e, N.edgeFlow f e ≤ (1 - β) * c e) :
    total N c r f ≠ ⊤ ∧ ∀ g : P → ℝ, total N c r f ≤
      ENNReal.ofReal ((1 + 1 / Real.sqrt β) / 2) * total N c r g := by
  let t := Real.sqrt β
  have tp : 0 < t := Real.sqrt_pos.mpr hβ
  have sq : t ^ 2 = β := Real.sq_sqrt hβ.le
  have room (e : E) : N.edgeFlow f e < c e := (load e).trans_lt (by nlinarith [mul_pos hβ (hc e)])
  rw [finite_total N law hf room]
  refine ⟨ENNReal.ofReal_ne_top, fun g => ?_⟩
  let K := (1 + 1 / t) / 2
  change ENNReal.ofReal (N.cost f) ≤ ENNReal.ofReal K * total N c r g
  have tk : t ≤ 1 := Real.sqrt_le_one.mpr hβ'
  have reciprocal : 1 ≤ 1 / t := (one_le_div₀ tp).mpr tk
  have k1 : 1 ≤ K := by dsimp [K]; linarith
  have kp : 0 < K := zero_lt_one.trans_le k1
  by_cases ok : N.IsFeasible r g ∧ ∀ e, N.edgeFlow g e < c e
  · obtain ⟨hg, spare⟩ := ok
    rw [finite_total N law hg spare, ← ENNReal.ofReal_mul kp.le]; apply ENNReal.ofReal_le_ofReal
    let X := N.edgeFlow f
    let Y := N.edgeFlow g
    have F (e : E) := law e _ (edgeFlow_nonneg hf.1 e) (room e)
    have G (e : E) := law e _ (edgeFlow_nonneg hg.1 e) (spare e)
    have point (e : E) : (1 + t) * (N.latency e (X e) * Y e) ≤
        (1 + t) * (N.latency e (Y e) * Y e) + (1 - t) * (N.latency e (X e) * X e) := by
      dsimp only [X, Y]; rw [F, G]
      exact edge_estimate tp (edgeFlow_nonneg hf.1 e) (room e) (spare e) (sq ▸ load e)
    have h := sum_le_sum (s := univ) (fun e _ => point e)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at h
    have vi := hw.cost_le_sum_latency_mul_edgeFlow hf hg
    have lhs := mul_le_mul_of_nonneg_left vi (by linarith : 0 ≤ 1 + t)
    change (1 + t) * _ ≤ (1 + t) * N.cost g + (1 - t) * N.cost f at h
    have hx := lhs.trans h
    have num : 2 * t * N.cost f ≤ (1 + t) * N.cost g := by linarith only [hx]
    have id : (1 + t) / (2 * t) = K := by dsimp [K]; field_simp; ring
    rw [← id, div_mul_eq_mul_div]; apply (le_div_iff₀ (by positivity)).mpr
    linarith only [num]
  · rw [infinite_total N hc ok, ENNReal.mul_top (ENNReal.ofReal_pos.mpr kp).ne']; exact le_top

/-- **Equilibrium cost versus the infimum for reciprocal residual-capacity latencies.**
Let a finite nonatomic routing instance have finitely many commodities and paths, positive
capacities, and edge delay $1/(c_e-x)$ for nonnegative loads below capacity. Let a feasible
Wardrop flow for given demands leave at least a fraction $0<\beta\le1$ of every capacity unused.
Its total latency is at most $(1+1/\sqrt\beta)/2$ times the infimum over all real path flows,
where failure to meet demand, negative path flow, or an edge at or above capacity costs infinity.
No positive optimum or attainment assumption is needed.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 8.5, p. 166 (routing question with a residual-capacity hypothesis). The positive coefficient and infimum formulation for finite multicommodity networks, including zero demand, are proved here. -/
theorem wardrop_le_optimum [Finite I] (N : RoutingInstance E I P) (c : E → ℝ) (hc : ∀ e, 0 < c e)
    (law : ∀ e x, 0 ≤ x → x < c e → N.latency e x = 1 / (c e - x))
    (r : I → ℝ) (f : P → ℝ) (hf : N.IsFeasible r f) (hw : N.IsWardrop f)
    (β : ℝ) (hβ : 0 < β) (hβ' : β ≤ 1) (load : ∀ e, N.edgeFlow f e ≤ (1 - β) * c e) :
    total N c r f ≤ ENNReal.ofReal ((1 + 1 / Real.sqrt β) / 2) * ⨅ g, total N c r g := by
  rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top]
  exact le_iInf (wardrop_comparison N c hc law r f hf hw β hβ hβ' load).2

end MathlibExt.GameTheory.SelfishRouting.ResidualCapacity
