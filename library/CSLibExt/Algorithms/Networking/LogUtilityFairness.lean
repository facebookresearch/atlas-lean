/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Networking.ProportionalFairness
public import CSLibExt.Algorithms.Networking.UtilityFairness
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.EReal.BigOperators

/-!
# Logarithmic utility and proportional fairness

At a positive allocation the directional derivative of weighted logarithmic utility is the
weighted sum of proportional changes. Conversely, the tangent bound for the logarithm bounds
the gain of every positive competitor; a competitor with a zero rate has utility $-\infty$.
We use a capacity penalty that permits equality, so a saturated link incurs no cost.

## References

* [J.-Y. Le Boudec, *Rate Adaptation, Congestion Control and Fairness: A Tutorial*,
  §§1.2.2–1.2.3][leboudec2021rate]
-/

@[expose] public section

namespace Cslib.Algorithms.Networking.RateNetwork

variable {L S : ℕ} (N : RateNetwork L S)

/-- **Capacity barrier.** On link $l$ of capacity $c_l$, the cost is $g_l(f)=0$ for
$f\le c_l$ and $g_l(f)=+\infty$ for $f>c_l$. In particular the capacity itself is admissible. -/
noncomputable def capacityBarrier (l : Fin L) (f : ℝ) : EReal :=
  if f ≤ N.capacity l then 0 else ⊤

/-- **Logarithmic rate utility.** For weight $w$ the utility is $u(r)=w\ln r$ when $r>0$
and $u(r)=-\infty$ otherwise. The weight is positive in the fairness criterion; $w=1$ gives
ordinary logarithmic utility. -/
noncomputable def weightedLogUtility (w r : ℝ) : EReal :=
  if 0 < r then ((w * Real.log r : ℝ) : EReal) else ⊥

/-- **Weighted proportional fairness.** For positive weights $w_s$, a feasible rate vector
$x$ with every $x_s>0$ is weighted proportionally fair if every feasible $y$ satisfies
$\sum_s w_s (y_s-x_s)/x_s\le 0$. Competing rates may be zero. -/
def IsWeightedProportionallyFair (w x : Fin S → ℝ) : Prop :=
  (∀ s, 0 < w s) ∧ x ∈ N.feasible ∧ (∀ s, 0 < x s) ∧
    ∀ y ∈ N.feasible, ∑ s, w s * ((y s - x s) / x s) ≤ 0

private theorem cost_sum_eq_zero {y : Fin S → ℝ} (hy : y ∈ N.feasible) :
    (∑ l, N.capacityBarrier l (∑ s, N.routing l s * y s)) = 0 := by
  delta capacityBarrier
  simp [(N.mem_feasible_iff.mp hy).2]

private theorem utility_sum_pos_rates (w z : Fin S → ℝ) (hz : ∀ s, 0 < z s) :
    ∑ s, weightedLogUtility (w s) (z s) = ((∑ s, w s * Real.log (z s) : ℝ) : EReal) := by
  delta weightedLogUtility
  simp [hz, EReal.coe_finsetSum]

private theorem utility_sum_eq_bot (w z : Fin S → ℝ) (hz : ¬ ∀ s, 0 < z s) :
    ∑ s, weightedLogUtility (w s) (z s) = ⊥ := by
  obtain ⟨s, hs⟩ := not_forall.mp hz
  have hterm : weightedLogUtility (w s) (z s) = ⊥ := by
    delta weightedLogUtility
    simp [hs]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), hterm, EReal.bot_add]

variable {N}

private theorem utilityFair_iff_log_sum {w x : Fin S → ℝ} :
    N.IsUtilityFair (fun s => weightedLogUtility (w s)) N.capacityBarrier x ↔
      x ∈ N.feasible ∧ (∀ s, 0 < x s) ∧ ∀ y ∈ N.feasible, (∀ s, 0 < y s) →
        ∑ s, w s * Real.log (y s) ≤ ∑ s, w s * Real.log (x s) := by
  constructor
  · rintro ⟨hxf, hmax⟩
    have hx : ∀ s, 0 < x s := by
      by_contra hn
      obtain ⟨r, hr, hrf⟩ := N.exists_pos_const_mem_feasible
      have hbound := hmax _ hrf
      rw [N.cost_sum_eq_zero hrf, N.cost_sum_eq_zero hxf, sub_zero, sub_zero,
        utility_sum_pos_rates w _ (fun _ => hr), utility_sum_eq_bot w x hn, le_bot_iff] at hbound
      exact EReal.coe_ne_bot _ hbound
    refine ⟨hxf, hx, fun y hy hp => ?_⟩
    simpa only [N.cost_sum_eq_zero hy, N.cost_sum_eq_zero hxf, sub_zero,
      utility_sum_pos_rates w y hp, utility_sum_pos_rates w x hx, EReal.coe_le_coe_iff]
      using hmax y hy
  · rintro ⟨hxf, hx, hmax⟩
    refine ⟨hxf, fun y hy => ?_⟩
    rw [N.cost_sum_eq_zero hy, N.cost_sum_eq_zero hxf, sub_zero, sub_zero]
    by_cases hp : ∀ s, 0 < y s
    · rw [utility_sum_pos_rates w y hp, utility_sum_pos_rates w x hx, EReal.coe_le_coe_iff]
      exact hmax y hy hp
    · rw [utility_sum_eq_bot w y hp]
      exact bot_le

private theorem log_sum_hasDerivAt (w x y : Fin S → ℝ) (hx : ∀ s, 0 < x s) :
    HasDerivAt (fun t => ∑ s, w s * Real.log (x s + t * (y s - x s)))
      (∑ s, w s * ((y s - x s) / x s)) 0 := by
  apply HasDerivAt.fun_sum
  intro s _
  have hline : HasDerivAt (fun t : ℝ => x s + t * (y s - x s)) (y s - x s) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (y s - x s)).const_add (x s))
  have hne : x s + 0 * (y s - x s) ≠ 0 := by simpa using (hx s).ne'
  simpa using (hline.log hne).const_mul (w s)

private theorem proportional_change_nonpos {w x : Fin S → ℝ} (hx : ∀ s, 0 < x s)
    (hxf : x ∈ N.feasible) (hmax : ∀ z ∈ N.feasible, (∀ s, 0 < z s) →
      ∑ s, w s * Real.log (z s) ≤ ∑ s, w s * Real.log (x s))
    (y : Fin S → ℝ) (hy : y ∈ N.feasible) : ∑ s, w s * ((y s - x s) / x s) ≤ 0 := by
  apply le_of_tendsto (log_sum_hasDerivAt w x y hx).tendsto_slope_zero_right
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
  let z (s : Fin S) := x s + t * (y s - x s)
  have hz (s : Fin S) : z s = (1 - t) * x s + t * y s := by dsimp [z]; ring
  have hzf : z ∈ N.feasible := by
    rw [show z = (1 - t) • x + t • y from funext hz]
    exact N.convex_feasible hxf hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
  have hzp (s : Fin S) : 0 < z s := by
    rw [hz]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht.2) (hx s))
      (mul_nonneg ht.1.le ((N.mem_feasible_iff.mp hy).1 s))
  simpa only [zero_add, zero_mul, add_zero, smul_eq_mul] using
    mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le) (sub_nonpos.mpr (hmax z hzf hzp))

/-- **Weighted logarithmic utility characterizes weighted proportional fairness.** For weights
$w_s>0$, maximizing $\sum_s w_s\ln x_s$ with the capacity barrier is equivalent to feasibility,
positivity of every $x_s$, and $\sum_s w_s(y_s-x_s)/x_s\le 0$ for every feasible $y$.
Positivity follows because a zero rate gives utility $-\infty$, whereas a feasible allocation
with all rates positive has finite utility. The barrier costs zero at capacity.
This equivalence is derived here with the closed capacity constraint, in the setting of
[Le Boudec, §§1.2.2–1.2.3][leboudec2021rate]. -/
theorem isUtilityFair_weightedLog_iff {w x : Fin S → ℝ} (hw : ∀ s, 0 < w s) :
    N.IsUtilityFair (fun s => weightedLogUtility (w s)) N.capacityBarrier x ↔
      N.IsWeightedProportionallyFair w x := by
  rw [utilityFair_iff_log_sum]
  constructor
  · rintro ⟨hxf, hx, hmax⟩
    exact ⟨hw, hxf, hx, N.proportional_change_nonpos hx hxf hmax⟩
  · rintro ⟨-, hxf, hx, hfair⟩
    refine ⟨hxf, hx, fun y hy hp => ?_⟩
    apply sub_nonpos.mp
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum fun s _ => ?_).trans (hfair y hy)
    rw [← mul_sub, ← Real.log_div (hp s).ne' (hx s).ne', sub_div, div_self (hx s).ne']
    exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hp s) (hx s))) (hw s).le

/-- **Logarithmic utility characterizes proportional fairness.** Maximizing $\sum_s \ln x_s$
with the capacity barrier is equivalent to feasibility, positivity of every rate $x_s$, and
$\sum_s (y_s-x_s)/x_s\le 0$ for every feasible $y$. The barrier permits a link to be full.
This is the unit-weight case of the logarithmic characterization in the setting of
[Le Boudec, §§1.2.2–1.2.3][leboudec2021rate]. -/
theorem isUtilityFair_log_iff {x : Fin S → ℝ} :
    N.IsUtilityFair (fun _ => weightedLogUtility 1) N.capacityBarrier x ↔
      N.IsProportionallyFair x := by
  rw [N.isUtilityFair_weightedLog_iff (w := fun _ => 1) (fun _ => zero_lt_one)]
  delta IsWeightedProportionallyFair IsProportionallyFair
  simp

end Cslib.Algorithms.Networking.RateNetwork
