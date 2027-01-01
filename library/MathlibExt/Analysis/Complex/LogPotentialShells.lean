/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Circle means of finite logarithmic potentials

The mean depends on distances, not angles; the radial profile detects only the net signed
weight on each shell. At a radius containing poles,
the two radial derivatives distinguish the mass strictly inside from the mass on the boundary.
-/

public section

open Set Filter Real Metric
open scoped Topology

namespace LogPotentialShells

variable {ι : Type*} (s : Finset ι) (q : ι → ℝ) (a : ι → ℂ) (c : ℂ)
local notation "meanAt" => (fun r : ℝ => circleAverage (fun z => ∑ i ∈ s, q i * log ‖z - a i‖) c r)

private theorem one_mean (a c : ℂ) {r : ℝ} (hr : 0 < r) :
    circleAverage (fun z => log ‖z - a‖) c r = log (max r ‖c - a‖) := by
  by_cases hd : ‖c - a‖ ≤ r
  · rw [max_eq_left hd]; apply circleAverage_log_norm_sub_const_of_mem_closedBall
    simpa [mem_closedBall, dist_eq_norm', abs_of_pos hr] using hd
  · have h := lt_of_not_ge hd
    have hp : 1 ≤ |r⁻¹ * ‖c - a‖| := by
      rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hr.le) (norm_nonneg _))]
      exact (one_le_inv_mul₀ hr).mpr h.le
    rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hr.ne', max_eq_right h.le,
      posLog_eq_log hp, Real.log_mul (inv_ne_zero hr.ne') (hr.trans h).ne', Real.log_inv]; ring

/-- **Circle mean of finitely many signed logarithmic poles.**
For real weights $q_i$, complex locations $a_i$, center $c$ and radius $r>0$, the normalized
arclength mean of $\sum_i q_i\log|z-a_i|$ on $|z-c|=r$ equals
$\sum_i q_i\log\max(r,|c-a_i|)$. Locations need not be distinct. A pole on the circle does
not affect integrability; the logarithm is assigned zero at zero.

Source: the centered single-pole mean is posed as an exercise in Jiří Lebl,
[*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.6, Exercise 10.6.7(c), p. 133.
The finite signed formula follows here from the circle mean of a translated logarithm. -/
theorem mean_eq {r : ℝ} (hr : 0 < r) :
    meanAt r = ∑ i ∈ s, q i * log (max r ‖c - a i‖) := by
  change circleAverage (fun z => ∑ i ∈ s, q i * log ‖z - a i‖) c r = _
  rw [circleAverage_fun_sum (f := fun i z => q i * log ‖z - a i‖)]
  · apply Finset.sum_congr rfl; intro i _
    change circleAverage (fun z => q i • log ‖z - a i‖) c r = _
    rw [circleAverage_fun_smul, one_mean _ _ hr, smul_eq_mul]
  · intro i _
    exact (circleIntegrable_log_norm_sub_const (a := a i) (c := c) r).const_smul (a := q i)

private theorem slopes (d : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivWithinAt (fun t => log (max t d)) (if d < r then r⁻¹ else 0) (Iic r) r ∧
      HasDerivWithinAt (fun t => log (max t d)) (if d ≤ r then r⁻¹ else 0) (Ici r) r := by
  have hl := Real.hasDerivAt_log hr.ne'
  rcases lt_trichotomy d r with h | rfl | h
  · have H := hl.congr_of_eventuallyEq (f₁ := fun t => log (max t d)) <| by
      filter_upwards [lt_mem_nhds h] with t ht using congrArg log (max_eq_left ht.le)
    simpa [h, h.le] using And.intro (H.hasDerivWithinAt (s := Iic r))
      (H.hasDerivWithinAt (s := Ici r))
  · simp only [lt_self_iff_false, le_refl, ite_true, ite_false]
    refine ⟨(hasDerivWithinAt_const d (Iic d) (log d)).congr (fun t ht => ?_) (by simp),
      hl.hasDerivWithinAt.congr (fun t ht => ?_) (by simp)⟩
    · exact congrArg log (max_eq_right ht)
    · exact congrArg log (max_eq_left ht)
  · have H := (hasDerivAt_const r (log d)).congr_of_eventuallyEq
        (f₁ := fun t => log (max t d)) <| by
      filter_upwards [gt_mem_nhds h] with t ht using congrArg log (max_eq_right ht.le)
    simpa [h.not_gt, h.not_ge] using And.intro (H.hasDerivWithinAt (s := Iic r))
      (H.hasDerivWithinAt (s := Ici r))

/-- **One-sided radial derivatives count the weights inside the open and closed disks.**
Let $M(r)$ be the circle mean around $c$ of $\sum_i q_i\log|z-a_i|$ for a finite family of
complex poles and real weights. For $r>0$, the left derivative of $M$ is the sum of the weights
with $|c-a_i|<r$ divided by $r$. The right derivative includes the weights with $|c-a_i|=r$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.6, Exercise
10.6.7(c), p. 133, asks for the mean of the centered single pole. The one-sided formulas for
arbitrary signed poles and centers are derived here. -/
theorem radial_derivatives {r : ℝ} (hr : 0 < r) :
    HasDerivWithinAt meanAt ((∑ i ∈ s, if ‖c - a i‖ < r then q i else 0) / r) (Iic r) r ∧
      HasDerivWithinAt meanAt ((∑ i ∈ s, if ‖c - a i‖ ≤ r then q i else 0) / r) (Ici r) r := by
  let G := fun t => ∑ i ∈ s, q i * log (max t ‖c - a i‖)
  have he : meanAt =ᶠ[𝓝 r] G := by
    filter_upwards [lt_mem_nhds hr] with t ht using mean_eq s q a c ht
  have H₁ := HasDerivWithinAt.fun_sum (u := s)
    (fun i _ => (slopes ‖c - a i‖ hr).1.const_mul (q i))
  have H₂ := HasDerivWithinAt.fun_sum (u := s)
    (fun i _ => (slopes ‖c - a i‖ hr).2.const_mul (q i))
  constructor <;> apply HasDerivWithinAt.congr_of_eventuallyEq _ (he.filter_mono nhdsWithin_le_nhds)
    he.eq_of_nhds
  · convert H₁ using 1; rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro i _
    by_cases h : ‖c - a i‖ < r <;> simp [h, div_eq_mul_inv]
  · convert H₂ using 1; rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro i _
    by_cases h : ‖c - a i‖ ≤ r <;> simp [h, div_eq_mul_inv]

/-- **The circle mean is differentiable exactly when the weights on the circle cancel.**
For finitely many real weights $q_i$ at complex locations $a_i$, let $M(r)$ be the mean of
$\sum_i q_i\log|z-a_i|$ over the circle of radius $r$ about $c$. At any $r>0$, $M$ is
differentiable if and only if $\sum_{|c-a_i|=r}q_i=0$. Cancellation is by total weight;
individual weights on the circle need not vanish.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.6, Exercise
10.6.7(c), p. 133, poses the centered single-pole mean. The signed cancellation criterion is
derived here. -/
theorem differentiable_iff {r : ℝ} (hr : 0 < r) :
    DifferentiableAt ℝ meanAt r ↔ (∑ i ∈ s, if ‖c - a i‖ = r then q i else 0) = 0 := by
  obtain ⟨hl, hu⟩ := radial_derivatives s q a c hr
  have split : (∑ i ∈ s, if ‖c - a i‖ ≤ r then q i else 0) =
      (∑ i ∈ s, if ‖c - a i‖ < r then q i else 0) +
      (∑ i ∈ s, if ‖c - a i‖ = r then q i else 0) := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _
    rcases lt_trichotomy ‖c - a i‖ r with h | h | h
    · simp [h, h.le, h.ne]
    · simp [h]
    · simp [h.not_ge, h.not_gt, h.ne']
  rw [split, add_div] at hu
  constructor
  · intro h
    have h₁ := (hl.derivWithin (uniqueDiffWithinAt_Iic r)).symm.trans
      (h.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic r))
    have h₂ := (hu.derivWithin (uniqueDiffWithinAt_Ici r)).symm.trans
      (h.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici r))
    have hz := add_eq_left.mp (h₂.trans h₁.symm)
    exact (div_eq_zero_iff.mp hz).resolve_right hr.ne'
  · intro h; rw [h, zero_div, add_zero] at hu
    have H := hl.union hu; rw [Iic_union_Ici, hasDerivWithinAt_univ] at H
    exact H.differentiableAt

end LogPotentialShells
