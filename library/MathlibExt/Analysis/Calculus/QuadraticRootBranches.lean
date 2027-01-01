/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Order.IntermediateValue

/-!
# Ordered branches of the roots of a monic real quadratic

For a continuous selection of roots, the sign of twice the selected root plus the linear
coefficient cannot change on a connected set unless the discriminant vanishes.
-/

public section

open Set Metric

namespace QuadraticRootBranches

private abbrev Plane := ℝ × ℝ
private def D (p : Plane) := p.1 ^ 2 - 4 * p.2
private noncomputable def lo (p : Plane) := (-p.1 - Real.sqrt (D p)) / 2
private noncomputable def hi (p : Plane) := (-p.1 + Real.sqrt (D p)) / 2

private lemma split (p : Plane) (hp : 0 ≤ D p) (z : ℝ) :
    z ^ 2 + p.1 * z + p.2 = 0 ↔ z = lo p ∨ z = hi p := by
  have H : discrim 1 p.1 p.2 = Real.sqrt (D p) * Real.sqrt (D p) := by
    rw [Real.mul_self_sqrt hp]; simp [discrim, D, sq]
  simpa [lo, hi, sq, or_comm] using quadratic_eq_zero_iff one_ne_zero H z

private lemma ordered (p : Plane) (hp : 0 < D p) : lo p < hi p := by
  unfold lo hi; linarith [Real.sqrt_pos.mpr hp]

/-- **Real-analytic ordered root functions on the positive-discriminant region.**
Write $D=x^2-4y$ for the discriminant of $z^2+xz+y$. On the open region $D>0$ both root
functions $(-x-\sqrt D)/2$ and $(-x+\sqrt D)/2$ are real-analytic in $(x,y)$.
The first is strictly smaller, and their values exhaust the real roots at each point.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§8.5, Exercise 8.5.5, p. 58. The source asks for local $C^1$ branches near a simple real root; the
global ordered formulas and real analyticity on $D>0$ are derived here. -/
theorem smooth_ordered_roots :
    let U : Set (ℝ × ℝ) := {p | 0 < p.1 ^ 2 - 4 * p.2}
    let L := fun p : ℝ × ℝ => (-p.1 - Real.sqrt (p.1 ^ 2 - 4 * p.2)) / 2
    let H := fun p : ℝ × ℝ => (-p.1 + Real.sqrt (p.1 ^ 2 - 4 * p.2)) / 2
    IsOpen U ∧ ContDiffOn ℝ ⊤ L U ∧ ContDiffOn ℝ ⊤ H U ∧
    ∀ p ∈ U, L p < H p ∧ ∀ z : ℝ, z ^ 2 + p.1 * z + p.2 = 0 ↔ z = L p ∨ z = H p := by
  let U : Set Plane := {p | 0 < D p}
  have hD : ContDiff ℝ ⊤ D := by unfold D; fun_prop
  have hs := hD.contDiffOn.sqrt (s := U) (fun p hp => (show 0 < D p from hp).ne')
  refine ⟨isOpen_lt continuous_const hD.continuous, ?_, ?_,
    fun p hp => ⟨ordered p hp, split p hp.le⟩⟩
  · exact (contDiff_fst.contDiffOn.neg.sub hs).div_const _
  · exact (contDiff_fst.contDiffOn.neg.add hs).div_const _

/-- **A continuous root selection cannot switch branches.**
Let $S$ be a connected subset of the coefficient plane, possibly empty, on which $D=x^2-4y$
does not vanish. If a real function $r$ continuous on $S$ satisfies $r^2+xr+y=0$ there, then on
all of $S$ it equals the lower root $(-x-\sqrt D)/2$, or on all of $S$ it equals the upper
root $(-x+\sqrt D)/2$. The case of a region where $D>0$ is a special case.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§8.5, Exercise 8.5.5, p. 58. This connected-set uniqueness statement for continuous, rather than
$C^1$, selections is derived here to justify the count of local root functions. -/
theorem continuous_root_cannot_switch {S : Set (ℝ × ℝ)} (hS : IsPreconnected S)
    (hp : ∀ p ∈ S, p.1 ^ 2 - 4 * p.2 ≠ 0) {r : (ℝ × ℝ) → ℝ} (hr : ContinuousOn r S)
    (he : ∀ p ∈ S, (r p) ^ 2 + p.1 * r p + p.2 = 0) :
    EqOn r (fun p => (-p.1 - Real.sqrt (p.1 ^ 2 - 4 * p.2)) / 2) S ∨
      EqOn r (fun p => (-p.1 + Real.sqrt (p.1 ^ 2 - 4 * p.2)) / 2) S := by
  have hD : ∀ p ∈ S, 0 ≤ D p := fun p hpS => by
    unfold D; nlinarith [he p hpS, sq_nonneg (2 * r p + p.1)]
  change EqOn r lo S ∨ EqOn r hi S
  by_contra! h
  obtain ⟨hnl, hnh⟩ := h
  simp only [EqOn, not_forall] at hnl hnh
  obtain ⟨p, hpS, hp'⟩ := hnl
  obtain ⟨q, hqS, hq'⟩ := hnh
  have hph := ((split p (hD p hpS) _).mp (he p hpS)).resolve_left hp'
  have hql := ((split q (hD q hqS) _).mp (he q hqS)).resolve_right hq'
  let w := fun z : Plane => 2 * r z + z.1
  have hc : ContinuousOn w S := (continuousOn_const.mul hr).add continuous_fst.continuousOn
  have hwp : 0 ≤ w p := by dsimp [w]; rw [hph]; unfold hi; linarith [Real.sqrt_nonneg (D p)]
  have hwq : w q ≤ 0 := by dsimp [w]; rw [hql]; unfold lo; linarith [Real.sqrt_nonneg (D q)]
  obtain ⟨z, hz, hw⟩ := hS.intermediate_value hqS hpS hc (show (0 : ℝ) ∈ Icc (w q) (w p) from
    ⟨hwq, hwp⟩)
  change 2 * r z + z.1 = 0 at hw
  apply hp z hz
  nlinarith [he z hz, congrArg (fun t : ℝ => t ^ 2) hw]

/-- **Two continuously differentiable root branches near a simple real quadratic root.**
At a pair of coefficients $(x_0,y_0)$ suppose the equation $z^2+x_0z+y_0=0$ has a real root
and $x_0^2-4y_0\ne0$. There is an open neighbourhood of the pair carrying two $C^1$ functions,
one strictly below the other, whose values are exactly the roots of $z^2+xz+y=0$ at every
coefficient pair there. Every continuous function solving this equation on the neighbourhood
agrees throughout it with one of these two.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§8.5, Exercise 8.5.5, p. 58. The count of functions is understood up to equality on the chosen
neighbourhood. The source's uniqueness among $C^1$ solutions is the special case of the
uniqueness among continuous solutions proved here. -/
theorem exists_two_local_root_functions (p₀ : ℝ × ℝ) (hne : p₀.1 ^ 2 - 4 * p₀.2 ≠ 0)
    (hroot : ∃ z : ℝ, z ^ 2 + p₀.1 * z + p₀.2 = 0) :
    ∃ (V : Set (ℝ × ℝ)) (L H : (ℝ × ℝ) → ℝ), IsOpen V ∧ p₀ ∈ V ∧ ContDiffOn ℝ 1 L V ∧
      ContDiffOn ℝ 1 H V ∧ (∀ p ∈ V, L p < H p ∧ ∀ z : ℝ,
        z ^ 2 + p.1 * z + p.2 = 0 ↔ z = L p ∨ z = H p) ∧
      ∀ r : (ℝ × ℝ) → ℝ, ContinuousOn r V → (∀ p ∈ V, (r p) ^ 2 + p.1 * r p + p.2 = 0) →
        EqOn r L V ∨ EqOn r H V := by
  obtain ⟨z, hz⟩ := hroot
  have hp : 0 < D p₀ := by
    apply lt_of_le_of_ne _ hne.symm
    nlinarith [sq_nonneg (2 * z + p₀.1)]
  obtain ⟨ho, hL, hH, hs⟩ := smooth_ordered_roots
  obtain ⟨ε, hε, hV⟩ := Metric.isOpen_iff.mp ho p₀ hp
  exact ⟨ball p₀ ε, lo, hi, isOpen_ball, mem_ball_self hε, (hL.of_le (by simp)).mono hV,
    (hH.of_le (by simp)).mono hV, fun p hp => hs p (hV hp), fun r hr h =>
      continuous_root_cannot_switch (convex_ball _ _).isPreconnected
        (fun _ hx => (show 0 < D _ from hV hx).ne') hr h⟩

end QuadraticRootBranches
