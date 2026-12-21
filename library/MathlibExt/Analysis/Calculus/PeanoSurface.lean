/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Linewise maxima on the Peano surface

The origin is a maximum along each straight line through it, but not on the plane. The two
parabolic zero curves enclose a region with positive height that approaches the origin.
-/

@[expose] public section

open Set Filter Function
open scoped Topology

namespace PeanoSurface

/-- **Height of the Peano surface.**
At $(x,y)$ in the real plane the height is $(x-y^2)(2y^2-x)$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.3, Exercise
8.3.11, p. 45, which specifies this polynomial. -/
noncomputable def height (p : ℝ × ℝ) : ℝ := (p.1 - p.2 ^ 2) * (2 * p.2 ^ 2 - p.1)

/-- **Critical point of the Peano surface.**
The Peano height has Fréchet derivative equal to the zero linear map at the origin.

Source: Posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§8.3, Exercise 8.3.11(a), p. 45. -/
theorem hasFDerivAt_height_zero : HasFDerivAt height (0 : (ℝ × ℝ) →L[ℝ] ℝ) 0 := by
  let g := fun p : ℝ × ℝ => p.1 - p.2 ^ 2
  let h := fun p : ℝ × ℝ => 2 * p.2 ^ 2 - p.1
  have hg : DifferentiableAt ℝ g 0 := by unfold g; fun_prop
  have hh : DifferentiableAt ℝ h 0 := by unfold h; fun_prop
  have H := hg.hasFDerivAt.fun_mul hh.hasFDerivAt
  change HasFDerivAt (fun p => g p * h p) 0 0
  simpa only [show g 0 = 0 by simp [g], show h 0 = 0 by simp [h], zero_smul, add_zero] using H

/-- **A local maximum on every line through the origin.**
For all real $a,b$, the function $t\mapsto (ta-(tb)^2)(2(tb)^2-ta)$ has a local maximum at
$t=0$. This includes the vertical line as well as all lines with nonzero horizontal component.

Source: Posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§8.3, Exercise 8.3.11(b), p. 45, for unit directions. The unnormalized parameter statement,
including the zero direction, is derived here. -/
theorem isLocalMax_on_each_line (a b : ℝ) :
    IsLocalMax (fun t : ℝ => height (t * a, t * b)) 0 := by
  change ∀ᶠ t in 𝓝 (0 : ℝ), height (t * a, t * b) ≤ height (0 * a, 0 * b)
  simp only [zero_mul, show height (0, 0) = 0 by norm_num [height]]
  rcases eq_or_ne a 0 with rfl | ha
  · exact .of_forall fun t => by simp [height]; nlinarith [sq_nonneg ((t*b)^2)]
  · let q := fun t : ℝ => (a - t * b ^ 2) * (2 * t * b ^ 2 - a)
    have hq : Continuous q := by unfold q; fun_prop
    have hneg : q 0 < 0 := by dsimp [q]; nlinarith [sq_pos_of_ne_zero ha]
    filter_upwards [hq.continuousAt.eventually_lt continuousAt_const hneg] with t ht
    calc
      height (t * a, t * b) = t ^ 2 * q t := by unfold height q; ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ht.le

/-- **Failure of a planar local maximum on the Peano surface.**
The Peano height is not locally maximal at the origin, although its value there is zero.
For each real $t$, its value at $((3/2)t^2,t)$ is $t^4/4$.

Source: Posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§8.3, Exercise 8.3.11(c), p. 45. The explicit parabolic witness and its quartic height are
derived here. -/
theorem not_isLocalMax_height_zero : (¬IsLocalMax height 0) ∧
    ∀ t : ℝ, height (3 / 2 * t ^ 2, t) = t ^ 4 / 4 := by
  have H (t : ℝ) : height (3 / 2 * t ^ 2, t) = t ^ 4 / 4 := by unfold height; ring
  refine ⟨fun hm => ?_, H⟩
  let p := fun t : ℝ => (3 / 2 * t ^ 2, t)
  have hp : Continuous p := by unfold p; fun_prop
  have hz : p 0 = 0 := by simp [p, Prod.ext_iff]
  have hmax : ∀ᶠ t in 𝓝 (0 : ℝ), height (p t) ≤ height (p 0) :=
    (show IsLocalMax height (p 0) from hz ▸ hm).comp_continuous hp.continuousAt
  have hfalse : ∀ᶠ t in 𝓝[>] (0 : ℝ), False := by
    filter_upwards [hmax.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht htpos
    change 0 < t at htpos
    change height (3 / 2 * t ^ 2, t) ≤ height (3 / 2 * 0 ^ 2, 0) at ht
    rw [H, H] at ht
    nlinarith [pow_pos htpos 4]
  exact hfalse.exists.elim fun _ h => h

end PeanoSurface
