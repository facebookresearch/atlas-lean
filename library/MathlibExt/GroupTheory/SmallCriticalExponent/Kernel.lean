/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import MathlibExt.Analysis.Calculus.LineHessian
public import MathlibExt.GroupTheory.SmallCriticalExponent.WeightedSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Second derivatives of the normalized orbit kernel

At the center of a space-coordinate chart the Hessian of each normalized summand is a
negative scalar form plus a rank-one correction. Its trace on any two-plane is negative.
-/

open Filter Set Topology Real Metric
open scoped ContDiff RealInnerProductSpace

namespace MathlibExt.OrbitPotential

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The space-coordinate kernel after factoring out the weight at the origin. -/
@[expose] public noncomputable def kernel (b y : E) : ℝ :=
  (√(1 + ‖y‖ ^ 2) - ⟪y, b⟫) ^ (-(1 / 2) : ℝ)

private theorem den_pos {b : E} (hb : ‖b‖ ≤ 1) (y : E) : 0 < √(1 + ‖y‖ ^ 2) - ⟪y, b⟫ := by
  apply sub_pos.mpr
  exact ((le_abs_self _).trans ((abs_real_inner_le_norm y b).trans
    (mul_le_of_le_one_right (norm_nonneg _) hb))).trans_lt (Real.lt_sqrt_of_sq_lt (by linarith))

private theorem line_second (a : ℝ) (hp : ∀ r : ℝ, 0 < √(1 + r ^ 2) - r * a) :
    deriv (deriv fun r : ℝ => (√(1 + r ^ 2) - r * a) ^ (-(1 / 2) : ℝ)) 0 =
      3 * a ^ 2 / 4 - 1 / 2 := by
  let q (r : ℝ) := √(1 + r ^ 2) - r * a
  let p (r : ℝ) := r / √(1 + r ^ 2) - a
  have hs (r : ℝ) : HasDerivAt (fun t : ℝ => √(1 + t ^ 2)) (r / √(1 + r ^ 2)) r := by
    have h : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * r) r := by
      simpa using ((hasDerivAt_id' r).pow 2).const_add 1
    convert h.sqrt (by positivity) using 1
    ring
  have hq (r : ℝ) : HasDerivAt q (p r) r := by
    simpa [q, p, Pi.sub_def] using! (hs r).sub ((hasDerivAt_id' r).mul_const a)
  have hp' : HasDerivAt p 1 0 := by
    simpa [p, Pi.div_def] using (((hasDerivAt_id' (0 : ℝ)).div (hs 0)
      (by simp)).sub_const a)
  have h : (deriv fun r : ℝ => q r ^ (-(1 / 2) : ℝ)) =
      fun r => p r * (-(1 / 2)) * q r ^ (-(1 / 2) - 1 : ℝ) := by
    funext r
    exact ((hq r).rpow_const (Or.inl (hp r).ne')).deriv
  change deriv (deriv fun r : ℝ => q r ^ (-(1 / 2) : ℝ)) 0 = _
  rw [h]
  refine (((hp'.mul_const (-(1 / 2))).mul
    ((hq 0).rpow_const (p := -(1 / 2) - 1) (Or.inl (hp 0).ne'))).deriv).trans ?_
  simp [q, p]
  ring

/-- Directional Hessian of a normalized summand at the origin. -/
public theorem kernel_second {b v : E} (hb : ‖b‖ ≤ 1) (hv : ‖v‖ = 1) :
    fderiv ℝ (fderiv ℝ (kernel b)) 0 v v = 3 * ⟪v, b⟫ ^ 2 / 4 - 1 / 2 := by
  have hs : ContDiff ℝ 2 (kernel b) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    have h : ContDiffAt ℝ 2 (fun z : E => √(1 + ‖z‖ ^ 2) - ⟪z, b⟫) y :=
      ((contDiffAt_const.add (contDiff_norm_sq ℝ).contDiffAt).sqrt (by positivity)).sub
        (contDiffAt_id.inner ℝ contDiffAt_const)
    exact h.rpow_const_of_ne (den_pos hb y).ne'
  have hp (r : ℝ) : 0 < √(1 + r ^ 2) - r * ⟪v, b⟫ := by
    simpa [norm_smul, hv, sq_abs, real_inner_smul_left] using den_pos hb (r • v)
  have h := LineHessian.deriv_deriv_line (kernel b) 0 v (t := 0) hs.contDiffAt
  simp only [zero_smul, zero_add] at h
  exact h.symm.trans (by
    simpa [kernel, norm_smul, hv, sq_abs, real_inner_smul_left] using line_second _ hp)

private theorem projections {b v w : E} (hb : ‖b‖ ≤ 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (ho : ⟪v, w⟫ = 0) : ⟪v, b⟫ ^ 2 + ⟪w, b⟫ ^ 2 ≤ 1 := by
  let e (i : Bool) := if i then v else w
  have he : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro i j
    cases i <;> cases j <;>
      simp [e, hv, hw, ho, real_inner_comm v w]
  have h := he.sum_inner_products_le (s := Finset.univ) b
  exact (show ⟪v, b⟫ ^ 2 + ⟪w, b⟫ ^ 2 ≤ ‖b‖ ^ 2 by
    simpa [Fintype.sum_bool, e, sq_abs] using h).trans (by nlinarith [norm_nonneg b])

/-- In a finite-dimensional real inner product space, let `p` be a nonempty family with
`‖p i‖ ≤ 1` for every `i`. With positive summable weights, the sum of the normalized kernels
at these parameters is twice continuously differentiable. At the origin its Hessian has
negative trace on every two-plane. -/
public theorem kernel_series [FiniteDimensional ℝ E] [Nonempty ι]
    {p : ι → E} (hp : ∀ i, ‖p i‖ ≤ 1) {w : ι → ℝ} (hn : ∀ i, 0 < w i) (hw : Summable w) :
    let f := fun y => ∑' i, w i * kernel (p i) y
    ContDiff ℝ 2 f ∧ ∀ v u : E, ‖v‖ = 1 → ‖u‖ = 1 → ⟪v, u⟫ = 0 →
      fderiv ℝ (fderiv ℝ f) 0 v v + fderiv ℝ (fderiv ℝ f) 0 u u < 0 := by
  let q (z : E × E) := √(1 + ‖z.2‖ ^ 2) - ⟪z.2, z.1⟫
  have hq : ContDiff ℝ ∞ q := by
    unfold q
    exact ((contDiff_const.add ((contDiff_norm_sq ℝ).comp contDiff_snd)).sqrt
      (fun z => by change 1 + ‖z.2‖ ^ 2 ≠ (0 : ℝ); positivity)).sub
        (contDiff_snd.inner ℝ contDiff_fst)
  have ho := isOpen_lt (continuous_const (y := (0 : ℝ))) hq.continuous
  have hd : ContDiffOn ℝ ∞ (fun z : E × E => kernel z.1 z.2) {z | 0 < q z} :=
    fun z hz => (hq.contDiffAt.rpow_const_of_ne (p := -(1 / 2)) (ne_of_gt hz)).contDiffWithinAt
  obtain ⟨hs, he⟩ := weighted_series ho hd (isCompact_closedBall (0 : E) 1)
    (fun _ h y => den_pos (by simpa using h) y) (p := p) (fun i => by simpa using hp i)
    (fun i => (hn i).le) hw
  refine ⟨hs, fun v u hv hu horth => ?_⟩
  have ht (i : ι) : w i * fderiv ℝ (fderiv ℝ (kernel (p i))) 0 v v +
      w i * fderiv ℝ (fderiv ℝ (kernel (p i))) 0 u u < 0 := by
    rw [← mul_add, kernel_second (hp i) hv, kernel_second (hp i) hu]
    exact mul_neg_of_pos_of_neg (hn i) (by linarith [projections (hp i) hv hu horth])
  exact hasSum_lt (fun i => (ht i).le) (ht (Classical.arbitrary ι))
    ((he 0 v).add (he 0 u)) hasSum_zero

end MathlibExt.OrbitPotential
