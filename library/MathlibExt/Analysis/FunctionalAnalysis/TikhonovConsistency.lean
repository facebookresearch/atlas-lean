/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Banach
public import MathlibExt.Analysis.FunctionalAnalysis.TikhonovRegularization

/-!
# Small-noise regularization consistency under a source condition

Let `A : H →L[ℝ] K` be a bounded operator between real Hilbert spaces,
`xdag = A† w` (the source condition, with `w : K`), `b = A xdag`, and
`xlam` the Tikhonov solution for noisy data `bdelta` at parameter
`lam > 0`, characterized by the normal equations
`tikhonovOperator A lam xlam = A† bdelta`, where
`TikhonovRegularization.tikhonovOperator A lam = A† ∘L A + lam • 1` is the
normal operator of `MathlibExt.Analysis.FunctionalAnalysis.TikhonovRegularization`.
Stating the results with that operator lets them compose directly with its
existence, uniqueness, and minimizer theorems.

This file proves the consistency bound
`‖xlam - xdag‖ ≤ delta / (2 * sqrt lam) + sqrt lam * ‖w‖ / 2`
when `‖bdelta - b‖ ≤ delta`, via the normal-equation energy bound
`lam * ‖x‖^2 ≤ ‖z‖ * ‖A x‖ - ‖A x‖^2 ≤ ‖z‖^2 / 4`, and convergence
`xlam → xdag` as `delta → 0+` with the parameter choice `lam = delta`. Convergence (without a
rate) needs only `xdag ∈ (ker A)ᗮ`, which the source condition implies, and data that are
`delta`-close for all sufficiently small `delta > 0`.
This is the `lam → 0` consistency regime, not the `lam → ∞` limit
proved for Tikhonov solutions in
`MathlibExt.Analysis.FunctionalAnalysis.TikhonovRegularization`.

## Key results

- `energy_bound`: the normal-equation energy bound.
- `norm_le_of_normal_equations`: `‖x‖ ≤ ‖z‖ / (2 * sqrt lam)`.
- `consistency_bound`: the small-noise error bound.
- `convergence`: convergence with `lam(delta) = delta`, for every `xdag ∈ (ker A)ᗮ`.

## References

* H. W. Engl, M. Hanke, and A. Neubauer, *Regularization of Inverse Problems*,
  Kluwer, 1996, Chapter 5 (Tikhonov regularization).
* A. Kirsch, *An Introduction to the Mathematical Theory of Inverse Problems*,
  2nd ed., Springer, 2011, Section 2.2 (Tikhonov regularization).

These give the classical error estimate for Tikhonov regularization under the
source condition `xdag = A† w`: a data error of at most `delta / (2 * sqrt lam)`
plus an approximation error of at most `sqrt lam * ‖w‖ / 2`, so that
`lam ~ delta` gives the rate `O(sqrt delta)`. `consistency_bound` proves this
estimate with these constants directly from the normal equations. `convergence`
generalises their source-condition convergence statement: the source condition
`xdag = A† w` is the special case of `xdag ∈ (ker A)ᗮ` in which `xdag` lies in the range of
`A†`, and it is used only to get the rate.
-/

@[expose] public section

open Filter Topology Real
open scoped InnerProductSpace
open MathlibExt.Analysis.FunctionalAnalysis.TikhonovRegularization

namespace MathlibExt.Analysis.FunctionalAnalysis.TikhonovConsistency

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Normal-equation energy bound: for every real `lam`, if
`tikhonovOperator A lam x = A† z`, then
`lam * ‖x‖^2 ≤ ‖z‖ * ‖A x‖ - ‖A x‖^2 ≤ ‖z‖^2 / 4`. -/
theorem energy_bound (A : H →L[ℝ] K) (z : K) (x : H) {lam : ℝ}
    (hx : tikhonovOperator A lam x = ContinuousLinearMap.adjoint A z) :
    lam * ‖x‖ ^ 2 ≤ ‖z‖ * ‖A x‖ - ‖A x‖ ^ 2 ∧
      ‖z‖ * ‖A x‖ - ‖A x‖ ^ 2 ≤ ‖z‖ ^ 2 / 4 := by
  have h_inner : ⟪tikhonovOperator A lam x, x⟫_ℝ
      = ⟪ContinuousLinearMap.adjoint A z, x⟫_ℝ := by rw [hx]
  have h_lhs : ⟪tikhonovOperator A lam x, x⟫_ℝ = ‖A x‖ ^ 2 + lam * ‖x‖ ^ 2 :=
    re_inner_tikhonovOperator_self A lam x
  have h_rhs : ⟪ContinuousLinearMap.adjoint A z, x⟫_ℝ = ⟪A x, z⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
  have h_eq : ‖A x‖ ^ 2 + lam * ‖x‖ ^ 2 = ⟪A x, z⟫_ℝ := by
    rw [← h_lhs, h_inner, h_rhs]
  have h_cs : ⟪A x, z⟫_ℝ ≤ ‖A x‖ * ‖z‖ := real_inner_le_norm _ _
  have h_le : ‖A x‖ ^ 2 + lam * ‖x‖ ^ 2 ≤ ‖z‖ * ‖A x‖ := by
    calc ‖A x‖ ^ 2 + lam * ‖x‖ ^ 2 = ⟪A x, z⟫_ℝ := h_eq
      _ ≤ ‖A x‖ * ‖z‖ := h_cs
      _ = ‖z‖ * ‖A x‖ := mul_comm _ _
  constructor
  · linarith
  · nlinarith [sq_nonneg (‖z‖ / 2 - ‖A x‖)]

/-- Norm bound for a normal-equation solution: `‖x‖ ≤ ‖z‖ / (2 * sqrt lam)`. -/
theorem norm_le_of_normal_equations (A : H →L[ℝ] K) (z : K) (x : H) {lam : ℝ}
    (hlam : 0 < lam)
    (hx : tikhonovOperator A lam x = ContinuousLinearMap.adjoint A z) :
    ‖x‖ ≤ ‖z‖ / (2 * Real.sqrt lam) := by
  have h := energy_bound A z x hx
  have h_comb : lam * ‖x‖ ^ 2 ≤ ‖z‖ ^ 2 / 4 := le_trans h.1 h.2
  have hlam_nn : 0 ≤ lam := le_of_lt hlam
  have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hx_nn : 0 ≤ ‖x‖ := norm_nonneg _
  have hz_nn : 0 ≤ ‖z‖ := norm_nonneg _
  have h_sqrt : Real.sqrt (lam * ‖x‖ ^ 2) ≤ Real.sqrt (‖z‖ ^ 2 / 4) :=
    Real.sqrt_le_sqrt h_comb
  have h_lhs : Real.sqrt (lam * ‖x‖ ^ 2) = Real.sqrt lam * ‖x‖ := by
    rw [Real.sqrt_mul hlam_nn, Real.sqrt_sq hx_nn]
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    have h4eq : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4eq, Real.sqrt_sq (by norm_num)]
  have h_rhs : Real.sqrt (‖z‖ ^ 2 / 4) = ‖z‖ / 2 := by
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hz_nn, h4]
  have h_sqrt_le : Real.sqrt lam * ‖x‖ ≤ ‖z‖ / 2 := by
    rw [← h_lhs, ← h_rhs]
    exact h_sqrt
  have h_div : ‖x‖ ≤ (‖z‖ / 2) / Real.sqrt lam := by
    rw [le_div_iff₀ hsqrt_pos]
    calc ‖x‖ * Real.sqrt lam = Real.sqrt lam * ‖x‖ := mul_comm _ _
      _ ≤ ‖z‖ / 2 := h_sqrt_le
  calc ‖x‖ ≤ (‖z‖ / 2) / Real.sqrt lam := h_div
    _ = ‖z‖ / (2 * Real.sqrt lam) := by rw [div_div]

/-- For all real `t` and `c`, `t * c / (2 * sqrt t) = sqrt t * c / 2`. No sign condition
is needed: for `t ≤ 0` both sides vanish, since then `sqrt t = 0`. -/
private lemma mul_div_two_mul_sqrt (t c : ℝ) :
    t * c / (2 * Real.sqrt t) = Real.sqrt t * c / 2 := by
  rw [mul_comm 2 (Real.sqrt t), ← div_div, mul_div_right_comm, Real.div_sqrt]

/-- Small-noise consistency under the source condition `xdag = A† w`,
`b = A xdag`: if `‖bdelta - b‖ ≤ delta` and `xlam` solves the normal
equations for `bdelta` at `lam > 0`, then
`‖xlam - xdag‖ ≤ delta / (2 * sqrt lam) + sqrt lam * ‖w‖ / 2`. -/
theorem consistency_bound (A : H →L[ℝ] K) (xdag : H) (w : K) (b bdelta : K)
    (xlam : H) {lam delta : ℝ} (hlam : 0 < lam)
    (hsource : xdag = ContinuousLinearMap.adjoint A w)
    (hb : b = A xdag) (hnoise : ‖bdelta - b‖ ≤ delta)
    (hxlam : tikhonovOperator A lam xlam = ContinuousLinearMap.adjoint A bdelta) :
    ‖xlam - xdag‖ ≤ delta / (2 * Real.sqrt lam) + Real.sqrt lam * ‖w‖ / 2 := by
  have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have he : tikhonovOperator A lam (xlam - xdag)
      = ContinuousLinearMap.adjoint A ((bdelta - b) - lam • w) := by
    have h_expand : tikhonovOperator A lam (xlam - xdag)
        = tikhonovOperator A lam xlam - tikhonovOperator A lam xdag := by
      rw [map_sub]
    rw [h_expand, hxlam]
    have h_xdag : tikhonovOperator A lam xdag
        = ContinuousLinearMap.adjoint A (b + lam • w) := by
      have h1 : tikhonovOperator A lam xdag
          = (ContinuousLinearMap.adjoint A) (A xdag) + lam • xdag :=
        tikhonovOperator_apply A lam xdag
      rw [h1, hsource]
      have hb' : A (ContinuousLinearMap.adjoint A w) = b := by
        rw [← hsource]
        exact hb.symm
      rw [hb']
      rw [← map_smul, ← map_add]
    rw [h_xdag, ← map_sub]
    congr 1
    abel
  have h_norm : ‖xlam - xdag‖ ≤ ‖(bdelta - b) - lam • w‖ / (2 * Real.sqrt lam) :=
    norm_le_of_normal_equations A _ _ hlam he
  have h_smul_norm : ‖lam • w‖ = lam * ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
  have h_z_le : ‖(bdelta - b) - lam • w‖ ≤ delta + lam * ‖w‖ := by
    calc ‖(bdelta - b) - lam • w‖ ≤ ‖bdelta - b‖ + ‖lam • w‖ := norm_sub_le _ _
      _ ≤ delta + lam * ‖w‖ := by
        rw [h_smul_norm]
        gcongr
  have h_pos : 0 < 2 * Real.sqrt lam := mul_pos (by norm_num) hsqrt_pos
  have h_div_le : ‖(bdelta - b) - lam • w‖ / (2 * Real.sqrt lam)
      ≤ (delta + lam * ‖w‖) / (2 * Real.sqrt lam) := by
    rw [div_le_div_iff_of_pos_right h_pos]
    exact h_z_le
  have h_lam_div : lam * ‖w‖ / (2 * Real.sqrt lam) = Real.sqrt lam * ‖w‖ / 2 :=
    mul_div_two_mul_sqrt lam ‖w‖
  calc ‖xlam - xdag‖ ≤ ‖(bdelta - b) - lam • w‖ / (2 * Real.sqrt lam) := h_norm
    _ ≤ (delta + lam * ‖w‖) / (2 * Real.sqrt lam) := h_div_le
    _ = delta / (2 * Real.sqrt lam) + lam * ‖w‖ / (2 * Real.sqrt lam) := by rw [add_div]
    _ = delta / (2 * Real.sqrt lam) + Real.sqrt lam * ‖w‖ / 2 := by rw [h_lam_div]

/-- Convergence with the parameter choice `lam(delta) = delta`: if `xdag` is orthogonal to the
kernel of `A`, `b = A xdag`, and for all sufficiently small `delta > 0` the Tikhonov solution
`xlam delta` solves the normal equations for data `bdelta delta` within `delta` of `b`, then
`xlam delta → xdag` as `delta → 0+`. No source condition is needed for convergence (it is needed
only for the rate in `consistency_bound`): the source-condition setting `xdag = A† w` of
Engl–Hanke–Neubauer and Kirsch is a special case, since the range of `A†` is orthogonal to the
kernel of `A`. Likewise the data hypothesis need only hold eventually as `delta → 0+`; requiring
it for every `delta > 0` is a special case. Every element of `(ker A)ᗮ` is approximated by
source elements `A† w'`, to which `consistency_bound` applies. -/
theorem convergence (A : H →L[ℝ] K) (xdag : H) (b : K)
    (xlam : ℝ → H) (bdelta : ℝ → K)
    (hsource : xdag ∈ (LinearMap.ker (A : H →ₗ[ℝ] K))ᗮ) (hb : b = A xdag)
    (h : ∀ᶠ delta in 𝓝[>] (0 : ℝ),
      tikhonovOperator A delta (xlam delta) = ContinuousLinearMap.adjoint A (bdelta delta) ∧
        ‖bdelta delta - b‖ ≤ delta) :
    Filter.Tendsto (fun delta : ℝ => xlam delta) (𝓝[>] 0) (𝓝 xdag) := by
  have h_sqrt_tendsto : Filter.Tendsto (fun delta : ℝ => Real.sqrt delta) (𝓝[>] 0) (𝓝 0) := by
    have h_cont : Filter.Tendsto (fun delta : ℝ => Real.sqrt delta) (𝓝 0) (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.tendsto 0
    rw [Real.sqrt_zero] at h_cont
    exact h_cont.mono_left nhdsWithin_le_nhds
  -- `(ker A)ᗮ` is the closure of the range of `A†`.
  rw [ContinuousLinearMap.orthogonal_ker] at hsource
  have hs : xdag ∈ closure
      ((LinearMap.range (ContinuousLinearMap.adjoint A : K →ₗ[ℝ] H) : Set H)) := by
    rw [← Submodule.topologicalClosure_coe]
    exact hsource
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Approximate `xdag` by a source element `xdag' = A† w'`.
  obtain ⟨xdag', ⟨w', hw'⟩, hclose⟩ := Metric.mem_closure_iff.mp hs (ε / 2) (by linarith)
  set e0 := xdag - xdag' with he0
  have he0_lt : ‖e0‖ < ε / 2 := by rwa [he0, ← dist_eq_norm]
  have hsqrt : ∀ᶠ d in 𝓝[>] (0 : ℝ), Real.sqrt d / 2 + Real.sqrt d * ‖w'‖ / 2 < ε / 2 := by
    have h_bound : Filter.Tendsto (fun d : ℝ => Real.sqrt d / 2 + Real.sqrt d * ‖w'‖ / 2)
        (𝓝[>] 0) (𝓝 0) := by
      simpa using (h_sqrt_tendsto.div_const 2).add
        ((h_sqrt_tendsto.mul_const ‖w'‖).div_const 2)
    exact h_bound (Iio_mem_nhds (half_pos hε))
  filter_upwards [self_mem_nhdsWithin, h, hsqrt] with d hd hdata hsq
  obtain ⟨hx, hnoise⟩ := hdata
  -- `u` solves the normal equations for the exact data `A e0`, and `‖u - e0‖ ≤ ‖e0‖`.
  obtain ⟨u, hu⟩ := exists_tikhonov_normal_equations A (A e0) d hd
  have hT : tikhonovOperator A d (u - e0) = -((d : ℝ) • e0) := by
    rw [map_sub, hu, tikhonovOperator_apply]
    simp
  have hue : ‖u - e0‖ ≤ ‖e0‖ := by
    have h1 := tikhonovOperator_le_norm A d (u - e0)
    rw [hT, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hd] at h1
    exact le_of_mul_le_mul_left h1 hd
  -- `xlam d - u` solves the normal equations for `bdelta d - A e0`, at noise level `d`
  -- around `A xdag'`, with source element `w'`.
  have hT' : tikhonovOperator A d (xlam d - u) =
      ContinuousLinearMap.adjoint A (bdelta d - A e0) := by
    rw [map_sub, hx, hu]
    simp only [map_sub]
  have hnoise' : ‖(bdelta d - A e0) - A xdag'‖ ≤ d := by
    have : (bdelta d - A e0) - A xdag' = bdelta d - b := by
      rw [hb, he0, map_sub]
      abel
    rw [this]
    exact hnoise
  have hcons := consistency_bound A xdag' w' (A xdag') (bdelta d - A e0) (xlam d - u) hd
    hw'.symm rfl hnoise' hT'
  have h_delta_eq : d / (2 * Real.sqrt d) = Real.sqrt d / 2 := by
    simpa using mul_div_two_mul_sqrt d 1
  rw [h_delta_eq] at hcons
  have hsplit : xlam d - xdag = (xlam d - u - xdag') + (u - e0) := by
    rw [he0]
    abel
  rw [dist_eq_norm, hsplit]
  calc ‖(xlam d - u - xdag') + (u - e0)‖ ≤ ‖xlam d - u - xdag'‖ + ‖u - e0‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt (hcons.trans hsq.le) (hue.trans_lt he0_lt)
    _ = ε := by ring

end MathlibExt.Analysis.FunctionalAnalysis.TikhonovConsistency
