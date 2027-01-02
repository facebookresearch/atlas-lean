/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# A nonsingular pointwise derivative without a local inverse

The first coordinate has positive derivative at zero but has negative derivative arbitrarily
close to zero. Injectivity on an interval would force one of the two monotonicity orders.
-/

@[expose] public section

open Set Filter Function Real
open scoped Topology Real

namespace PointwiseInverseExample

private noncomputable abbrev coord (x : ℝ) := x ^ 2 * sin x⁻¹ + x / 2

/-- **An oscillating perturbation of an invertible planar linear map.**
Define $F(x,y)=(x^2\sin(1/x)+x/2,y)$ at $x\ne0$ and $F(0,y)=(0,y)$.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§8.5, Exercise 8.5.7, p. 58. -/
noncomputable def oscillatingMap (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 ^ 2 * sin p.1⁻¹ + p.1 / 2, p.2)

private theorem deriv_zero : HasDerivAt coord (1/2) 0 := by
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  have h : Tendsto (fun t : ℝ => t * sin t⁻¹) (𝓝 0) (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero (fun _ => abs_nonneg _) (g := fun t : ℝ => |t|)
    · intro t
      rw [abs_mul]; simpa using mul_le_mul_of_nonneg_left (abs_sin_le_one t⁻¹) (abs_nonneg t)
    · simpa using continuous_abs.continuousAt.tendsto (x := (0 : ℝ))
  have H := (h.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))).add_const (1/2)
  rw [zero_add] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn : t ≠ 0 := ht
  change t * sin t⁻¹ + 1 / 2 = t⁻¹ * (coord (0 + t) - coord 0)
  simp only [coord, zero_add, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_div, add_zero, sub_zero]
  field_simp

private theorem deriv_off {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt coord (2*x*sin x⁻¹ - cos x⁻¹ + 1/2) x := by
  have h := ((hasDerivAt_pow 2 x).mul ((Real.hasDerivAt_sin x⁻¹).comp x
    (hasDerivAt_inv hx))).add ((hasDerivAt_id x).div_const 2)
  convert h using 1
  · rfl
  · dsimp; field_simp; ring

/-- **Differentiability of the oscillating map and its invertible derivative on the vertical axis.**
The oscillating map $F$ is differentiable at every point of the plane. At each $(0,y)$ its
derivative is an invertible linear operator, given by $(u,v)\mapsto(u/2,v)$.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§8.5, Exercise 8.5.7 (a)–(b), p. 58. The source asks for invertibility at the origin; the statement
along the whole vertical axis is derived here. -/
theorem differentiable_and_invertible_on_axis : Differentiable ℝ oscillatingMap ∧
    ∀ y : ℝ, ∃ e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ),
      HasFDerivAt oscillatingMap (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (0, y) ∧
      ∀ u v : ℝ, e (u,v) = (u/2,v) := by
  constructor
  · have hc : Differentiable ℝ coord := fun x => by
      rcases eq_or_ne x 0 with rfl | h
      · exact deriv_zero.differentiableAt
      · exact (deriv_off h).differentiableAt
    exact fun q => ((hc q.1).hasFDerivAt.prodMap q (hasFDerivAt_id q.2)).differentiableAt
  · intro y
    let c := (ContinuousLinearEquiv.unitsEquivAut ℝ) (Units.mk0 (1/2 : ℝ) (by norm_num))
    refine ⟨c.prodCongr (.refl ℝ ℝ), ?_, ?_⟩
    · exact (deriv_zero.hasFDerivAt_equiv (by norm_num)).prodMap (0, y) (hasFDerivAt_id y)
    · intro u v
      simp [c, div_eq_mul_inv]

private lemma exists_negative_deriv {r : ℝ} (hr : 0 < r) :
    ∃ x ∈ Ioo (0 : ℝ) r, deriv coord x < 0 := by
  have hπ : 0 < 2 * Real.pi := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 / r) / (2 * Real.pi))
  let A := (n : ℝ) * (2*Real.pi)
  have hA : 1 / r < A := (div_lt_iff₀ hπ).mp hn
  have hA₀ : 0 < A := lt_trans (by positivity : 0 < 1/r) hA
  have hAr := (div_lt_iff₀ hr).mp hA
  refine ⟨A⁻¹, ⟨inv_pos.mpr hA₀, ?_⟩, ?_⟩
  · rw [inv_eq_one_div, div_lt_iff₀ hA₀]; linarith [mul_comm r A]
  · rw [(deriv_off (inv_ne_zero hA₀.ne')).deriv, inv_inv]
    have hsin : sin A = 0 := by
      change sin ((n : ℝ)*(2*Real.pi)) = 0
      rw [show (n : ℝ)*(2*Real.pi) = ((2*n : ℕ) : ℝ)*Real.pi by push_cast; ring, sin_nat_mul_pi]
    rw [hsin, show cos A = 1 from cos_nat_mul_two_pi n]; norm_num

/-- **The oscillating map is not injective on any right-sided neighbourhood of an axis point.**
For every $y\in\mathbb R$ and every set $U$ containing all points $(x,y')$ near $(0,y)$ with
$x>0$ (a neighbourhood of $(0,y)$ within the half-plane $x>0$) there are distinct points of $U$
with the same image under $F(x,y)=(x^2\sin(1/x)+x/2,y)$, extended at $x=0$ by $(0,y)$. A
neighbourhood of $(0,y)$, the setting of the source, is the special case.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§8.5, Exercise 8.5.7(c), p. 58. The extension from the origin to the whole vertical axis, and from
neighbourhoods to right-sided ones, is derived here. -/
theorem not_injOn_nhds_axis (y : ℝ) {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝[{p | 0 < p.1}] (0, y)) :
    ¬InjOn oscillatingMap U := by
  intro hi
  have h : (fun t : ℝ => (t, y)) ⁻¹' U ∈ 𝓝[>] (0 : ℝ) := by
    have hc : Tendsto (fun t : ℝ => (t, y)) (𝓝[>] 0) (𝓝[{p : ℝ × ℝ | 0 < p.1}] (0, y)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (eventually_nhdsWithin_of_forall fun t ht => ht)
      exact ((continuous_id.prodMk continuous_const).tendsto (0 : ℝ)).mono_left
        nhdsWithin_le_nhds
    exact hc hU
  obtain ⟨r, hr, hrU⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp h
  have hr : (0 : ℝ) < r := hr
  -- `coord` has derivative `3/2` at each point `1/((2n+1)π)`.
  have exists_positive_deriv {r : ℝ} (hr : 0 < r) : ∃ x ∈ Ioo (0 : ℝ) r, 0 < deriv coord x := by
    have hπ : 0 < 2 * Real.pi := by positivity
    obtain ⟨n, hn⟩ := exists_nat_gt ((1 / r) / (2 * Real.pi))
    let B := ((2 * n + 1 : ℕ) : ℝ) * Real.pi
    have hA : 1 / r < (n : ℝ) * (2 * Real.pi) := (div_lt_iff₀ hπ).mp hn
    have hB : 1 / r < B := by
      have : (n : ℝ) * (2 * Real.pi) ≤ B := by
        change _ ≤ ((2 * n + 1 : ℕ) : ℝ) * Real.pi
        push_cast; nlinarith [Real.pi_pos]
      linarith
    have hB₀ : 0 < B := lt_trans (by positivity : 0 < 1/r) hB
    have hBr := (div_lt_iff₀ hr).mp hB
    refine ⟨B⁻¹, ⟨inv_pos.mpr hB₀, ?_⟩, ?_⟩
    · rw [inv_eq_one_div, div_lt_iff₀ hB₀]; linarith [mul_comm r B]
    · rw [(deriv_off (inv_ne_zero hB₀.ne')).deriv, inv_inv]
      have hsin : sin B = 0 := sin_nat_mul_pi _
      have hcos : cos B = -1 := by
        change cos (((2 * n + 1 : ℕ) : ℝ) * Real.pi) = -1
        rw [cos_nat_mul_pi, Odd.neg_one_pow ⟨n, rfl⟩]
      rw [hsin, hcos]; norm_num
  -- On an interval inside `(0, r)`, `coord` has a negative and a positive derivative at
  -- interior points, so it is neither strictly increasing nor strictly decreasing there.
  obtain ⟨xm, hxm, hneg⟩ := exists_negative_deriv (show 0 < r / 2 by linarith)
  obtain ⟨xp, hxp, hpos⟩ := exists_positive_deriv hxm.1
  let s := Icc (xp / 2) (r / 2)
  have hsub {t : ℝ} (ht : t ∈ s) : (t, y) ∈ U :=
    hrU ⟨by linarith [ht.1, hxp.1], by linarith [ht.2]⟩
  have hi' : InjOn coord s := fun x hx z hz he => congrArg Prod.fst (hi (hsub hx) (hsub hz)
    (show oscillatingMap (x, y) = oscillatingMap (z, y) from Prod.ext he rfl))
  have hc : Continuous coord := continuous_fst.comp
    (differentiable_and_invertible_on_axis.1.continuous.comp
      (continuous_id.prodMk (continuous_const (y := y))))
  rcases hc.continuousOn.strictMonoOn_of_injOn_Icc' (show xp / 2 ≤ r / 2 by linarith [hxp.2, hxm.2])
    hi' with hm | hm
  · have H := hm.monotoneOn.derivWithin_nonneg (x := xm)
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds (by linarith [hxp.1, hxp.2]) hxm.2)] at H
    exact hneg.not_ge H
  · have H := hm.antitoneOn.derivWithin_nonpos (x := xp)
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds (by linarith [hxp.1]) (by linarith [hxp.2, hxm.2]))]
      at H
    exact hpos.not_ge H

/-- **Failure of continuous differentiability despite an invertible pointwise derivative.**
For each real $y$, the oscillating map is not $C^1$ at $(0,y)$.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§8.5, Exercise 8.5.7(d), p. 58. The pointwise failure along the entire vertical axis is derived
here. -/
theorem not_contDiffAt_axis (y : ℝ) : ¬ContDiffAt ℝ 1 oscillatingMap (0, y) := by
  intro hc
  obtain ⟨e, he, -⟩ := differentiable_and_invertible_on_axis.2 y
  let P := hc.toOpenPartialHomeomorph oscillatingMap he one_ne_zero
  have hp : (0, y) ∈ P.source := hc.mem_toOpenPartialHomeomorph_source he one_ne_zero
  exact not_injOn_nhds_axis y (mem_nhdsWithin_of_mem_nhds (P.open_source.mem_nhds hp)) P.injOn

end PointwiseInverseExample
