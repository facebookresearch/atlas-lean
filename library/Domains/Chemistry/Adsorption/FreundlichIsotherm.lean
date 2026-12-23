/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The Freundlich adsorption isotherm

The empirical equilibrium uptake on a heterogeneous adsorbent is `qₑ = K_F * C_e ^ (1 / n)`.
The expression is total on real inputs; it models adsorption only for `0 < K_F`, `0 < n` and
`0 ≤ C_e`. In this regime uptake starts at zero, is positive for `0 < C_e`, increases strictly
on `[0, ∞)`, and tends to infinity as `C_e → ∞`: there is no saturation capacity.

At `n = 1` the total expression is the linear Henry law `K_F * C_e`. For `0 < C_e` its
derivative is `(K_F / n) * C_e ^ (1 / n - 1)` for all real `K_F, n`; if also `0 < K_F`, then
`log qₑ = log K_F + (1 / n) * log C_e`. For `0 < K_F` and `1 ≤ n` the isotherm is concave on
`[0, ∞)`. In the favourable case `1 < n`, both `qₑ / C_e` and the derivative tend to infinity
as `C_e → 0⁺`, so there is no finite limiting Henry coefficient.

## References

- W. Somda et al., [Sustainable Au (III) adsorption using greenly Fe-BTC/PpPDA synthesized
  composite](https://doi.org/10.1098/rsos.251604), equation (2.5).
- C. M. Simon, B. Smit and M. Haranczyk, [pyIAST documentation](https://pyiast.readthedocs.io/),
  FAQ on the Freundlich isotherm and Henry's law.
-/

@[expose] public section

namespace Domains.Chemistry.Adsorption.FreundlichIsotherm

open Filter Set

/-- The Freundlich equilibrium uptake at concentration `C_e` is `K_F * C_e ^ (1 / n)`.
It models adsorption for `0 < K_F`, `0 < n` and `0 ≤ C_e`; outside this regime the same
formula uses total real division and real powers, without a physical interpretation. -/
noncomputable def freundlichUptake (K_F n C_e : ℝ) : ℝ := K_F * C_e ^ (1 / n)

/-- For `0 < n` the uptake at `C_e = 0` is zero. The physical law has `0 < K_F`, but the
identity for the total expression holds for every real `K_F`. -/
@[simp] theorem freundlichUptake_zero (K_F : ℝ) {n : ℝ} (hn : 0 < n) :
    freundlichUptake K_F n 0 = 0 := by
  rw [freundlichUptake, Real.zero_rpow (one_div_pos.mpr hn).ne', mul_zero]

/-- If `0 < K_F` and `0 < n`, the total uptake function is strictly increasing on the
physical concentration range `0 ≤ C_e`; no monotonicity on negative concentrations is claimed. -/
theorem freundlichUptake_strictMonoOn {K_F n : ℝ} (hK : 0 < K_F) (hn : 0 < n) :
    StrictMonoOn (freundlichUptake K_F n) (Ici 0) :=
  fun _ hx _ _ hxy ↦ mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx hxy (one_div_pos.mpr hn)) hK

/-- In the physical regime `0 < K_F`, `0 < n`, a strictly positive concentration `0 < C_e`
has strictly positive uptake. This is a sign claim on that domain, not on all real inputs. -/
theorem freundlichUptake_pos {K_F n C_e : ℝ} (hK : 0 < K_F) (hn : 0 < n) (hC : 0 < C_e) :
    0 < freundlichUptake K_F n C_e := by
  simpa only [freundlichUptake_zero K_F hn] using
    freundlichUptake_strictMonoOn hK hn (le_refl (0 : ℝ)) hC.le hC

/-- For `0 < K_F` and `0 < n`, uptake tends to `+∞` as `C_e → +∞`. This limit of the total
function concerns physical concentrations and rules out a finite saturation capacity. -/
theorem tendsto_freundlichUptake_atTop {K_F n : ℝ} (hK : 0 < K_F) (hn : 0 < n) :
    Tendsto (freundlichUptake K_F n) atTop atTop :=
  (tendsto_rpow_atTop (one_div_pos.mpr hn)).const_mul_atTop hK

/-- At `n = 1` uptake equals `K_F * C_e` for all real `K_F` and `C_e`. The identity is total;
it is Henry's law on the physical domain `0 < K_F`, `0 ≤ C_e`. -/
@[simp] theorem freundlichUptake_one (K_F C_e : ℝ) : freundlichUptake K_F 1 C_e = K_F * C_e := by
  simp [freundlichUptake]

/-- For `0 < K_F` and `0 < C_e`, the logarithm of uptake is `log K_F + (1 / n) * log C_e`.
The physical log-log law has `0 < n`, but the identity for the total formula holds for all `n`.
At `n = 0`, Lean takes `1 / 0 = 0`, so uptake is identically `K_F` and its logarithm is `log K_F`.
-/
theorem log_freundlichUptake {K_F C_e : ℝ} (n : ℝ) (hK : 0 < K_F) (hC : 0 < C_e) :
    Real.log (freundlichUptake K_F n C_e) = Real.log K_F + (1 / n) * Real.log C_e := by
  rw [freundlichUptake, Real.log_mul hK.ne' (Real.rpow_pos_of_pos hC _).ne', Real.log_rpow hC]

/-- At `0 < C_e` the total uptake function has derivative `(K_F / n) * C_e ^ (1 / n - 1)`.
The physical model has `0 < K_F` and `0 < n`, but the derivative formula needs neither.
At `n = 0`, Lean takes `1 / 0 = 0`, so uptake is constant at `K_F` and its derivative is `0`
at every positive concentration. -/
theorem hasDerivAt_freundlichUptake (K_F n : ℝ) {C_e : ℝ} (hC : 0 < C_e) :
    HasDerivAt (freundlichUptake K_F n) ((K_F / n) * C_e ^ (1 / n - 1)) C_e := by
  unfold freundlichUptake
  simpa only [← mul_assoc, mul_one_div] using
    (Real.hasDerivAt_rpow_const (p := 1 / n) (Or.inl hC.ne')).const_mul K_F

/-- If `0 < K_F` and `1 < n`, the physical secant slope `qₑ / C_e` tends to `+∞` as
`C_e → 0` through `0 < C_e`. The limit does not use the total quotient's value at zero. -/
theorem tendsto_freundlichUptake_div_nhdsGT_zero {K_F n : ℝ} (hK : 0 < K_F) (hn : 1 < n) :
    Tendsto (fun C_e ↦ freundlichUptake K_F n C_e / C_e) (nhdsWithin 0 (Ioi 0)) atTop := by
  have he := sub_neg.mpr ((div_lt_one (zero_lt_one.trans hn)).2 hn)
  apply ((tendsto_rpow_neg_nhdsGT_zero he).const_mul_atTop hK).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [freundlichUptake, Real.rpow_sub_one (ne_of_gt (mem_Ioi.mp hx)), mul_div_assoc]

/-- If `0 < K_F` and `1 < n`, the derivative `(K_F / n) * C_e ^ (1 / n - 1)` tends to `+∞`
as `C_e → 0` through physical `0 < C_e`. This does not assert a real derivative at zero. -/
theorem tendsto_freundlichUptake_derivative_nhdsGT_zero {K_F n : ℝ} (hK : 0 < K_F) (hn : 1 < n) :
    Tendsto (fun C_e : ℝ ↦ (K_F / n) * C_e ^ (1 / n - 1)) (nhdsWithin 0 (Ioi 0)) atTop := by
  have hn₀ := zero_lt_one.trans hn
  exact (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr ((div_lt_one hn₀).2 hn))).const_mul_atTop
    (div_pos hK hn₀)

/-- For `0 < K_F` and `1 ≤ n`, uptake is concave on the physical range `0 ≤ C_e` (including
the linear endpoint `n = 1`), not necessarily on the whole domain of the total function. -/
theorem concaveOn_freundlichUptake {K_F n : ℝ} (hK : 0 < K_F) (hn : 1 ≤ n) :
    ConcaveOn ℝ (Ici 0) (freundlichUptake K_F n) := by
  have hn₀ := zero_lt_one.trans_le hn
  exact (Real.concaveOn_rpow (one_div_pos.mpr hn₀).le ((div_le_one hn₀).2 hn)).smul hK.le

end Domains.Chemistry.Adsorption.FreundlichIsotherm
