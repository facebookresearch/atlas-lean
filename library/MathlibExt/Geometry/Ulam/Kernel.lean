/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The integral kernel of the two cutting moments

The variables `u` and `v` index the cut and the point on the meridian, respectively.
Taking an Abel integral in `u` raises an odd power of `√(u - v)` to an even power.
The remaining factor is smooth in the two variables and any auxiliary parameters.
We differentiate the resulting integral without differentiating the velocity of the meridian.
-/

@[expose] public noncomputable section

namespace MathlibExt.Geometry.UlamWanted.Ulam

open MeasureTheory Set Filter Topology
open scoped ContDiff Real

private lemma segment_difference {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f g : ℝ → E} (hd : ∀ x, HasDerivAt f (g x) x)
    (hg : Continuous g) (u v : ℝ) :
    f u - f v = (u - v) • ∫ t in (0 : ℝ)..1, g (v + t * (u - v)) := by
  have h (t : ℝ) : HasDerivAt (fun t => f (v + t * (u - v)))
      ((u - v) • g (v + t * (u - v))) t := by
    simpa [Function.comp_def] using (hd (v + t * (u - v))).scomp t
      (((hasDerivAt_id' t).mul_const (u - v)).const_add v)
  have hc : Continuous (fun t => (u - v) • g (v + t * (u - v))) := by fun_prop
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => h t) (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_smul] at he
  simpa using he.symm

/-- The mean derivative of `f` along the segment from `z.2` to `z.1`. -/
def meanSlope (f : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, deriv f (z.2 + t * (z.1 - z.2))

/-- For a smooth real function the mean derivative is smooth in both endpoints,
by `ContDiff.parametric_intervalIntegral`. -/
theorem smooth_meanSlope {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (meanSlope f) := by
  have h := (contDiff_infty_iff_deriv.mp hf).2
  exact ContDiff.parametric_intervalIntegral (μ := volume) (a := 0) (b := 1)
    (h.comp (by fun_prop : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × ℝ =>
      z.1.2 + z.2 * (z.1.1 - z.1.2))))

/-- The coefficient of the difference of cut parameters at an axial coordinate `x`,
with `P` and `Q` the linear and constant offset terms. -/
def gapFactor (P Q : ℝ → ℝ) (u v x : ℝ) : ℝ :=
  x ^ 2 / (u * v) - 2 * x * meanSlope P (u, v) - meanSlope Q (u, v)

/-- For smooth `P, Q` and positive `u, v`, the difference of the two squared cut heights
at any `x` factors even when the two parameters coincide. -/
theorem gap_eq {P Q : ℝ → ℝ} (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (x : ℝ) :
    (x ^ 2 * (1 / v - 1) + 2 * x * P v + Q v) -
        (x ^ 2 * (1 / u - 1) + 2 * x * P u + Q u) =
      (u - v) * gapFactor P Q u v x := by
  have he (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
      f u = f v + (u - v) * meanSlope f (u, v) := by
    rw [add_comm, ← sub_eq_iff_eq_add]
    exact segment_difference (fun x => (hf.differentiable (by simp) x).hasDerivAt)
      (contDiff_infty_iff_deriv.mp hf).2.continuous u v
  rw [he P hP, he Q hQ, gapFactor]
  field_simp
  ring

section Calculus

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For a real Banach space, if the integrand and its first partial derivative are
continuous on the plane, differentiating the integral to the moving upper endpoint gives
one boundary term. -/
theorem hasDerivAt_history [CompleteSpace E] {F D : ℝ → ℝ → E} (hF : Continuous F.uncurry)
    (hD : Continuous D.uncurry) (hd : ∀ u v, HasDerivAt (fun t => F t v) (D u v) u)
    (a u : ℝ) : HasDerivAt (fun t => ∫ v in a..t, F t v)
      (F u u + ∫ v in a..u, D u v) u := by
  -- The difference quotient of the integrand is a continuous mean, including at `u`.
  let G (s v : ℝ) := ∫ t in (0 : ℝ)..1, D (u + t * (s - u)) v
  have hG : Continuous G.uncurry := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact hD.comp (by fun_prop : Continuous (fun z : (ℝ × ℝ) × ℝ =>
      (u + z.2 * (z.1.1 - u), z.1.2)))
  have hc : Continuous (fun s => ∫ v in a..s, G s v) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hG continuous_id
  have ht : Tendsto (fun s => ∫ v in a..s, G s v) (𝓝[≠] u) (𝓝 (∫ v in a..u, D u v)) := by
    have h := hc.continuousAt (x := u) |>.continuousWithinAt (s := {u}ᶜ)
    simpa [ContinuousWithinAt, G, intervalIntegral.integral_const] using h
  have hu := hF.uncurry_left u
  have hf := intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable a u)
    (hu.stronglyMeasurableAtFilter _ _) hu.continuousAt
  rw [hasDerivAt_iff_tendsto_slope] at hf ⊢
  refine (hf.add ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hne : s - u ≠ 0 := sub_ne_zero.mpr hs
  have he : (∫ v in a..s, F s v) - (∫ v in a..s, F u v) =
      (s - u) • ∫ v in a..s, G s v := by
    rw [← intervalIntegral.integral_sub ((hF.uncurry_left s).intervalIntegrable a s)
      (hu.intervalIntegrable a s), ← intervalIntegral.integral_smul]
    exact intervalIntegral.integral_congr fun v _ =>
      segment_difference (fun x => hd x v) (hD.uncurry_right v) s u
  simp only [slope_def_module]
  rw [show (∫ v in a..s, F s v) = (s - u) • (∫ v in a..s, G s v) + ∫ v in a..s, F u v
    from sub_eq_iff_eq_add.mp he, add_sub_assoc, smul_add, inv_smul_smul₀ hne, add_comm]

/-- Integrate a function of the cut parameter after a quadratic shift from `u` down to `a`. -/
def abel (a : ℝ) (f : ℝ → E) (u : ℝ) : E :=
  ∫ t in (0 : ℝ)..√(u - a), f (u - t ^ 2)

/-- The regular part of the Abel integral of a kernel with power `2 * m + 1` of the
square root of the parameter difference. The integration variable is an angle. -/
def angleKernel (m : ℕ) (K : ℝ × ℝ × T → E) (z : ℝ × ℝ × T) : E :=
  ∫ r in (0 : ℝ)..π / 2, Real.cos r ^ (2 * (m + 1)) •
    K (z.1 - (z.1 - z.2.1) * Real.sin r ^ 2, z.2)

/-- The angular average preserves joint smoothness of the kernel by
`ContDiff.parametric_intervalIntegral`. -/
theorem smooth_angleKernel [NormedAddCommGroup T] [NormedSpace ℝ T]
    (m : ℕ) {K : ℝ × ℝ × T → E} (hK : ContDiff ℝ ∞ K) :
    ContDiff ℝ ∞ (angleKernel m K) := by
  have h : ContDiff ℝ ∞ (fun z : (ℝ × ℝ × T) × ℝ => Real.cos z.2 ^ (2 * (m + 1)) •
      K (z.1.1 - (z.1.1 - z.1.2.1) * Real.sin z.2 ^ 2, z.1.2)) := by fun_prop
  exact ContDiff.parametric_intervalIntegral (μ := volume) (a := 0) (b := π / 2) h

/-- For Banach-valued kernels and fixed `m`, the diagonal angular average scales
every kernel by the same positive constant. -/
theorem angleKernel_diag [CompleteSpace E] (m : ℕ) : ∃ c : ℝ, 0 < c ∧
    ∀ (K : ℝ × ℝ × T → E) (u : ℝ) (y : T), angleKernel m K (u, u, y) = c • K (u, u, y) := by
  refine ⟨∫ r in (0 : ℝ)..π / 2, Real.cos r ^ (2 * (m + 1)), ?_, ?_⟩
  · refine intervalIntegral.integral_pos Real.pi_div_two_pos (by fun_prop) ?_
      ⟨0, ⟨le_rfl, Real.pi_div_two_pos.le⟩, by simp⟩
    intro r hr
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg _) _
  · intro K u y
    simp only [angleKernel, sub_self, zero_mul, sub_zero, intervalIntegral.integral_smul_const]

private lemma cut_tail {f : ℝ → E} (hf : Continuous f) {a b c : ℝ} (hbc : b ≤ c)
    (hz : ∀ x ∈ Icc b c, f x = 0) : (∫ x in a..b, f x) = ∫ x in a..c, f x := by
  have h : (∫ x in b..c, f x) = ∫ _x in b..c, (0 : E) :=
    intervalIntegral.integral_congr (by rw [uIcc_of_le hbc]; exact hz)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable a b)
    (hf.intervalIntegrable b c), h]
  simp

private lemma angle_substitution [TopologicalSpace T] (m : ℕ) {K : ℝ × ℝ × T → E}
    (hK : Continuous K)
    {u v : ℝ} (hvu : v ≤ u) (y : T) :
    (∫ t in (0 : ℝ)..√(u - v), √(u - t ^ 2 - v) ^ (2 * m + 1) • K (u - t ^ 2, v, y)) =
      (u - v) ^ (m + 1) • angleKernel m K (u, v, y) := by
  have huv := sub_nonneg.mpr hvu
  let g (t : ℝ) := √(u - t ^ 2 - v) ^ (2 * m + 1) • K (u - t ^ 2, v, y)
  have hg : Continuous g := by unfold g; fun_prop
  have h := intervalIntegral.integral_deriv_smul_comp (a := (0 : ℝ)) (b := π / 2)
    (fun r _ => (Real.hasDerivAt_sin r).const_mul √(u - v)) (by fun_prop) hg
  simp only [Real.sin_zero, mul_zero, Real.sin_pi_div_two, mul_one] at h
  change (∫ t in (0 : ℝ)..√(u - v), g t) = _
  rw [← h, angleKernel, ← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le Real.pi_div_two_pos.le] at hr
  have hc := Real.cos_nonneg_of_mem_Icc (x := r)
    ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans hr.1, hr.2⟩
  have he : u - (u - v) * Real.sin r ^ 2 - v = (√(u - v) * Real.cos r) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt huv]
    linear_combination -(u - v) * (Real.sin_sq_add_cos_sq r)
  simp only [Function.comp_apply, g, mul_pow (√(u - v)) (Real.sin r), Real.sq_sqrt huv, he,
    Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hc), ← mul_smul]
  congr 1
  rw [← pow_succ', show 2 * m + 1 + 1 = 2 * (m + 1) by omega, mul_pow,
    pow_mul (√(u - v)), Real.sq_sqrt huv]

/-- The Volterra integral of a kernel with integer vanishing order `n`, evaluated on a
parameter curve `Y`. -/
def history (a : ℝ) (n : ℕ) (K : ℝ × ℝ × T → E) (Y : ℝ → T) (u : ℝ) : E :=
  ∫ v in a..u, (u - v) ^ n • K (u, v, Y v)

/-- For a continuous kernel and parameter curve, the Abel integral from `a` at `u ≥ a`
turns the odd square-root power `2 * m + 1` into the integer power `m + 1`. -/
theorem abel_eq_history [TopologicalSpace T] (m : ℕ) {K : ℝ × ℝ × T → E} (hK : Continuous K)
    {Y : ℝ → T} (hY : Continuous Y) {a u : ℝ} (hu : a ≤ u) :
    abel a (fun s => ∫ v in a..s, √(s - v) ^ (2 * m + 1) • K (s, v, Y v)) u =
      history a (m + 1) (angleKernel m K) Y u := by
  let F (t v : ℝ) := √(u - t ^ 2 - v) ^ (2 * m + 1) • K (u - t ^ 2, v, Y v)
  have hF : Continuous F.uncurry := by unfold Function.uncurry F; fun_prop
  have hi : IntegrableOn F.uncurry (uIoc 0 √(u - a) ×ˢ uIoc a u) :=
    (hF.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  calc
    _ = ∫ t in (0 : ℝ)..√(u - a), ∫ v in a..u, F t v := by
      refine intervalIntegral.integral_congr fun t _ =>
        cut_tail (hF.uncurry_left t) (sub_le_self u (sq_nonneg t)) ?_
      intro v hv
      simp [F, Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hv.1)]
    _ = ∫ v in a..u, ∫ t in (0 : ℝ)..√(u - a), F t v :=
      intervalIntegral_intervalIntegral_swap hi
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le hu] at hv
      refine Eq.trans ?_ (angle_substitution m hK hv.2 (Y v))
      refine (cut_tail (hF.uncurry_right v) (Real.sqrt_le_sqrt (sub_le_sub_left hv.1 u)) ?_).symm
      intro t ht
      have hn : u - t ^ 2 - v ≤ 0 := by
        nlinarith [ht.1, Real.sqrt_nonneg (u - v), Real.sq_sqrt (sub_nonneg.mpr hv.2)]
      simp [F, Real.sqrt_eq_zero_of_nonpos hn]

variable [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- Partial derivative in the cut parameter. -/
def cutDeriv (K : ℝ × ℝ × T → E) (z : ℝ × ℝ × T) : E :=
  fderiv ℝ K z (1, 0)

/-- The partial derivative in the cut parameter preserves smoothness by
`ContDiff.fderiv_right` and `ContDiff.clm_apply`. -/
theorem smooth_cutDeriv {K : ℝ × ℝ × T → E} (hK : ContDiff ℝ ∞ K) :
    ContDiff ℝ ∞ (cutDeriv K) := by
  exact (hK.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- The derivative in the first coordinate of a smooth kernel is `cutDeriv`,
by `HasFDerivAt.comp_hasDerivAt`. -/
theorem hasDerivAt_cut {K : ℝ × ℝ × T → E} (hK : ContDiff ℝ ∞ K) (u v : ℝ) (y : T) :
    HasDerivAt (fun t => K (t, v, y)) (cutDeriv K (u, v, y)) u := by
  exact (hK.differentiable (by simp) (u, v, y)).hasFDerivAt.comp_hasDerivAt u
    ((hasDerivAt_id' u).prodMk (hasDerivAt_const u (v, y)))

/-- The regular factor remaining on differentiating a kernel of order `n + 1` once
and extracting the power `n` of the difference. -/
def lowerOrder (n : ℕ) (K : ℝ × ℝ × T → E) (z : ℝ × ℝ × T) : E :=
  (↑(n + 1) : ℝ) • K z + (z.1 - z.2.1) • cutDeriv K z

/-- Successively remove the `n` vanishing orders of a kernel by differentiation. -/
def regularPart : ℕ → (ℝ × ℝ × T → E) → (ℝ × ℝ × T → E)
  | 0, K => K
  | n + 1, K => regularPart n (lowerOrder n K)

/-- One step of order reduction preserves smoothness. -/
theorem smooth_lowerOrder (n : ℕ) {K : ℝ × ℝ × T → E} (hK : ContDiff ℝ ∞ K) :
    ContDiff ℝ ∞ (lowerOrder n K) := by
  have hd := smooth_cutDeriv hK
  unfold lowerOrder
  fun_prop

/-- Reducing any number of vanishing orders preserves smoothness. -/
theorem smooth_regularPart (n : ℕ) {K : ℝ × ℝ × T → E} (hK : ContDiff ℝ ∞ K) :
    ContDiff ℝ ∞ (regularPart n K) := by
  induction n generalizing K with
  | zero => exact hK
  | succ n ih => exact ih (smooth_lowerOrder n hK)

variable [CompleteSpace E]

/-- For a smooth Banach-valued kernel and a continuous parameter curve, differentiating
an integral of positive order lowers the order by one without a boundary term. -/
theorem hasDerivAt_history_succ (a : ℝ) (n : ℕ) {K : ℝ × ℝ × T → E}
    (hK : ContDiff ℝ ∞ K) {Y : ℝ → T} (hY : Continuous Y) (u : ℝ) :
    HasDerivAt (history a (n + 1) K Y) (history a n (lowerOrder n K) Y u) u := by
  have hc := hK.continuous
  have hd := (smooth_lowerOrder n hK).continuous
  have h := hasDerivAt_history (F := fun t v => (t - v) ^ (n + 1) • K (t, v, Y v))
    (D := fun t v => (t - v) ^ n • lowerOrder n K (t, v, Y v))
    (by unfold Function.uncurry; fun_prop) (by unfold Function.uncurry; fun_prop) (by
      intro t v
      have h := (((hasDerivAt_id' t).sub_const v).pow (n + 1)).smul (hasDerivAt_cut hK t v (Y v))
      convert h using 1
      simp only [lowerOrder, Nat.add_sub_cancel, mul_one, pow_succ, smul_add, ← mul_smul]
      rw [mul_comm ((n + 1 : ℕ) : ℝ), add_comm]
      rfl) a u
  unfold history
  simpa using h

/-- For a smooth Banach-valued kernel `K` and continuous `Y`, the derivative of order
`n + 1` is the sum of `n!` times the diagonal kernel and the integral of the first partial
derivative of `regularPart n K`. -/
theorem iteratedDeriv_history (a : ℝ) (n : ℕ) {K : ℝ × ℝ × T → E}
    (hK : ContDiff ℝ ∞ K) {Y : ℝ → T} (hY : Continuous Y) (u : ℝ) :
    iteratedDeriv (n + 1) (history a n K Y) u =
      (n.factorial : ℝ) • K (u, u, Y u) + ∫ v in a..u, cutDeriv (regularPart n K) (u, v, Y v) := by
  induction n generalizing K with
  | zero =>
    have hc := hK.continuous
    have hc' := (smooth_cutDeriv hK).continuous
    have h := hasDerivAt_history (F := fun t v => K (t, v, Y v))
      (D := fun t v => cutDeriv K (t, v, Y v))
      (by unfold Function.uncurry; fun_prop) (by unfold Function.uncurry; fun_prop)
      (fun t v => hasDerivAt_cut hK t v (Y v)) a u
    rw [iteratedDeriv_succ, iteratedDeriv_zero]
    unfold history
    simpa [regularPart] using h.deriv
  | succ n ih =>
    have he : deriv (history a (n + 1) K Y) = history a n (lowerOrder n K) Y :=
      funext fun t => (hasDerivAt_history_succ a n hK hY t).deriv
    rw [iteratedDeriv_succ', he, ih (smooth_lowerOrder n hK), regularPart]
    simp only [lowerOrder, sub_self, zero_smul, add_zero, Nat.factorial_succ, Nat.cast_mul]
    rw [← mul_smul, mul_comm (n.factorial : ℝ)]

end Calculus

/-- The determinant of the two signed moment columns is positive when their weights
are positive and the shifted axial coordinates straddle zero. -/
theorem moment_det_pos {x y h p q : ℝ} (hx : 0 < x + h) (hy : h < y)
    (hp : 0 < p) (hq : 0 < q) :
    0 < ((x + h) * p) * ((-y + h) ^ 2 * q) - ((-y + h) * q) * ((x + h) ^ 2 * p) := by
  have he : ((x + h) * p) * ((-y + h) ^ 2 * q) - ((-y + h) * q) * ((x + h) ^ 2 * p) =
      p * q * (x + h) * (y - h) * (x + y) := by ring
  rw [he]
  exact mul_pos (mul_pos (mul_pos (mul_pos hp hq) hx) (sub_pos.mpr hy)) (by linarith)

end MathlibExt.Geometry.UlamWanted.Ulam
