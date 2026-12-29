/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Geometry.ThinShellMoments
import MathlibExt.Probability.Geometry.KLSSubpolynomialBound.Internal.MidpointMoments
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The isoperimetric profile `v √(1 - log v)`

The profile function `v √(1 - log v)`, its derivatives, and bounds for the correlation of a
function with values in `[0, 1]` with affine functions under a measure that satisfies the
midpoint integral inequality.
-/

open MeasureTheory Real Set Filter Topology Finset
open scoped ENNReal RealInnerProductSpace

@[expose] public noncomputable section
namespace MathlibExt.Probability.ThinShell

/-- The logarithmic factor `1 - log v` of the profile. -/
def ell (v : ℝ) : ℝ := 1 - log v

/-- The profile function `v √(1 - log v)`. -/
def prof (v : ℝ) : ℝ := v * √(ell v)

/-- The function `√(1 - log v) - 1 / (2 √(1 - log v))`, which is the first derivative of the profile
function on `(0, 1)`. -/
def prof' (v : ℝ) : ℝ := √(ell v) - 1 / (2 * √(ell v))

/-- The function `-1 / (2 v √(1 - log v)) - 1 / (4 v √(1 - log v) ^ 3)`, which is the second
derivative of the profile function on `(0, 1)`. -/
def prof'' (v : ℝ) : ℝ :=
  -(1 / (2 * v * √(ell v))) - 1 / (4 * v * √(ell v) ^ 3)

/-- `1 - log v > 1` for `v ∈ (0, 1)`. -/
lemma one_lt_ell {v : ℝ} (h : v ∈ Ioo (0 : ℝ) 1) : 1 < ell v := by
  have := log_neg h.1 h.2
  unfold ell
  linarith

/-- `√(1 - log v) ≥ 1` for `v ∈ (0, 1)`. -/
lemma one_le_sqrt_ell {v : ℝ} (h : v ∈ Ioo (0 : ℝ) 1) : 1 ≤ √(ell v) :=
  one_le_sqrt.mpr (one_lt_ell h).le

private lemma hasDerivAt_sqrt_ell {v : ℝ} (h : v ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun v => √(ell v)) (-(1 / (2 * v * √(ell v)))) v := by
  have h1 : HasDerivAt ell (-v⁻¹) v := (hasDerivAt_log h.1.ne').const_sub 1
  have h2 := h1.sqrt (by linarith [one_lt_ell h])
  convert h2 using 1
  have := one_le_sqrt_ell h
  have := h.1
  field_simp

/-- On `(0, 1)` the profile function has the derivative `prof'`. -/
lemma hasDerivAt_prof {v : ℝ} (h : v ∈ Ioo (0 : ℝ) 1) : HasDerivAt prof (prof' v) v := by
  change HasDerivAt (fun v => v * √(ell v)) _ v
  refine ((hasDerivAt_id' v).mul (hasDerivAt_sqrt_ell h)).congr_deriv ?_
  have := one_le_sqrt_ell h
  have := h.1
  unfold prof'
  field_simp
  ring

/-- On `(0, 1)` the function `prof'` has the derivative `prof''`. -/
lemma hasDerivAt_prof' {v : ℝ} (h : v ∈ Ioo (0 : ℝ) 1) : HasDerivAt prof' (prof'' v) v := by
  have h1 := one_le_sqrt_ell h
  have h2 := hasDerivAt_sqrt_ell h
  change HasDerivAt (fun v => √(ell v) - 1 / (2 * √(ell v))) _ v
  refine (h2.sub ((hasDerivAt_const v (1 : ℝ)).div (h2.const_mul 2) (by positivity))).congr_deriv ?_
  have := h.1
  unfold prof''
  field_simp
  ring

/-- The profile function is nonnegative on `[0, ∞)`. -/
lemma prof_nonneg {v : ℝ} (h : 0 ≤ v) : 0 ≤ prof v := mul_nonneg h (sqrt_nonneg _)

/-- `v (1 - log v) ≤ 1` for `v > 0`. -/
lemma mul_ell_le_one {v : ℝ} (h : 0 < v) : v * ell v ≤ 1 := by
  have h1 := log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [log_inv] at h1
  have h2 : v * (-log v) ≤ v * (v⁻¹ - 1) := mul_le_mul_of_nonneg_left h1 h.le
  rw [mul_sub, mul_inv_cancel₀ h.ne'] at h2
  unfold ell
  linarith

/-- The profile function is at most `1` on `(0, 1)`. -/
lemma prof_le_one {v : ℝ} (h : v ∈ Ioo (0 : ℝ) 1) : prof v ≤ 1 := by
  refine le_trans ?_ (mul_ell_le_one h.1)
  refine mul_le_mul_of_nonneg_left ?_ h.1.le
  rw [sqrt_le_left (by linarith [one_lt_ell h])]
  nlinarith [one_lt_ell h]

/-- `v ≤ v √(1 - log v)` for `v ∈ (0, 1)`. -/
lemma le_prof {v : ℝ} (h : v ∈ Ioo (0 : ℝ) 1) : v ≤ prof v :=
  le_mul_of_one_le_right h.1.le (one_le_sqrt_ell h)

/-- The profile function is continuous on `ℝ`, where `log 0 = 0`, `log v = log |v|`, and `√x = 0`
for `x < 0`. -/
lemma continuous_prof : Continuous prof := by
  rw [continuous_iff_continuousAt]
  intro v
  rcases eq_or_ne v 0 with rfl | hv
  · have h0 : prof 0 = 0 := by simp [prof]
    rw [ContinuousAt, h0]
    have hs : Tendsto (fun v : ℝ => √|v|) (𝓝 0) (𝓝 0) := by
      have : Continuous fun v : ℝ => √|v| := by fun_prop
      simpa using this.tendsto 0
    refine squeeze_zero_norm' ?_ hs
    have hnear : ∀ᶠ v : ℝ in 𝓝 0, |v| < 1 := by
      have h1 : ContinuousAt (fun v : ℝ => |v|) 0 := continuous_abs.continuousAt
      exact h1.eventually_lt continuousAt_const (by simp)
    filter_upwards [hnear] with v hv1
    rcases eq_or_ne v 0 with rfl | hv0
    · simp [prof]
    have hp : 0 < |v| := abs_pos.mpr hv0
    have he : ell v = ell |v| := by rw [ell, ell, log_abs]
    rw [prof, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sqrt_nonneg _), he]
    have h1 := one_lt_ell ⟨hp, hv1⟩
    have h2 := mul_ell_le_one hp
    refine le_sqrt_of_sq_le ?_
    rw [mul_pow, sq_sqrt (by linarith)]
    nlinarith
  · have h1 : ContinuousAt ell v := continuousAt_const.sub (continuousAt_log hv)
    exact continuousAt_id.mul (continuous_sqrt.continuousAt.comp h1)

/-- For `v ∈ (0, 1)` and `0 ≤ r ≤ g`, the combination `-prof' v * g + prof'' v / 2 * r`, which
appears in the chain rule for the localization operator, is at least `-2 g / (v √(1 - log v))`. -/
lemma prof_deriv_bound {v g r : ℝ} (h : v ∈ Ioo (0 : ℝ) 1) (hg : 0 ≤ g) (hr0 : 0 ≤ r) (hr : r ≤ g) :
    -(2 * g / (v * √(ell v))) ≤ prof' v * (-g) + prof'' v / 2 * r := by
  have h1 := one_le_sqrt_ell h
  have hv := h.1
  set s := √(ell v) with hs
  have hs2 : s ^ 2 = ell v := sq_sqrt (by linarith [one_lt_ell h])
  have h3 : v * s ^ 2 ≤ 1 := by rw [hs2]; exact mul_ell_le_one hv
  have e1 : prof' v ≤ 1 / (v * s) := by
    unfold prof'
    rw [← hs]
    have : s ≤ 1 / (v * s) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have : 0 ≤ 1 / (2 * s) := by positivity
    linarith
  have e2 : -(3 / (4 * (v * s))) ≤ prof'' v := by
    unfold prof''
    rw [← hs]
    have h4 : 1 / (4 * v * s ^ 3) ≤ 1 / (4 * (v * s)) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : s ≤ s ^ 3 := le_self_pow₀ h1 (by norm_num)
      nlinarith
    have e : 3 / (4 * (v * s)) = 1 / (2 * v * s) + 1 / (4 * (v * s)) := by field_simp; ring
    rw [e]
    linarith
  have h5 : prof' v * g ≤ 1 / (v * s) * g := mul_le_mul_of_nonneg_right e1 hg
  have h6 : -(3 / (4 * (v * s))) * r ≤ prof'' v * r := mul_le_mul_of_nonneg_right e2 hr0
  have h7 : 3 / (4 * (v * s)) * r ≤ 3 / (4 * (v * s)) * g :=
    mul_le_mul_of_nonneg_left hr (by positivity)
  have e : 2 * g / (v * s) =
      1 / (v * s) * g + 3 / (4 * (v * s)) * g / 2 + 5 / (8 * (v * s)) * g := by
    field_simp
    ring
  have h8 : 0 ≤ 5 / (8 * (v * s)) * g := by positivity
  rw [e]
  linarith

/-! ### Correlation with affine functions -/

variable {n : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin n))} {t : ℝ} [IsProbabilityMeasure ν]
local notation "E" => EuclideanSpace ℝ (Fin n)

omit [IsProbabilityMeasure ν] in
/-- For `0 ≤ f ≤ 1` with positive integral `M`, `∫ f Z ≤ M log (K / M)` when `∫ exp Z ≤ K`. -/
private lemma integral_mul_le_entropy (hi : ∀ {f : E → ℝ}, Continuous f → Integrable f ν)
    {f Z : E → ℝ} (hf : Continuous f) (hZ : Continuous Z) (h1 : ∀ x, f x ≤ 1)
    (h0 : ∀ x, 0 ≤ f x) (hM : 0 < ∫ x, f x ∂ν) {K : ℝ} (hK : 0 < K)
    (hZK : (∫ x, exp (Z x) ∂ν) ≤ K) :
    (∫ x, f x * Z x ∂ν) ≤ (∫ x, f x ∂ν) * log (K / ∫ x, f x ∂ν) := by
  set M := ∫ x, f x ∂ν
  set s := log (K / M)
  have hes : exp (-s) * K = M := by
    rw [exp_neg, exp_log (div_pos hK hM)]
    field_simp
  have hle : (∫ x, f x * Z x ∂ν) ≤ ∫ x, (exp (-s) * exp (Z x) + (s - 1) * f x) ∂ν := by
    refine integral_mono (hi (by fun_prop)) (hi (by fun_prop)) fun x => ?_
    simp only
    rw [← exp_add]
    have h2 := add_one_le_exp (-s + Z x)
    have h3 := exp_pos (-s + Z x)
    nlinarith [h0 x, h1 x, mul_le_mul_of_nonneg_left h2 (h0 x)]
  rw [integral_add (hi (by fun_prop)) (hi (by fun_prop)), integral_const_mul,
    integral_const_mul] at hle
  have h4 := mul_le_mul_of_nonneg_left hZK (exp_pos (-s)).le
  rw [hes] at h4
  change _ ≤ _ + (s - 1) * M at hle
  linarith

variable {f : EuclideanSpace ℝ (Fin n) → ℝ}

/-- Reduction to the case where the integral of `f` is at most `1/2`. -/
private lemma corr_wlog (hi : ∀ {f : E → ℝ}, Continuous f → Integrable f ν)
    {B : ℝ → ℝ} (θ : E)
    (H : ∀ f : E → ℝ, Continuous f → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) → 0 < (∫ x, f x ∂ν) →
      (∫ x, f x ∂ν) ≤ 1 / 2 → ∀ θ' : E, ‖θ'‖ = ‖θ‖ →
      (∫ x, f x * (⟪θ', x⟫ - ∫ y, ⟪θ', y⟫ ∂ν) ∂ν) ≤ B ((∫ x, f x ∂ν) * (1 - ∫ x, f x ∂ν)))
    (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1)
    (hM0 : 0 < ∫ x, f x ∂ν) (hM1 : (∫ x, f x ∂ν) < 1) :
    (∫ x, f x * (⟪θ, x⟫ - ∫ y, ⟪θ, y⟫ ∂ν) ∂ν) ≤ B ((∫ x, f x ∂ν) * (1 - ∫ x, f x ∂ν)) := by
  rcases le_total (∫ x, f x ∂ν) (1 / 2) with hM | hM
  · exact H f hf h0 h1 hM0 hM θ rfl
  · have hint : (∫ x, (1 - f x) ∂ν) = 1 - ∫ x, f x ∂ν := by
      rw [integral_sub (integrable_const _) (hi hf), integral_const, probReal_univ, one_smul]
    have h := H (fun x => 1 - f x) (by fun_prop) (fun x => sub_nonneg.mpr (h1 x))
      (fun x => sub_le_self _ (h0 x)) (by rw [hint]; linarith) (by rw [hint]; linarith) (-θ)
      (norm_neg θ)
    rw [hint, sub_sub_cancel, mul_comm (1 - _)] at h
    refine le_trans (le_of_eq ?_) h
    simp only [inner_neg_left, integral_neg]
    have h2 : (∫ x, (⟪θ, x⟫ - ∫ y, ⟪θ, y⟫ ∂ν) ∂ν) = 0 := by
      rw [integral_sub (hi (by fun_prop)) (integrable_const _), integral_const, probReal_univ,
        one_smul, sub_self]
    have e : (fun x => (1 - f x) * (-⟪θ, x⟫ - -∫ y, ⟪θ, y⟫ ∂ν)) =
        fun x => f x * (⟪θ, x⟫ - ∫ y, ⟪θ, y⟫ ∂ν) - (⟪θ, x⟫ - ∫ y, ⟪θ, y⟫ ∂ν) := by
      funext x; ring
    rw [e, integral_sub (hi (by fun_prop)) (hi (by fun_prop)), h2, sub_zero]

private lemma half_mass_bounds {M : ℝ} (h0 : 0 < M) (h : M ≤ 1 / 2) :
    M * (1 - M) ∈ Ioo (0 : ℝ) 1 ∧ M ≤ 2 * (M * (1 - M)) ∧ -log M ≤ ell (M * (1 - M)) - 1 := by
  have hv : 0 < M * (1 - M) := mul_pos h0 (by linarith)
  refine ⟨⟨hv, by nlinarith⟩, by nlinarith, ?_⟩
  have := log_le_log hv (show M * (1 - M) ≤ M by nlinarith)
  unfold ell
  linarith

/-- **Correlation with affine functions, exponential case.** Let `ν` be a probability measure with
bounded support and covariance at most `a > 0` that satisfies the midpoint integral inequality with
parameter `0`. For a continuous `f` with values in `[0, 1]` and mean `M ∈ (0, 1)`, put
`v = M (1 - M)`. Then the correlation of `f` with a centred affine function of slope `θ` is at most
`32 √a v (1 - log v) ‖θ‖`. -/
theorem MidpointBound.integral_mul_inner_le (hν : MidpointBound ν 0)
    (hi : ∀ {f : E → ℝ}, Continuous f → Integrable f ν) {R : ℝ}
    (hs : ∀ᵐ x ∂ν, x ∈ Metric.closedBall 0 R) {a : ℝ} (ha : 0 < a)
    (hcov : ∀ θ : E, (∫ x, (⟪θ, x⟫ - ∫ y, ⟪θ, y⟫ ∂ν) ^ 2 ∂ν) ≤ a * ‖θ‖ ^ 2)
    (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1)
    (hM0 : 0 < ∫ x, f x ∂ν) (hM1 : (∫ x, f x ∂ν) < 1) (θ : E) :
    (∫ x, f x * (⟪θ, x⟫ - ∫ y, ⟪θ, y⟫ ∂ν) ∂ν) ≤
      32 * √a * ((∫ x, f x ∂ν) * (1 - ∫ x, f x ∂ν)) *
        ell ((∫ x, f x ∂ν) * (1 - ∫ x, f x ∂ν)) * ‖θ‖ := by
  refine corr_wlog hi (B := fun v => 32 * √a * v * ell v * ‖θ‖) θ ?_ hf h0 h1 hM0 hM1
  intro f hf h0 h1 hM0 hM θ' hθ
  rw [← hθ]
  set M := ∫ x, f x ∂ν with hMdef
  set m := ∫ y, ⟪θ', y⟫ ∂ν with hm
  obtain ⟨hv, hMv, hlog⟩ := half_mass_bounds hM0 hM
  rcases eq_or_ne θ' 0 with rfl | hθ0
  · simp [hm]
  have hsa : 0 < √a := sqrt_pos.mpr ha
  have hθp : 0 < ‖θ'‖ := norm_pos_iff.mpr hθ0
  set r := (√a * ‖θ'‖)⁻¹ with hr
  have hrp : 0 < r := by positivity
  have e (x : E) : ⟪r • θ', x⟫ - r * m = r * (⟪θ', x⟫ - m) := by
    rw [real_inner_smul_left]
    ring
  have hX := hν.integral_exp_abs_inner_le hi hs (r • θ') (r * m) (by
    simp_rw [e, mul_pow]
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (hcov θ') (sq_nonneg r)).trans_eq ?_
    rw [hr, inv_pow, mul_pow, sq_sqrt ha.le, inv_mul_cancel₀ (by positivity)])
  have hZ : (∫ x, exp (r / 16 * (⟪θ', x⟫ - m)) ∂ν) ≤ 2 := by
    refine le_trans (integral_mono (hi (by fun_prop)) (hi (by fun_prop)) fun x => ?_) hX
    simp only [exp_le_exp]
    rw [e]
    have := le_abs_self (r * (⟪θ', x⟫ - m))
    linarith
  have h := integral_mul_le_entropy hi (Z := fun x => r / 16 * (⟪θ', x⟫ - m)) hf (by fun_prop) h1 h0
    hM0 two_pos hZ
  rw [log_div two_ne_zero hM0.ne'] at h
  have e2 : (∫ x, f x * (r / 16 * (⟪θ', x⟫ - m)) ∂ν) = r / 16 * ∫ x, f x * (⟪θ', x⟫ - m) ∂ν := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only; ring)
  rw [e2] at h
  have h2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)]
  have h2' : 0 < log 2 := log_pos one_lt_two
  have hl := one_lt_ell hv
  set v := M * (1 - M)
  have h3 : M * (log 2 - log M) ≤ 2 * v * ell v :=
    mul_le_mul hMv (by linarith) (by linarith [log_nonpos hM0.le (by linarith)])
      (by linarith [hv.1])
  have h4 := h.trans h3
  have h5 : (∫ x, f x * (⟪θ', x⟫ - m) ∂ν) =
      (r / 16)⁻¹ * (r / 16 * ∫ x, f x * (⟪θ', x⟫ - m) ∂ν) := by
    rw [inv_mul_cancel_left₀ (by positivity)]
  rw [h5]
  refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_
  rw [hr]
  field_simp
  ring

/-- **Correlation with affine functions, Gaussian case.** Let `ν` be a probability measure for which
all continuous functions are integrable and that satisfies the midpoint integral inequality with
parameter `t > 0`. For a continuous `f` with values in `[0, 1]` and mean `M ∈ (0, 1)`, put
`v = M (1 - M)`. Then the correlation of `f` with a centred affine function of slope `θ` is at most
`4 v √(1 - log v) ‖θ‖ / √t`. -/
theorem MidpointBound.integral_mul_inner_le_of_pos (hν : MidpointBound ν t) (ht : 0 < t)
    (hi : ∀ {f : E → ℝ}, Continuous f → Integrable f ν)
    (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1)
    (hM0 : 0 < ∫ x, f x ∂ν) (hM1 : (∫ x, f x ∂ν) < 1) (θ : E) :
    (∫ x, f x * (⟪θ, x⟫ - ∫ y, ⟪θ, y⟫ ∂ν) ∂ν) ≤
      4 / √t * prof ((∫ x, f x ∂ν) * (1 - ∫ x, f x ∂ν)) * ‖θ‖ := by
  refine corr_wlog hi (B := fun v => 4 / √t * prof v * ‖θ‖) θ ?_ hf h0 h1 hM0 hM1
  intro f hf h0 h1 hM0 hM θ' hθ
  rw [← hθ]
  set M := ∫ x, f x ∂ν with hMdef
  set m := ∫ y, ⟪θ', y⟫ ∂ν with hm
  obtain ⟨hv, hMv, hlog⟩ := half_mass_bounds hM0 hM
  rcases eq_or_ne θ' 0 with rfl | hθ0
  · simp [hm]
  have hst : 0 < √t := sqrt_pos.mpr ht
  have hθp : 0 < ‖θ'‖ := norm_pos_iff.mpr hθ0
  have hl := one_lt_ell hv
  set v := M * (1 - M)
  have hs1 := one_le_sqrt_ell hv
  set s := √(ell v) with hsdef
  have hs2 : s ^ 2 = ell v := sq_sqrt (by linarith)
  set r := √t * s / ‖θ'‖ with hr
  have hrp : 0 < r := by positivity
  have hX := hν.integral_exp_inner_le ht hi (r • θ')
  have hK : ‖r • θ'‖ ^ 2 / t = s ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrp, hr, div_mul_cancel₀ _ hθp.ne', mul_pow,
      sq_sqrt ht.le]
    field_simp
  have e : (fun x => exp (⟪r • θ', x⟫ - ∫ y, ⟪r • θ', y⟫ ∂ν)) =
      fun x => exp (r * (⟪θ', x⟫ - m)) := by
    funext x
    simp_rw [real_inner_smul_left]
    rw [integral_const_mul, ← hm, mul_sub]
  rw [hK, e] at hX
  have h := integral_mul_le_entropy hi (Z := fun x => r * (⟪θ', x⟫ - m)) hf (by fun_prop) h1 h0
    hM0 (exp_pos _) hX
  rw [log_div (exp_pos _).ne' hM0.ne', log_exp] at h
  have e2 : (∫ x, f x * (r * (⟪θ', x⟫ - m)) ∂ν) = r * ∫ x, f x * (⟪θ', x⟫ - m) ∂ν := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only; ring)
  rw [e2] at h
  have h3 : M * (s ^ 2 - log M) ≤ 2 * v * (2 * s ^ 2) :=
    mul_le_mul hMv (by linarith) (by nlinarith [log_nonpos hM0.le (by linarith)])
      (by linarith [hv.1])
  have h4 := h.trans h3
  have h5 : (∫ x, f x * (⟪θ', x⟫ - m) ∂ν) = r⁻¹ * (r * ∫ x, f x * (⟪θ', x⟫ - m) ∂ν) := by
    rw [inv_mul_cancel_left₀ hrp.ne']
  rw [h5]
  refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_
  unfold prof
  rw [← hsdef, hr]
  field_simp
  ring

end MathlibExt.Probability.ThinShell
