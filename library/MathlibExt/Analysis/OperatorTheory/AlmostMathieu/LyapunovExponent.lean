/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.OperatorTheory.AlmostMathieu.WeylFunction
public import MathlibExt.Analysis.OperatorTheory.AlmostMathieu.HolomorphicParameter

/-!
# The Lyapunov exponent in the upper half-plane

For a continuous `1`-periodic potential `v` the Lyapunov exponent at an energy `z` in the upper
half-plane is `lyap v α z = -∫ log ‖m x z‖ dx`, where `m` is the Weyl function. It is the negative
of the real part of the holomorphic function `logMean v α z = ∫ log (m x z) dx`, whose derivative
is the mean of the diagonal Green function.
-/

@[expose] public section

open Filter Topology Complex Set MeasureTheory

namespace MathlibExt.Analysis.OperatorTheory.AlmostMathieu

/-- Let `f` be a `1`-periodic function on `ℝ` with values in a real normed space. The integral of
`x ↦ f (x + a)` over `[0, 1]` is the same for all real `a`: it is that of `f`. -/
theorem intervalIntegral_add_right_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hf : Function.Periodic f 1) (a : ℝ) :
    ∫ x in (0 : ℝ)..1, f (x + a) = ∫ x in (0 : ℝ)..1, f x := by
  rw [intervalIntegral.integral_comp_add_right]
  have h := hf.intervalIntegral_add_eq (0 + a) 0
  rw [zero_add 1] at h
  rw [← h]
  congr 1
  ring

/- Invariance under reflection of the integral over a period. -/
private theorem intervalIntegral_neg_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hf : Function.Periodic f 1) :
    ∫ x in (0 : ℝ)..1, f (-x) = ∫ x in (0 : ℝ)..1, f x := by
  rw [intervalIntegral.integral_comp_neg]
  have h := hf.intervalIntegral_add_eq (-1) 0
  rw [zero_add 1, neg_add_cancel] at h
  rw [← h, neg_zero]

/-- The function `v x - z - M' x z`, where `M'` is the Weyl function for the frequency `-α`. It
satisfies the same recursion as the Weyl function for the frequency `α`. -/
noncomputable def weylStar (v : ℝ → ℝ) (α x : ℝ) (z : ℂ) : ℂ := v x - z - weylM v (-α) x z

/-- The diagonal Green function of the whole-line operator with potential `n ↦ v (x + n α)`, given
by the two Weyl functions as `1 / (weylStar v α x z - weylM v α x z)`. -/
noncomputable def greenG (v : ℝ → ℝ) (α x : ℝ) (z : ℂ) : ℂ :=
  1 / (weylStar v α x z - weylM v α x z)

/-- The Lyapunov exponent `-∫₀¹ log ‖weylM v α x z‖ dx` at the energy `z`. -/
noncomputable def lyap (v : ℝ → ℝ) (α : ℝ) (z : ℂ) : ℝ :=
  -∫ x in (0 : ℝ)..1, Real.log ‖weylM v α x z‖

/-- The mean `∫₀¹ log (weylM v α x z) dx` of the principal logarithm of the Weyl function. -/
noncomputable def logMean (v : ℝ → ℝ) (α : ℝ) (z : ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..1, Complex.log (weylM v α x z)

section

variable {v : ℝ → ℝ} {B : ℝ}

/-- If `v` is continuous and bounded and `Im z > 0`, then the Weyl function at the energy `z` is
continuous in the phase. -/
theorem continuous_weylM_left (hv : Continuous v) (hB : ∀ x, |v x| ≤ B) (α : ℝ) {z : ℂ}
    (hz : 0 < z.im) : Continuous fun x ↦ weylM v α x z :=
  (continuousOn_weylM hv hB).comp_continuous
    (f := fun x : ℝ ↦ ((α, x, z) : ℝ × ℝ × ℂ)) (by fun_prop) fun _ ↦ hz

/-- If `v` is continuous and bounded, then the Weyl function is jointly continuous in the phase in
`ℝ` and the energy in the upper half-plane. -/
theorem continuousOn_weylM_prod (hv : Continuous v) (hB : ∀ x, |v x| ≤ B) (α : ℝ) :
    ContinuousOn (fun p : ℝ × ℂ ↦ weylM v α p.1 p.2) (univ ×ˢ {z | 0 < z.im}) :=
  (continuousOn_weylM hv hB).comp
    (f := fun p : ℝ × ℂ ↦ ((α, p.1, p.2) : ℝ × ℝ × ℂ)) (by fun_prop) fun _ hp ↦ hp.2

/-- If `v` is `1`-periodic, then the Weyl function is `1`-periodic in the phase. -/
theorem periodic_weylM (hp : Function.Periodic v 1) (α : ℝ) (z : ℂ) :
    Function.Periodic (fun x ↦ weylM v α x z) 1 := fun x ↦ weylM_add_one hp α x z

/-- The upper half-plane is an open subset of `ℂ`. -/
theorem isOpen_upper : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im

/-- Let `v` be bounded and let `Im z > 0`. Then `weylStar` satisfies the Riccati recursion of the
Weyl function: `weylStar v α x z * (z - v (x + α) + weylStar v α (x + α) z) = -1`. -/
theorem weylStar_mul_eq (hB : ∀ x, |v x| ≤ B) (α x : ℝ) {z : ℂ} (hz : 0 < z.im) :
    weylStar v α x z * (z - v (x + α) + weylStar v α (x + α) z) = -1 := by
  have h := weylM_mul_eq hB (-α) (x + α) hz
  rw [show x + α + -α = x by ring] at h
  unfold weylStar
  linear_combination h

/-- If `v` is bounded and `Im z > 0`, then `weylStar v α x z` has negative imaginary part. -/
theorem weylStar_im_neg (hB : ∀ x, |v x| ≤ B) (α x : ℝ) {z : ℂ} (hz : 0 < z.im) :
    (weylStar v α x z).im < 0 := by
  have h := weylM_im_pos hB (-α) x hz
  simp only [weylStar, Complex.sub_im, Complex.ofReal_im]
  linarith

private theorem weylStar_sub_weylM_im (hB : ∀ x, |v x| ≤ B) (α x : ℝ) {z : ℂ} (hz : 0 < z.im) :
    (weylStar v α x z - weylM v α x z).im < 0 := by
  rw [Complex.sub_im]
  linarith [weylStar_im_neg hB α x hz, weylM_im_pos hB α x hz]

/-- If `v` is bounded and `Im z > 0`, then `weylStar v α x z` and `weylM v α x z` are different. -/
theorem weylStar_sub_weylM_ne_zero (hB : ∀ x, |v x| ≤ B) (α x : ℝ) {z : ℂ} (hz : 0 < z.im) :
    weylStar v α x z - weylM v α x z ≠ 0 := by
  intro h
  have := weylStar_sub_weylM_im hB α x hz
  rw [h] at this
  simp at this

/-- If `v` is continuous and bounded, then `weylStar` is jointly continuous in the phase in `ℝ` and
the energy in the upper half-plane. -/
theorem continuousOn_weylStar_prod (hv : Continuous v) (hB : ∀ x, |v x| ≤ B) (α : ℝ) :
    ContinuousOn (fun p : ℝ × ℂ ↦ weylStar v α p.1 p.2) (univ ×ˢ {z | 0 < z.im}) := by
  unfold weylStar
  refine ContinuousOn.sub ?_ (continuousOn_weylM_prod hv hB (-α))
  exact Continuous.continuousOn (by fun_prop)

/-- If `v` is continuous and bounded, then the diagonal Green function is jointly continuous in the
phase in `ℝ` and the energy in the upper half-plane. -/
theorem continuousOn_greenG_prod (hv : Continuous v) (hB : ∀ x, |v x| ≤ B) (α : ℝ) :
    ContinuousOn (fun p : ℝ × ℂ ↦ greenG v α p.1 p.2) (univ ×ˢ {z | 0 < z.im}) :=
  continuousOn_const.div
    ((continuousOn_weylStar_prod hv hB α).sub (continuousOn_weylM_prod hv hB α))
    fun p hp ↦ weylStar_sub_weylM_ne_zero hB α p.1 hp.2

/-- If `v` is `1`-periodic, then the diagonal Green function is `1`-periodic in the phase. -/
theorem periodic_greenG (hp : Function.Periodic v 1) (α : ℝ) (z : ℂ) :
    Function.Periodic (fun x ↦ greenG v α x z) 1 := by
  intro x
  simp only [greenG, weylStar, weylM_add_one hp, hp x]

/-- Let `f : ℝ → ℂ → F`, with values in a topological space, be jointly continuous on `ℝ × U`. For
every `z ∈ U` the function `x ↦ f x z` is continuous. -/
theorem continuous_of_continuousOn_prod {F : Type*} [TopologicalSpace F] {f : ℝ → ℂ → F}
    {U : Set ℂ} (h : ContinuousOn (fun p : ℝ × ℂ ↦ f p.1 p.2) (univ ×ˢ U)) {z : ℂ} (hz : z ∈ U) :
    Continuous fun x ↦ f x z :=
  h.comp_continuous (f := fun x : ℝ ↦ ((x, z) : ℝ × ℂ)) (by fun_prop) fun _ ↦ ⟨mem_univ _, hz⟩

/-- If `v` is bounded and `Im z > 0`, then the diagonal Green function has positive imaginary
part. -/
theorem greenG_im_pos (hB : ∀ x, |v x| ≤ B) (α x : ℝ) {z : ℂ} (hz : 0 < z.im) :
    0 < (greenG v α x z).im := by
  have h1 := weylStar_sub_weylM_im hB α x hz
  have h2 := weylStar_sub_weylM_ne_zero hB α x hz
  rw [greenG, one_div, Complex.inv_im]
  exact div_pos (by linarith) (Complex.normSq_pos.mpr h2)

/-- Let `v` be continuous, `1`-periodic and bounded and let `Im z > 0`. Twice the Lyapunov exponent
at `z` is `∫₀¹ log (1 + Im z / Im (weylM v α x z)) dx`. -/
theorem two_mul_lyap (hv : Continuous v) (hp : Function.Periodic v 1) (hB : ∀ x, |v x| ≤ B)
    (α : ℝ) {z : ℂ} (hz : 0 < z.im) :
    2 * lyap v α z = ∫ x in (0 : ℝ)..1, Real.log (1 + z.im / (weylM v α x z).im) := by
  have hc := continuous_weylM_left hv hB α hz
  have him : ∀ x, 0 < (weylM v α x z).im := fun x ↦ weylM_im_pos hB α x hz
  have hne : ∀ x, weylM v α x z ≠ 0 := fun x ↦ weylM_ne_zero hB α x hz
  have hc1 : Continuous fun x ↦ Real.log (weylM v α x z).im :=
    (Complex.continuous_im.comp hc).log fun x ↦ (him x).ne'
  have hc2 : Continuous fun x ↦ Real.log ‖weylM v α x z‖ :=
    hc.norm.log fun x ↦ (norm_pos_iff.mpr (hne x)).ne'
  have hc3 : Continuous fun x ↦ Real.log (1 + z.im / (weylM v α x z).im) := by
    refine Continuous.log ?_ fun x ↦ ?_
    · exact continuous_const.add (continuous_const.div (Complex.continuous_im.comp hc)
        fun x ↦ (him x).ne')
    · have := div_pos hz (him x)
      positivity
  have hpt : ∀ x, Real.log (weylM v α x z).im = Real.log (weylM v α (x + α) z).im +
      Real.log (1 + z.im / (weylM v α (x + α) z).im) + 2 * Real.log ‖weylM v α x z‖ := by
    intro x
    have h1 := im_eq_of_mul_eq (weylM_mul_eq hB α x hz)
    have h2 : (z - (v (x + α) : ℂ)).im = z.im := by simp
    have h3 := him (x + α)
    rw [h1, h2, Real.log_mul (by positivity) (by simpa using hne x), Real.log_pow,
      ← Real.log_mul h3.ne' (by positivity)]
    congr 2
    field_simp
    ring
  have hint : ∫ x in (0 : ℝ)..1, Real.log (weylM v α x z).im =
      (∫ x in (0 : ℝ)..1, Real.log (weylM v α (x + α) z).im) +
      (∫ x in (0 : ℝ)..1, Real.log (1 + z.im / (weylM v α (x + α) z).im)) +
      2 * ∫ x in (0 : ℝ)..1, Real.log ‖weylM v α x z‖ := by
    have hsh : Continuous fun x : ℝ ↦ x + α := by fun_prop
    have i1 : IntervalIntegrable (fun x ↦ Real.log (weylM v α (x + α) z).im) volume 0 1 :=
      (hc1.comp hsh).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun x ↦ Real.log (1 + z.im / (weylM v α (x + α) z).im))
        volume 0 1 := (hc3.comp hsh).intervalIntegrable _ _
    have i3 : IntervalIntegrable (fun x ↦ 2 * Real.log ‖weylM v α x z‖) volume 0 1 :=
      (hc2.const_mul 2).intervalIntegrable _ _
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add i1 i2,
      ← intervalIntegral.integral_add (i1.add i2) i3]
    exact intervalIntegral.integral_congr fun x _ ↦ hpt x
  have hper := periodic_weylM hp α z
  have e1 := intervalIntegral_add_right_eq
    (f := fun x ↦ Real.log (weylM v α x z).im) (fun x ↦ by simp only [weylM_add_one hp]) α
  have e2 := intervalIntegral_add_right_eq
    (f := fun x ↦ Real.log (1 + z.im / (weylM v α x z).im))
    (fun x ↦ by simp only [weylM_add_one hp]) α
  rw [e1, e2] at hint
  unfold lyap
  linarith

/-- If `v` is continuous, `1`-periodic and bounded and `Im z > 0`, then the Lyapunov exponent at `z`
is nonnegative. -/
theorem lyap_nonneg (hv : Continuous v) (hp : Function.Periodic v 1) (hB : ∀ x, |v x| ≤ B)
    (α : ℝ) {z : ℂ} (hz : 0 < z.im) : 0 ≤ lyap v α z := by
  have h := two_mul_lyap hv hp hB α hz
  have h1 : 0 ≤ ∫ x in (0 : ℝ)..1, Real.log (1 + z.im / (weylM v α x z).im) := by
    refine intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ Real.log_nonneg ?_
    have := div_pos hz (weylM_im_pos hB α x hz)
    linarith
  linarith

/-- If `v` is `1`-periodic and even, then the Lyapunov exponents for the frequencies `-α` and `α`
agree at every energy. -/
theorem lyap_neg (hp : Function.Periodic v 1) (he : ∀ x, v (-x) = v x) (α : ℝ) (z : ℂ) :
    lyap v (-α) z = lyap v α z := by
  unfold lyap
  congr 1
  have h1 : ∀ x, weylM v (-α) x z = weylM v α (-x) z := by
    intro x
    have := weylM_neg_neg he α (-x) z
    rwa [neg_neg] at this
  simp only [h1]
  exact intervalIntegral_neg_eq (f := fun x ↦ Real.log ‖weylM v α x z‖)
    fun x ↦ by simp only [weylM_add_one hp]

end

/-- Let `a, b, as, bs, a', b', z, V` be complex numbers with `a * (z - V + b) = -1`,
`as * (z - V + bs) = -1`, `a' = a ^ 2 * (1 + b')` and `bs ≠ b`. Then
`a' / a = 1 / (bs - b) + b' / (bs - b) - a' / (as - a)`. -/
theorem riccati_log_deriv {a b a' b' as bs z V : ℂ} (h : a * (z - V + b) = -1)
    (hs : as * (z - V + bs) = -1) (hd : a' = a ^ 2 * (1 + b')) (hne : bs - b ≠ 0) :
    a' / a = 1 / (bs - b) + b' * (1 / (bs - b)) - a' * (1 / (as - a)) := by
  have ha : a ≠ 0 := by rintro rfl; norm_num at h
  have has : as ≠ 0 := by rintro rfl; norm_num at hs
  have h1 : as - a = a * as * (bs - b) := by linear_combination as * h - a * hs
  have h2 : a ^ 2 * (1 + b') / a = a * (1 + b') := by field_simp
  have h3 : (1 + b') * (1 / (bs - b)) - a ^ 2 * (1 + b') * (1 / (a * as * (bs - b))) =
      (1 + b') * ((as - a) / (as * (bs - b))) := by
    field_simp
  have h4 : (as - a) / (as * (bs - b)) = a := by
    rw [h1]
    field_simp
  rw [h1, hd, h2]
  rw [h4] at h3
  linear_combination -h3

section

variable {v : ℝ → ℝ} {B : ℝ}

/-- Let `v` be bounded and let `Im z > 0`. The derivative `m'` of the Weyl function `m` in the
energy satisfies `m' x z = (m x z) ^ 2 * (1 + m' (x + α) z)`. -/
theorem deriv_weylM_eq (hB : ∀ x, |v x| ≤ B) (α x : ℝ) {z : ℂ} (hz : 0 < z.im) :
    deriv (weylM v α x) z = weylM v α x z ^ 2 * (1 + deriv (weylM v α (x + α)) z) := by
  have hd : ∀ y, HasDerivAt (weylM v α y) (deriv (weylM v α y) z) z := fun y ↦
    ((differentiableOn_weylM hB α y).differentiableAt (isOpen_upper.mem_nhds hz)).hasDerivAt
  have h1 : HasDerivAt (fun w ↦ weylM v α x w * (w - v (x + α) + weylM v α (x + α) w))
      (deriv (weylM v α x) z * (z - v (x + α) + weylM v α (x + α) z) +
        weylM v α x z * (1 + deriv (weylM v α (x + α)) z)) z :=
    (hd x).mul (((hasDerivAt_id z).sub_const _).add (hd (x + α)))
  have h2 : HasDerivAt (fun w ↦ weylM v α x w * (w - v (x + α) + weylM v α (x + α) w)) 0 z := by
    refine (hasDerivAt_const z (-1 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_upper.mem_nhds hz] with w hw
    exact weylM_mul_eq hB α x hw
  have h3 := h1.unique h2
  have h4 := weylM_mul_eq hB α x hz
  linear_combination (-weylM v α x z) * h3 + deriv (weylM v α x) z * h4

/-- If `v` is bounded and `Im z > 0`, then the value of the Weyl function at `z` lies in
`Complex.slitPlane`. -/
theorem weylM_mem_slitPlane (hB : ∀ x, |v x| ≤ B) (α x : ℝ) {z : ℂ} (hz : 0 < z.im) :
    weylM v α x z ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  exact Or.inr (weylM_im_pos hB α x hz).ne'

/-- Let `v` be continuous, `1`-periodic and bounded. At every `z` in the upper half-plane the mean
logarithm of the Weyl function has the complex derivative `∫₀¹ G x z dx`, where `G` is the diagonal
Green function. -/
theorem hasDerivAt_logMean (hv : Continuous v) (hp : Function.Periodic v 1)
    (hB : ∀ x, |v x| ≤ B) (α : ℝ) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (logMean v α) (∫ x in (0 : ℝ)..1, greenG v α x z) z := by
  have hcM := continuousOn_weylM_prod hv hB α
  have hF : ContinuousOn (fun p : ℝ × ℂ ↦ Complex.log (weylM v α p.1 p.2))
      (univ ×ˢ {z | 0 < z.im}) :=
    hcM.clog fun p hp' ↦ weylM_mem_slitPlane hB α p.1 hp'.2
  have hd : ∀ x, DifferentiableOn ℂ (fun w ↦ Complex.log (weylM v α x w)) {z | 0 < z.im} :=
    fun x ↦ (differentiableOn_weylM hB α x).clog fun w hw ↦ weylM_mem_slitPlane hB α x hw
  have h := hasDerivAt_intervalIntegral_param isOpen_upper hF hd 0 1 hz
  have hda : ∀ x, HasDerivAt (weylM v α x) (deriv (weylM v α x) z) z := fun x ↦
    ((differentiableOn_weylM hB α x).differentiableAt (isOpen_upper.mem_nhds hz)).hasDerivAt
  have hderiv : ∀ x, deriv (fun w ↦ Complex.log (weylM v α x w)) z =
      deriv (weylM v α x) z / weylM v α x z := fun x ↦
    ((hda x).clog (weylM_mem_slitPlane hB α x hz)).deriv
  have hcd : ContinuousOn (fun p : ℝ × ℂ ↦ deriv (weylM v α p.1) p.2) (univ ×ˢ {z | 0 < z.im}) :=
    continuousOn_deriv_param isOpen_upper hcM (differentiableOn_weylM hB α)
  have hc1 : Continuous fun x ↦ deriv (weylM v α x) z := continuous_of_continuousOn_prod hcd hz
  have hc2 : Continuous fun x ↦ weylM v α x z := continuous_weylM_left hv hB α hz
  have hc3 : Continuous fun x ↦ greenG v α x z :=
    continuous_of_continuousOn_prod (continuousOn_greenG_prod hv hB α) hz
  have hne : ∀ x, weylM v α x z ≠ 0 := fun x ↦ weylM_ne_zero hB α x hz
  have hpd : ∀ x, deriv (weylM v α (x + 1)) z = deriv (weylM v α x) z := by
    intro x
    congr 1
    funext w
    exact weylM_add_one hp α x w
  suffices hs : ∫ x in (0 : ℝ)..1, greenG v α x z =
      ∫ x in (0 : ℝ)..1, deriv (fun w ↦ Complex.log (weylM v α x w)) z by
    rw [hs]
    exact h
  rw [intervalIntegral.integral_congr (fun x _ ↦ hderiv x)]
  have e1 := intervalIntegral_add_right_eq
    (f := fun x ↦ deriv (weylM v α x) z / weylM v α x z)
    (fun x ↦ by simp only [weylM_add_one hp, hpd]) (-α)
  have e2 := intervalIntegral_add_right_eq
    (f := fun x ↦ deriv (weylM v α x) z * greenG v α x z)
    (fun x ↦ by simp only [periodic_greenG hp α z x, hpd]) (-α)
  rw [← e1]
  have hpt : ∀ x, deriv (weylM v α (x + -α)) z / weylM v α (x + -α) z =
      greenG v α x z + deriv (weylM v α x) z * greenG v α x z -
        deriv (weylM v α (x + -α)) z * greenG v α (x + -α) z := by
    intro x
    have r1 := weylM_mul_eq hB α (x + -α) hz
    have r2 := weylStar_mul_eq hB α (x + -α) hz
    have r3 := deriv_weylM_eq hB α (x + -α) hz
    rw [neg_add_cancel_right] at r1 r2 r3
    exact riccati_log_deriv r1 r2 r3 (weylStar_sub_weylM_ne_zero hB α x hz)
  have hsh : Continuous fun x : ℝ ↦ x + -α := by fun_prop
  have i1 : IntervalIntegrable (fun x ↦ greenG v α x z) volume 0 1 := hc3.intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x ↦ deriv (weylM v α x) z * greenG v α x z) volume 0 1 :=
    (hc1.mul hc3).intervalIntegrable _ _
  have i3 : IntervalIntegrable
      (fun x ↦ deriv (weylM v α (x + -α)) z * greenG v α (x + -α) z) volume 0 1 :=
    ((hc1.mul hc3).comp hsh).intervalIntegrable _ _
  calc ∫ x in (0 : ℝ)..1, greenG v α x z
      = (∫ x in (0 : ℝ)..1, greenG v α x z) +
        (∫ x in (0 : ℝ)..1, deriv (weylM v α x) z * greenG v α x z) -
        ∫ x in (0 : ℝ)..1, deriv (weylM v α (x + -α)) z * greenG v α (x + -α) z := by
        rw [e2]; ring
    _ = ∫ x in (0 : ℝ)..1, deriv (weylM v α (x + -α)) z / weylM v α (x + -α) z := by
        rw [← intervalIntegral.integral_add i1 i2, ← intervalIntegral.integral_sub (i1.add i2) i3]
        exact (intervalIntegral.integral_congr fun x _ ↦ hpt x).symm

/-- If `v` is continuous and bounded and `Im z > 0`, then the real part of `logMean v α z` is minus
the Lyapunov exponent at `z`. -/
theorem logMean_re (hv : Continuous v) (hB : ∀ x, |v x| ≤ B) (α : ℝ) {z : ℂ} (hz : 0 < z.im) :
    (logMean v α z).re = -lyap v α z := by
  have hc : Continuous fun x ↦ Complex.log (weylM v α x z) :=
    (continuous_weylM_left hv hB α hz).clog fun x ↦ weylM_mem_slitPlane hB α x hz
  have h := Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 1)
  simp only [Complex.reCLM_apply, Complex.log_re] at h
  rw [logMean, ← h, lyap, neg_neg]

end

end MathlibExt.Analysis.OperatorTheory.AlmostMathieu
