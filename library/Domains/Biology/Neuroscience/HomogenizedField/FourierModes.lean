/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.HomogenizedField.MeanKernelEstimate
public import Domains.Biology.Dynamics.PlanarStability
public import Mathlib.Analysis.Fourier.FourierTransform
public import MathlibExt.Analysis.ODE.LocalExponentialStability
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import MathlibExt.ControlTheory.Signals.FourierConventions
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Fourier-mode stability matrices of the homogenized two-population field

Linearize the homogenized two-population field of
`Domains.Biology.Neuroscience.HomogenizedField.MeanKernelEstimate` at a spatially constant state
and decompose the linearization into plane waves `e^{2πi(κx + ny)}`, with macroscopic wave number
`κ` and microscopic mode `n`. Each plane wave is mapped to a multiple of itself by a `2 × 2`
matrix `Aₙ(κ)`, built from the Fourier coefficients in the microscopic variable of the transformed
kernel slices, `ω̂⁽ⁿ⁾(κ) = ∫_𝕋 Φ̃(κ σ(y)) e^{-2πiny} dy`.

## Main results

* `Circuit.hasFDerivAt_field`: if each firing rate has derivative `P' q` at `v₀`, the field is
  Fréchet differentiable in the sup norm at the constant state `(v₀, v₀)`, with derivative
  `Circuit.linearization`, the firing slopes times double convolution.
* `Circuit.linearization_planeWave_modeMatrix`: the mode decomposition `L (e v) = e (Aₙ(κ) v)`.
* `Circuit.modeMatrix_zero`: `A₀(κ)` is the stability matrix of the translation-invariant field
  with the phase-averaged kernels. `Circuit.modeMatrix_zero_zero`,
  `Circuit.hasFDerivAt_clampedField` and `Circuit.modeMatrix_wave_zero`: at zero wave number
  `A₀(0)` is the Jacobian of the space-clamped system and `Aₙ(0) = diag(-1, -1/τ)` for `n ≠ 0`.
* `Projection.im_mode`, `Projection.mode_neg` and `Projection.mode_neg_wave`: for symmetric
  projections (even line density and even footprint) the coefficients are real and even in `n`
  and in `κ`, so `Aₙ(κ)` is the real matrix `Circuit.modeMatrixRe`, whose trace `φₙ` and
  determinant `ψₙ` give its eigenvalues (`Circuit.mem_spectrum_modeMatrix_iff`).
* `Circuit.not_isLinearlyStable_of_not_mem_quadrant`: for symmetric projections, if some point
  `(φₙ(κ²), ψₙ(κ²))` lies outside the open quadrant `φ < 0 < ψ`, the constant state is not
  linearly stable (`Circuit.IsLinearlyStable`: local exponential stability of the origin for the
  linearized flow on `BC × BC`).
* `Projection.continuous_mode`, `Projection.exists_norm_mode_le` and
  `Circuit.exists_forall_mem_quadrant`: continuity, decay as `|κ| → ∞` uniformly in `n`, and, for
  symmetric projections, a bounded gain band.
* `Circuit.modeMatrix_of_scale_eq` and `Projection.exists_forall_norm_mode_sub_le`: the
  translation-invariant limit and continuous dependence on the footprint (weak modulation).

## Conventions

The populations are `false` (excitatory) and `true` (inhibitory); matrix rows and columns `0` and
`1` follow the same order. A firing law's rate already contains its threshold, so the source's
slope `P'_q(v₀ - θ_q)` is the derivative at `v₀` of `(N.firing q).rate`, passed as `P' q`. The
source assumes an even line density; real coefficients also need an even footprint, which the
source does not assume.

## References

* K. Kolodina, J. Wyller, A. Oleynik, M. P. Sørensen, *Pattern formation in a 2-population
  homogenized neuronal network model*, Journal of Mathematical Neuroscience 11 (2021), article 9
  (Sections 1, 2 and 4, Appendix B). <https://doi.org/10.1186/s13408-021-00107-1>
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped BoundedContinuousFunction FourierTransform ComplexConjugate Matrix

namespace Domains.Biology.Neuroscience.HomogenizedField

private local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨by rw [AddCircle.measure_univ, ENNReal.ofReal_one]⟩

/-! ### Fourier data of a projection -/

/-- Fourier transform $\tilde\Phi(\xi) = \int_{\mathbb R} \Phi(x)\, e^{-2\pi i x \xi}\, dx$ of the
line density $\Phi$ of a projection.

Source: K. Kolodina, J. Wyller, A. Oleynik, M. P. Sørensen, *Pattern formation in a
2-population homogenized neuronal network model*, Journal of Mathematical Neuroscience 11
(2021), article 9 (Section 4, (34)).
<https://doi.org/10.1186/s13408-021-00107-1> -/
def Projection.shapeTransform (k : Projection) (ξ : ℝ) : ℂ :=
  𝓕 (fun x : ℝ => (k.shape x : ℂ)) ξ

/-- The transform $\tilde\Phi(\xi)$ of the line density is the Fourier transform `𝓕` of $\Phi$,
taken as a complex-valued function on $\mathbb R$, evaluated at $\xi$. -/
theorem Projection.shapeTransform_def (k : Projection) (ξ : ℝ) :
    k.shapeTransform ξ = 𝓕 (fun x : ℝ => (k.shape x : ℂ)) ξ := by
  rw [Projection.shapeTransform]

/-- Fourier transform in the macroscopic variable of the slice of the scaled kernel at phase
$y$: $\tilde\omega(\kappa, y) = \int_{\mathbb R} \omega(x, y)\, e^{-2\pi i x \kappa}\, dx$.

Source: K. Kolodina, J. Wyller, A. Oleynik, M. P. Sørensen, *Pattern formation in a
2-population homogenized neuronal network model*, Journal of Mathematical Neuroscience 11
(2021), article 9 (Section 4, (33)).
<https://doi.org/10.1186/s13408-021-00107-1> -/
def Projection.sliceTransform (k : Projection) (κ : ℝ) (y : UnitAddCircle) : ℂ :=
  𝓕 (fun x : ℝ => (k.kernel (x, y) : ℂ)) κ

/-- The slice transform $\tilde\omega(\kappa, y)$ is the Fourier transform `𝓕` of the kernel
slice $x \mapsto \omega(x, y)$, taken as a complex-valued function, evaluated at $\kappa$. -/
theorem Projection.sliceTransform_def (k : Projection) (κ : ℝ) (y : UnitAddCircle) :
    k.sliceTransform κ y = 𝓕 (fun x : ℝ => (k.kernel (x, y) : ℂ)) κ := by
  rw [Projection.sliceTransform]

/-- The transform of a kernel slice is the transform of the line density at the dilated wave
number: $\tilde\omega(\kappa, y) = \tilde\Phi(\kappa\, \sigma(y))$, where $\sigma$ is the footprint.

Source: K. Kolodina, J. Wyller, A. Oleynik, M. P. Sørensen, *Pattern formation in a
2-population homogenized neuronal network model*, Journal of Mathematical Neuroscience 11
(2021), article 9 (Section 4, (34)).
<https://doi.org/10.1186/s13408-021-00107-1> -/
theorem Projection.sliceTransform_eq (k : Projection) (κ : ℝ) (y : UnitAddCircle) :
    k.sliceTransform κ y = k.shapeTransform (κ * k.scale y) := by
  have hσ := k.pos y
  simp only [sliceTransform, shapeTransform, Real.fourier_real_eq, Projection.kernel]
  set σ := k.scale y
  have key : (fun v : ℝ => 𝐞 (-(v * κ)) • ((k.shape (v / σ) / σ : ℝ) : ℂ)) =
      fun v => (fun s : ℝ => 𝐞 (-(s * (κ * σ))) • ((k.shape s / σ : ℝ) : ℂ)) (v / σ) := by
    ext v
    congr 3
    field_simp
  rw [key, Measure.integral_comp_div
    (fun s : ℝ => 𝐞 (-(s * (κ * σ))) • ((k.shape s / σ : ℝ) : ℂ)) σ, abs_of_pos hσ,
    ← integral_smul]
  congr 1
  ext s
  rw [smul_comm, Complex.real_smul, ← Complex.ofReal_mul, mul_div_cancel₀ _ hσ.ne']

/-- Fourier coefficient in the microscopic variable of the transformed kernel slices,
$\hat\omega^{(n)}(\kappa) = \int_{\mathbb T} \tilde\Phi(\kappa\, \sigma(y))\, e^{-2\pi i n y}\, dy$
for $n \in \mathbb Z$, with Haar probability measure on the unit circle $\mathbb T$.

Source: K. Kolodina, J. Wyller, A. Oleynik, M. P. Sørensen, *Pattern formation in a 2-population
homogenized neuronal network model*, Journal of Mathematical Neuroscience 11 (2021), article 9
(Section 4, (36) and (38)). <https://doi.org/10.1186/s13408-021-00107-1> -/
def Projection.mode (k : Projection) (n : ℤ) (κ : ℝ) : ℂ :=
  fourierCoeff (fun y : UnitAddCircle => k.shapeTransform (κ * k.scale y)) n

/-- The microscopic coefficient $\hat\omega^{(n)}(\kappa)$ is the $n$-th Fourier coefficient on the
unit circle of $y \mapsto \tilde\Phi(\kappa\, \sigma(y))$. -/
theorem Projection.mode_def (k : Projection) (n : ℤ) (κ : ℝ) :
    k.mode n κ = fourierCoeff (fun y : UnitAddCircle => k.shapeTransform (κ * k.scale y)) n := by
  rw [Projection.mode]

/-! ### Plane waves and convolution on bounded continuous fields -/

/-- The plane wave $e^{2\pi i (\kappa x + n y)}$ at the site $(x, y) \in \mathbb R \times \mathbb
T$, as a bounded continuous complex field.

Source: K. Kolodina, J. Wyller, A. Oleynik, M. P. Sørensen, *Pattern formation in a 2-population
homogenized neuronal network model*, Journal of Mathematical Neuroscience 11 (2021), article 9
(Section 4, (33)–(37)). <https://doi.org/10.1186/s13408-021-00107-1> -/
def planeWave (κ : ℝ) (n : ℤ) : Site →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z => (𝐞 (κ * z.1) : ℂ) * fourier n z.2)
    ((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (continuous_const.mul continuous_fst))).mul ((fourier n).continuous.comp continuous_snd))
    1 (fun z => by simp)

/-- At the site $(x, y)$ the plane wave equals $e^{2\pi i \kappa x}$ times the $n$-th Fourier mode
$e^{2\pi i n y}$ of the unit circle. -/
theorem planeWave_apply (κ : ℝ) (n : ℤ) (z : Site) :
    planeWave κ n z = (𝐞 (κ * z.1) : ℂ) * fourier n z.2 := by
  simp [planeWave]

/-- A plane wave has modulus one at every site.

Source: derived here. -/
theorem norm_planeWave_apply (κ : ℝ) (n : ℤ) (z : Site) : ‖planeWave κ n z‖ = 1 := by
  simp [planeWave_apply]

private theorem planeWave_sub (κ : ℝ) (n : ℤ) (z w : Site) :
    planeWave κ n (z - w) = planeWave κ n z * planeWave κ n (-w) := by
  simp only [planeWave_apply, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg, fourier_apply]
  rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, Circle.coe_mul, smul_sub, sub_eq_add_neg,
    AddCircle.toCircle_add, Circle.coe_mul, mul_neg, smul_neg]
  ring

-- Closely follows the private `Projection.weight_integrable` of
-- `library/Domains/Biology/Neuroscience/HomogenizedField/TwoScale.lean`.
private theorem Projection.integrable_weight (k : Projection) (a : Bool) :
    Integrable (k.weight a) := by
  cases a
  · exact k.integrable_kernel
  · exact k.integrable_kernel.integral_prod_left.comp_fst volume

-- Closely follows the private `Projection.weight_nonneg` of
-- `library/Domains/Biology/Neuroscience/HomogenizedField/TwoScale.lean`.
private theorem Projection.nonneg_weight (k : Projection) (a : Bool) (z : Site) :
    0 ≤ k.weight a z := by
  cases a
  · exact div_nonneg (k.nonneg _) (k.pos _).le
  · exact integral_nonneg fun y => div_nonneg (k.nonneg _) (k.pos _).le

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem Projection.integrable_weight_smul (k : Projection) (a : Bool) (V : Site →ᵇ E)
    (z : Site) : Integrable (fun w => k.weight a w • V (z - w)) := by
  refine ((k.integrable_weight a).mul_const ‖V‖).mono' ?_ ?_
  · exact (k.integrable_weight a).aestronglyMeasurable.smul
      (V.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · filter_upwards with w
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (k.nonneg_weight a w)]
    exact mul_le_mul_of_nonneg_left (V.norm_coe_le_norm _) (k.nonneg_weight a w)

private theorem Projection.norm_integral_weight_smul_le (k : Projection) (a : Bool)
    (V : Site →ᵇ E) (z : Site) : ‖∫ w, k.weight a w • V (z - w)‖ ≤ ‖V‖ := by
  calc ‖∫ w, k.weight a w • V (z - w)‖ ≤ ∫ w, k.weight a w * ‖V‖ :=
        norm_integral_le_of_norm_le ((k.integrable_weight a).mul_const _) (by
          filter_upwards with w
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (k.nonneg_weight a w)]
          exact mul_le_mul_of_nonneg_left (V.norm_coe_le_norm _) (k.nonneg_weight a w))
    _ = ‖V‖ := by rw [integral_mul_const, k.weight_mass, one_mul]

private theorem Projection.continuous_integral_weight_smul (k : Projection) (a : Bool)
    (V : Site →ᵇ E) : Continuous fun z => ∫ w, k.weight a w • V (z - w) := by
  have h := BddAbove.continuous_convolution_right_of_integrable
    (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume) (g := ⇑V)
    ⟨‖V‖, by rintro _ ⟨x, rfl⟩; exact V.norm_coe_le_norm x⟩ (k.integrable_weight a) V.continuous
  convert h using 1
  funext z
  rw [convolution_def]
  simp

/-- Convolution $\omega \otimes\otimes V$ of a bounded continuous field $V$ with the scaled kernel
(`a = false`) or with its lifted line representative (`a = true`),
$(\omega \otimes\otimes V)(z) = \int \omega(w)\, V(z - w)\, dw$ for Lebesgue measure times Haar
probability on $\mathbb R \times \mathbb T$, as a continuous linear map on bounded continuous fields
with values in a real Banach space $E$.

Source: K. Kolodina, J. Wyller, A. Oleynik, M. P. Sørensen, *Pattern formation in a
2-population homogenized neuronal network model*, Journal of Mathematical Neuroscience 11
(2021), article 9 (Section 1, (5)).
<https://doi.org/10.1186/s13408-021-00107-1> -/
@[nolint unusedArguments] -- Kept: without completeness of `E` the Bochner integral is `0`.
def Projection.convolve [CompleteSpace E] (k : Projection) (a : Bool) :
    (Site →ᵇ E) →L[ℝ] Site →ᵇ E :=
  LinearMap.mkContinuous
    { toFun := fun V => BoundedContinuousFunction.ofNormedAddCommGroup
        (fun z => ∫ w, k.weight a w • V (z - w)) (k.continuous_integral_weight_smul a V) ‖V‖
        (k.norm_integral_weight_smul_le a V)
      map_add' := fun V W => by
        ext z
        simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, FunLike.coe_add,
          Pi.add_apply, smul_add]
        exact integral_add (k.integrable_weight_smul a V z) (k.integrable_weight_smul a W z)
      map_smul' := fun c V => by
        ext z
        simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, FunLike.coe_smul,
          Pi.smul_apply, RingHom.id_apply, smul_comm _ c]
        exact integral_smul c _ }
    1 fun V => by
      rw [one_mul]
      exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (norm_nonneg V)
        (k.norm_integral_weight_smul_le a V)

/-- At a site $z$ the convolution is $\int \omega(w)\, V(z - w)\, dw$, with $\omega$ the scaled
kernel (`a = false`) or its lifted line representative (`a = true`), for $E$ a real Banach space. -/
theorem Projection.convolve_apply [CompleteSpace E] (k : Projection) (a : Bool) (V : Site →ᵇ E)
    (z : Site) :
    k.convolve a V z = ∫ w, k.weight a w • V (z - w) := by
  simp [convolve]

/-- Linearized right-hand side of the two-population field at a constant state, with firing slopes
$P'_e, P'_i$ and the scaled kernels (`a = false`) or their lifted line representatives (`a = true`):
$(L V)_p = r_p \big(-V_p + P'_e\, (\omega_{ep} \otimes\otimes V_e) - P'_i\, (\omega_{ip}
\otimes\otimes V_i)\big)$ for $p \in \{e, i\}$, with rates $r_e = 1$ and $r_i = 1/\tau$. The kernel
$\omega_{qp}$ goes from the source population $q$ to the target population $p$, and the fields take
values in a real Banach space $E$.

Source: K. Kolodina, J. Wyller, A. Oleynik, M. P. Sørensen, *Pattern formation in a 2-population
homogenized neuronal network model*, Journal of Mathematical Neuroscience 11 (2021), article 9
(Section 4, (28), (31) and (32)). <https://doi.org/10.1186/s13408-021-00107-1> -/
def Circuit.linearization [CompleteSpace E] (N : Circuit) (a : Bool) (P' : Bool → ℝ) :
    (Bool → Site →ᵇ E) →L[ℝ] Bool → Site →ᵇ E :=
  ContinuousLinearMap.pi fun p => N.speed p •
    (-ContinuousLinearMap.proj p + P' false • ((N.kernel false p).convolve a).comp
      (ContinuousLinearMap.proj false) - P' true • ((N.kernel true p).convolve a).comp
      (ContinuousLinearMap.proj true))

/-- For $E$ a real Banach space, component $p$ of the linearization is the speed $r_p$ of
population $p$ times $-V_p + P'_e\, (\omega_{ep} \otimes\otimes V_e) - P'_i\, (\omega_{ip}
\otimes\otimes V_i)$. -/
theorem Circuit.linearization_apply [CompleteSpace E] (N : Circuit) (a : Bool) (P' : Bool → ℝ)
    (V : Bool → Site →ᵇ E) (p : Bool) :
    N.linearization a P' V p = N.speed p • (-V p + P' false • (N.kernel false p).convolve a
      (V false) - P' true • (N.kernel true p).convolve a (V true)) := by
  simp [linearization]

/-! ### Kernel symbols and the mode decomposition -/

/-- Double Fourier coefficient $\int \omega(w)\, e^{-2\pi i (\kappa w_1 + n w_2)}\, dw$ of the
scaled kernel (`a = false`) or of its lifted line representative (`a = true`), for Lebesgue measure
times Haar probability on $\mathbb R \times \mathbb T$.

Source: derived here. -/
def Projection.symbol (k : Projection) (a : Bool) (n : ℤ) (κ : ℝ) : ℂ :=
  ∫ w, (k.weight a w : ℂ) * planeWave κ n (-w)

/-- The symbol is the integral $\int \omega(w)\, e_{\kappa, n}(-w)\, dw$ of the weight against the
plane wave $e_{\kappa, n}$ of wave number $\kappa$ and mode $n$, evaluated at $-w$. -/
theorem Projection.symbol_def (k : Projection) (a : Bool) (n : ℤ) (κ : ℝ) :
    k.symbol a n κ = ∫ w, (k.weight a w : ℂ) * planeWave κ n (-w) := by
  rw [Projection.symbol]

private theorem Projection.integrable_symbol (k : Projection) (a : Bool) (n : ℤ) (κ : ℝ) :
    Integrable fun w : Site => (k.weight a w : ℂ) * planeWave κ n (-w) := by
  refine (k.integrable_weight a).mono' ?_ ?_
  · exact (k.integrable_weight a).ofReal.aestronglyMeasurable.mul
      ((planeWave κ n).continuous.comp continuous_neg).aestronglyMeasurable
  · filter_upwards with w
    rw [norm_mul, norm_planeWave_apply, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (k.nonneg_weight a w)]

/-- Convolution multiplies each plane wave by the kernel's double Fourier coefficient at the
wave's wave number $\kappa$ and microscopic mode $n$.

Source: derived here. -/
theorem Projection.convolve_smul_planeWave (k : Projection) (a : Bool) (c : ℂ) (κ : ℝ) (n : ℤ) :
    k.convolve a (c • planeWave κ n) = (k.symbol a n κ * c) • planeWave κ n := by
  ext z
  rw [k.convolve_apply]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, planeWave_sub, Projection.symbol]
  have h (w : Site) : k.weight a w • (c * (planeWave κ n z * planeWave κ n (-w))) =
      (c * planeWave κ n z) * ((k.weight a w : ℂ) * planeWave κ n (-w)) := by
    rw [Complex.real_smul]; ring
  simp_rw [h]
  rw [integral_const_mul]
  ring

private theorem integral_haarAddCircle_unit (g : UnitAddCircle → ℂ) :
    ∫ t, g t ∂AddCircle.haarAddCircle = ∫ t, g t := by
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul]

/-- For the scaled kernel the double Fourier coefficient is the microscopic Fourier coefficient
$\hat\omega^{(n)}(\kappa)$.

Source: K. Kolodina, J. Wyller, A. Oleynik, M. P. Sørensen, *Pattern formation in a
2-population homogenized neuronal network model*, Journal of Mathematical Neuroscience 11
(2021), article 9 (Section 4, (33)–(38)).
<https://doi.org/10.1186/s13408-021-00107-1> -/
theorem Projection.symbol_false (k : Projection) (n : ℤ) (κ : ℝ) :
    k.symbol false n κ = k.mode n κ := by
  have hint := k.integrable_symbol false n κ
  rw [Projection.symbol, Measure.volume_eq_prod, integral_prod_symm _ hint, Projection.mode,
    fourierCoeff, integral_haarAddCircle_unit]
  congr 1
  ext y
  rw [← k.sliceTransform_eq, Projection.sliceTransform, Real.fourier_real_eq, ← integral_smul]
  congr 1
  ext x
  simp only [Projection.weight, Bool.false_eq_true, ↓reduceIte, planeWave_apply, Prod.fst_neg,
    Prod.snd_neg, fourier_apply, smul_neg, Circle.smul_def, smul_eq_mul]
  rw [neg_smul, show κ * -x = -(x * κ) by ring]
  ring

/-- For the lifted line representative the double Fourier coefficient is the line Fourier
transform at $\kappa$ of the phase-averaged kernel when $n = 0$, and $0$ for every other
microscopic mode $n$.

Source: derived here. -/
theorem Projection.symbol_true (k : Projection) (n : ℤ) (κ : ℝ) :
    k.symbol true n κ = if n = 0 then 𝓕 (fun x : ℝ => (k.mean x : ℂ)) κ else 0 := by
  have h : (fun w : Site => (k.weight true w : ℂ) * planeWave κ n (-w)) =
      fun w => ((k.mean w.1 : ℂ) * 𝐞 (-(w.1 * κ))) * (fourier (-n) w.2 : ℂ) := by
    ext w
    simp only [Projection.weight, ↓reduceIte, planeWave_apply, Prod.fst_neg, Prod.snd_neg,
      fourier_apply, smul_neg, neg_smul]
    rw [show κ * -w.1 = -(w.1 * κ) by ring]
    ring
  have h1 : ∫ y : UnitAddCircle, (fourier (-n) y : ℂ) = if n = 0 then 1 else 0 := by
    have := congr_fun (fourierCoeff_const (T := 1) (1 : ℂ)) n
    rw [fourierCoeff, integral_haarAddCircle_unit] at this
    simpa [Pi.single_apply] using this
  have hprod := integral_prod_mul (μ := (volume : Measure ℝ))
    (ν := (volume : Measure UnitAddCircle))
    (fun x : ℝ => (k.mean x : ℂ) * 𝐞 (-(x * κ))) (fun y => (fourier (-n) y : ℂ))
  rw [Projection.symbol, h, Measure.volume_eq_prod]
  refine hprod.trans ?_
  simp only [h1, Real.fourier_real_eq, Circle.smul_def, smul_eq_mul]
  split_ifs
  · rw [mul_one]
    congr 1
    funext x
    ring_nf
  · rw [mul_zero]

/-- **The zeroth microscopic mode sees the averaged kernel.** The coefficient
$\hat\omega^{(0)}(\kappa)$ is the line Fourier transform at $\kappa$ of the phase average
$\langle\omega\rangle(x) = \int_{\mathbb T} \omega(x, y)\, dy$.

Source: K. Kolodina, J. Wyller, A. Oleynik, M. P. Sørensen, *Pattern formation in a
2-population homogenized neuronal network model*, Journal of Mathematical Neuroscience 11
(2021), article 9 (Appendix B, Theorem 4 and its proof).
<https://doi.org/10.1186/s13408-021-00107-1> -/
theorem Projection.mode_zero (k : Projection) (κ : ℝ) :
    k.mode 0 κ = 𝓕 (fun x : ℝ => (k.mean x : ℂ)) κ := by
  rw [← k.symbol_false, Projection.symbol, Measure.volume_eq_prod,
    integral_prod _ (k.integrable_symbol false 0 κ), Real.fourier_real_eq]
  congr 1
  ext x
  simp only [Projection.weight, Bool.false_eq_true, ↓reduceIte, planeWave_apply, Prod.fst_neg,
    Prod.snd_neg, fourier_zero, mul_one]
  simp only [integral_mul_const, Circle.smul_def, smul_eq_mul,
    show κ * -x = -(x * κ) by ring, Projection.mean]
  exact (mul_comm _ _).trans (congrArg _ integral_ofReal)

/-- Stability matrix of the two-population field built from kernel multipliers $c_{qp}$ (source $q$,
target $p$) and firing slopes $P'_e, P'_i$, with rows and columns ordered excitatory then
inhibitory:

$$
\begin{pmatrix} -1 + P'_e c_{ee} & -P'_i c_{ie} \\
\tau^{-1} P'_e c_{ei} & -\tau^{-1}(1 + P'_i c_{ii}) \end{pmatrix}.
$$

Source: K. Kolodina, J. Wyller, A. Oleynik, M. P. Sørensen, *Pattern formation in a 2-population
homogenized neuronal network model*, Journal of Mathematical Neuroscience 11 (2021), article 9
(Section 4, (40)). <https://doi.org/10.1186/s13408-021-00107-1> -/
def Circuit.stabilityMatrix (N : Circuit) (P' : Bool → ℝ) (c : Bool → Bool → ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![-1 + P' false * c false false, -(P' true * c true false);
    (N.tau : ℂ)⁻¹ * (P' false * c false true), -((N.tau : ℂ)⁻¹ * (1 + P' true * c true true))]

/-- The stability matrix has first row $-1 + P'_e c_{ee}$, $-P'_i c_{ie}$ and second row
$\tau^{-1} P'_e c_{ei}$, $-\tau^{-1}(1 + P'_i c_{ii})$. -/
theorem Circuit.stabilityMatrix_def (N : Circuit) (P' : Bool → ℝ) (c : Bool → Bool → ℂ) :
    N.stabilityMatrix P' c = !![-1 + P' false * c false false, -(P' true * c true false);
      (N.tau : ℂ)⁻¹ * (P' false * c false true),
      -((N.tau : ℂ)⁻¹ * (1 + P' true * c true true))] := by
  rw [Circuit.stabilityMatrix]

/-- Mode matrix $A_n(\kappa)$ of the homogenized field at wave number $\kappa$ and microscopic mode
$n$ (the source's $A_n(\eta)$ at $\eta = \kappa^2$): the stability matrix built from the microscopic
Fourier coefficients $\hat\omega^{(n)}_{qp}(\kappa)$ of the four kernels.

Source: K. Kolodina, J. Wyller, A. Oleynik, M. P. Sørensen, *Pattern formation in a
2-population homogenized neuronal network model*, Journal of Mathematical Neuroscience 11
(2021), article 9 (Section 4, (40)).
<https://doi.org/10.1186/s13408-021-00107-1> -/
def Circuit.modeMatrix (N : Circuit) (P' : Bool → ℝ) (n : ℤ) (κ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  N.stabilityMatrix P' fun q p => (N.kernel q p).mode n κ

/-- The mode matrix $A_n(\kappa)$ is the stability matrix whose multipliers are the microscopic
coefficients $\hat\omega^{(n)}_{qp}(\kappa)$ of the four kernels. -/
theorem Circuit.modeMatrix_def (N : Circuit) (P' : Bool → ℝ) (n : ℤ) (κ : ℝ) :
    N.modeMatrix P' n κ = N.stabilityMatrix P' fun q p => (N.kernel q p).mode n κ := by
  rw [Circuit.modeMatrix]

/-- Stability matrix at wave number $\kappa$ of the translation-invariant field whose kernels are
the phase averages $\langle\omega_{qp}\rangle$: the stability matrix built from their line Fourier
transforms at $\kappa$.

Source: K. Kolodina, J. Wyller, A. Oleynik, M. P. Sørensen, *Pattern formation in a
2-population homogenized neuronal network model*, Journal of Mathematical Neuroscience 11
(2021), article 9 (Section 4, (42)).
<https://doi.org/10.1186/s13408-021-00107-1> -/
def Circuit.averagedMatrix (N : Circuit) (P' : Bool → ℝ) (κ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  N.stabilityMatrix P' fun q p => 𝓕 (fun x : ℝ => ((N.kernel q p).mean x : ℂ)) κ

/-- The averaged matrix is the stability matrix whose multipliers are the Fourier transforms at
$\kappa$ of the phase averages $\langle\omega_{qp}\rangle$ of the four kernels. -/
theorem Circuit.averagedMatrix_def (N : Circuit) (P' : Bool → ℝ) (κ : ℝ) :
    N.averagedMatrix P' κ =
      N.stabilityMatrix P' fun q p => 𝓕 (fun x : ℝ => ((N.kernel q p).mean x : ℂ)) κ := by
  rw [Circuit.averagedMatrix]

/-- The linearization maps the plane wave of wave number $\kappa$ and microscopic mode $n$ with
amplitude vector $v$ to the same plane wave with amplitude vector $M v$, where $M$ is the
stability matrix of the kernels' double Fourier coefficients at $(\kappa, n)$; entries $0$ and
$1$ of $v$ are the excitatory and inhibitory amplitudes.

Source: derived here. -/
theorem Circuit.linearization_planeWave (N : Circuit) (a : Bool) (P' : Bool → ℝ) (κ : ℝ) (n : ℤ)
    (v : Fin 2 → ℂ) :
    N.linearization a P' (fun p => v (finTwoEquiv.symm p) • planeWave κ n) =
      fun p => ((N.stabilityMatrix P' fun q p => (N.kernel q p).symbol a n κ) *ᵥ v)
        (finTwoEquiv.symm p) • planeWave κ n := by
  funext p
  rw [N.linearization_apply]
  simp only [Projection.convolve_smul_planeWave]
  ext z
  cases p <;> simp [Circuit.stabilityMatrix, Circuit.speed, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, finTwoEquiv, Complex.real_smul] <;> ring

/-- **Mode decomposition.** The linearization of the homogenized field maps the plane wave
$e^{2\pi i(\kappa x + n y)}$ with amplitude vector $v$ to the same plane wave with amplitude vector
$A_n(\kappa)\, v$; entries $0$ and $1$ of $v$ are the excitatory and inhibitory amplitudes.

Source: K. Kolodina, J. Wyller, A. Oleynik, M. P. Sørensen, *Pattern formation in a
2-population homogenized neuronal network model*, Journal of Mathematical Neuroscience 11
(2021), article 9 (Section 4, (33)–(41)).
<https://doi.org/10.1186/s13408-021-00107-1> -/
theorem Circuit.linearization_planeWave_modeMatrix (N : Circuit) (P' : Bool → ℝ) (κ : ℝ) (n : ℤ)
    (v : Fin 2 → ℂ) :
    N.linearization false P' (fun p => v (finTwoEquiv.symm p) • planeWave κ n) =
      fun p => (N.modeMatrix P' n κ *ᵥ v) (finTwoEquiv.symm p) • planeWave κ n := by
  rw [N.linearization_planeWave]
  simp only [Projection.symbol_false, Circuit.modeMatrix]

private theorem Circuit.stabilityMatrix_zero (N : Circuit) (P' : Bool → ℝ) :
    N.stabilityMatrix P' (fun _ _ => 0) = !![-1, 0; 0, -(N.tau : ℂ)⁻¹] := by
  simp [Circuit.stabilityMatrix]

/-- **The zeroth mode matrix is the averaged field's.** $A_0(\kappa)$ equals the stability matrix
of the translation-invariant field with the averaged kernels $\langle\omega_{qp}\rangle$.

Source: K. Kolodina, J. Wyller, A. Oleynik, M. P. Sørensen, *Pattern formation in a
2-population homogenized neuronal network model*, Journal of Mathematical Neuroscience 11
(2021), article 9 (Section 4, (42); Appendix B, Theorem 4).
<https://doi.org/10.1186/s13408-021-00107-1> -/
theorem Circuit.modeMatrix_zero (N : Circuit) (P' : Bool → ℝ) (κ : ℝ) :
    N.modeMatrix P' 0 κ = N.averagedMatrix P' κ := by
  simp only [Circuit.modeMatrix, Circuit.averagedMatrix, Projection.mode_zero]

/-- The linearization with the lifted averaged kernels maps the plane wave of microscopic mode
$n$ and amplitude vector $v$ to the same plane wave with amplitude vector $M v$, where $M$ is the
averaged-kernel stability matrix at $\kappa$ for $n = 0$ and $\mathrm{diag}(-1, -1/\tau)$ for
$n \ne 0$.

Source: derived here. -/
theorem Circuit.linearization_true_planeWave (N : Circuit) (P' : Bool → ℝ) (κ : ℝ) (n : ℤ)
    (v : Fin 2 → ℂ) :
    N.linearization true P' (fun p => v (finTwoEquiv.symm p) • planeWave κ n) =
      fun p => ((if n = 0 then N.averagedMatrix P' κ else !![-1, 0; 0, -(N.tau : ℂ)⁻¹]) *ᵥ v)
        (finTwoEquiv.symm p) • planeWave κ n := by
  rw [N.linearization_planeWave]
  split_ifs with hn
  · simp only [Projection.symbol_true, hn, ↓reduceIte, Circuit.averagedMatrix]
  · simp only [Projection.symbol_true, hn, ↓reduceIte, Circuit.stabilityMatrix_zero]

/-! ### Zero wave number -/

private theorem Projection.shapeTransform_zero (k : Projection) : k.shapeTransform 0 = 1 := by
  simp only [Projection.shapeTransform, Real.fourier_real_eq, mul_zero, neg_zero,
    AddChar.map_zero_eq_one, one_smul]
  rw [integral_complex_ofReal, k.mass, Complex.ofReal_one]

/-- At wave number $0$ the microscopic coefficients are $\hat\omega^{(0)}(0) = 1$ and
$\hat\omega^{(n)}(0) = 0$ for $n \ne 0$.

Source: K. Kolodina, J. Wyller, A. Oleynik, M. P. Sørensen, *Pattern formation in a
2-population homogenized neuronal network model*, Journal of Mathematical Neuroscience 11
(2021), article 9 (Section 4, after (46)).
<https://doi.org/10.1186/s13408-021-00107-1> -/
theorem Projection.mode_wave_zero (k : Projection) (n : ℤ) :
    k.mode n 0 = if n = 0 then 1 else 0 := by
  have h := congr_fun (fourierCoeff_const (T := 1) (1 : ℂ)) n
  simp only [Projection.mode, zero_mul, k.shapeTransform_zero]
  rw [h, Pi.single_apply]

/-- At wave number $0$ the zeroth mode matrix is

$$
A_0(0) = \begin{pmatrix} -1 + P'_e & -P'_i \\ \tau^{-1} P'_e & -\tau^{-1}(1 + P'_i) \end{pmatrix}.
$$

Source: K. Kolodina, J. Wyller, A. Oleynik, M. P. Sørensen, *Pattern formation in a
2-population homogenized neuronal network model*, Journal of Mathematical Neuroscience 11
(2021), article 9 (Section 4, after (46)).
<https://doi.org/10.1186/s13408-021-00107-1> -/
theorem Circuit.modeMatrix_zero_zero (N : Circuit) (P' : Bool → ℝ) :
    N.modeMatrix P' 0 0 = !![-1 + (P' false : ℂ), -(P' true : ℂ);
      (N.tau : ℂ)⁻¹ * P' false, -((N.tau : ℂ)⁻¹ * (1 + P' true))] := by
  simp [Circuit.modeMatrix, Circuit.stabilityMatrix, Projection.mode_wave_zero]

/-- At wave number $0$ every mode matrix with $n \ne 0$ is $A_n(0) = \mathrm{diag}(-1, -1/\tau)$.

Source: K. Kolodina, J. Wyller, A. Oleynik, M. P. Sørensen, *Pattern formation in a
2-population homogenized neuronal network model*, Journal of Mathematical Neuroscience 11
(2021), article 9 (Section 4, after (46)).
<https://doi.org/10.1186/s13408-021-00107-1> -/
theorem Circuit.modeMatrix_wave_zero (N : Circuit) (P' : Bool → ℝ) {n : ℤ} (hn : n ≠ 0) :
    N.modeMatrix P' n 0 = !![-1, 0; 0, -(N.tau : ℂ)⁻¹] := by
  simp [Circuit.modeMatrix, Circuit.stabilityMatrix, Projection.mode_wave_zero, hn]

/-- Right-hand side of the space-clamped system $\dot u_e = -u_e + P_e(u_e) - P_i(u_i)$,
$\tau \dot u_i = -u_i + P_e(u_e) - P_i(u_i)$, where $P_e, P_i$ are the firing rates; entries $0$ and
$1$ are the excitatory and inhibitory potentials.

Source: K. Kolodina, J. Wyller, A. Oleynik, M. P. Sørensen, *Pattern formation in a
2-population homogenized neuronal network model*, Journal of Mathematical Neuroscience 11
(2021), article 9 (Section 4, (47) and (48)).
<https://doi.org/10.1186/s13408-021-00107-1> -/
def Circuit.clampedField (N : Circuit) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-u 0 + (N.firing false).rate (u 0) - (N.firing true).rate (u 1),
    N.tau⁻¹ * (-u 1 + (N.firing false).rate (u 0) - (N.firing true).rate (u 1))]

/-- The space-clamped right-hand side at $u = (u_0, u_1)$ is the vector with entries
$-u_0 + P_e(u_0) - P_i(u_1)$ and $\tau^{-1}\big(-u_1 + P_e(u_0) - P_i(u_1)\big)$. -/
theorem Circuit.clampedField_apply (N : Circuit) (u : Fin 2 → ℝ) :
    N.clampedField u = ![-u 0 + (N.firing false).rate (u 0) - (N.firing true).rate (u 1),
      N.tau⁻¹ * (-u 1 + (N.firing false).rate (u 0) - (N.firing true).rate (u 1))] := by
  rw [Circuit.clampedField]

/-- **$A_0(0)$ is the Jacobian of the space-clamped system.** If each firing rate $P_q$ has
derivative $P'_q$ at $v_0$, the space-clamped field is differentiable at $(v_0, v_0)$, with
derivative the real matrix $A_0(0)$.

Source: K. Kolodina, J. Wyller, A. Oleynik, M. P. Sørensen, *Pattern formation in a
2-population homogenized neuronal network model*, Journal of Mathematical Neuroscience 11
(2021), article 9 (Section 4, (47), (48) and the conclusion after them).
<https://doi.org/10.1186/s13408-021-00107-1> -/
theorem Circuit.hasFDerivAt_clampedField (N : Circuit) {v₀ : ℝ} {P' : Bool → ℝ}
    (hP : ∀ q, HasDerivAt (N.firing q).rate (P' q) v₀) :
    HasFDerivAt N.clampedField
      (Matrix.toLin' ((N.modeMatrix P' 0 0).map Complex.re)).toContinuousLinearMap
      (fun _ => v₀) := by
  rw [hasFDerivAt_pi']
  intro i
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) (fun _ : Fin 2 => v₀)
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) (fun _ : Fin 2 => v₀)
  have he := (hP false).comp_hasFDerivAt (fun _ : Fin 2 => v₀) h0
  have hi := (hP true).comp_hasFDerivAt (fun _ : Fin 2 => v₀) h1
  fin_cases i
  · refine ((h0.neg.add he).sub hi).congr_fderiv ?_
    ext v
    simp [Circuit.modeMatrix_zero_zero, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
    ring
  · refine (((h1.neg.add he).sub hi).const_mul N.tau⁻¹).congr_fderiv ?_
    ext v
    simp [Circuit.modeMatrix_zero_zero, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
    ring

/-! ### Symmetric projections: real coefficients, even in `κ` and in `n` -/

/-- A projection is **symmetric** when its line density is even, $\Phi(-x) = \Phi(x)$, and its
footprint is even on the unit circle, $\sigma(-y) = \sigma(y)$. The first condition is the source's
(9); the even footprint is a hypothesis introduced here.

Source: K. Kolodina, J. Wyller, A. Oleynik, M. P. Sørensen, *Pattern formation in a
2-population homogenized neuronal network model*, Journal of Mathematical Neuroscience 11
(2021), article 9 (Section 2, (9)).
<https://doi.org/10.1186/s13408-021-00107-1> -/
structure Projection.IsSymmetric (k : Projection) : Prop where
  /-- The line density is even: $\Phi(-x) = \Phi(x)$ for every $x$. -/
  shape_neg : ∀ x, k.shape (-x) = k.shape x
  /-- The footprint is even on the unit circle: $\sigma(-y) = \sigma(y)$ for every $y$. -/
  scale_neg : ∀ y, k.scale (-y) = k.scale y

/-- The Fourier transform of an even line density is even.

Source: K. Kolodina, J. Wyller, A. Oleynik, M. P. Sørensen, *Pattern formation in a
2-population homogenized neuronal network model*, Journal of Mathematical Neuroscience 11
(2021), article 9 (Section 4, after (34)).
<https://doi.org/10.1186/s13408-021-00107-1> -/
theorem Projection.shapeTransform_neg (k : Projection) (h : ∀ x, k.shape (-x) = k.shape x)
    (ξ : ℝ) : k.shapeTransform (-ξ) = k.shapeTransform ξ := by
  have := Real.fourier_comp_linearIsometry (LinearIsometryEquiv.neg ℝ (E := ℝ))
    (fun x : ℝ => (k.shape x : ℂ)) ξ
  simp only [Function.comp_def, LinearIsometryEquiv.coe_neg, h] at this
  exact this.symm

/-- The Fourier transform of an even line density is real.

Source: K. Kolodina, J. Wyller, A. Oleynik, M. P. Sørensen, *Pattern formation in a
2-population homogenized neuronal network model*, Journal of Mathematical Neuroscience 11
(2021), article 9 (Section 4, after (34)).
<https://doi.org/10.1186/s13408-021-00107-1> -/
theorem Projection.im_shapeTransform (k : Projection) (h : ∀ x, k.shape (-x) = k.shape x)
    (ξ : ℝ) : (k.shapeTransform ξ).im = 0 := by
  have hc : conj (k.shapeTransform ξ) = k.shapeTransform (-ξ) := by
    rw [Projection.shapeTransform_def, Projection.shapeTransform_def]
    exact (ControlTheory.fourier_neg_eq_conj_of_real (f := k.shape) ξ).symm
  exact Complex.conj_eq_iff_im.1 (hc.trans (k.shapeTransform_neg h ξ))

/-- For an even line density the microscopic coefficients are even in the wave number:
$\hat\omega^{(n)}(-\kappa) = \hat\omega^{(n)}(\kappa)$.

Source: K. Kolodina, J. Wyller, A. Oleynik, M. P. Sørensen, *Pattern formation in a
2-population homogenized neuronal network model*, Journal of Mathematical Neuroscience 11
(2021), article 9 (Section 4, after (38)).
<https://doi.org/10.1186/s13408-021-00107-1> -/
theorem Projection.mode_neg_wave (k : Projection) (h : ∀ x, k.shape (-x) = k.shape x) (n : ℤ)
    (κ : ℝ) : k.mode n (-κ) = k.mode n κ := by
  simp only [Projection.mode, neg_mul, k.shapeTransform_neg h]

/-- For a symmetric projection the microscopic coefficients are even in the mode:
$\hat\omega^{(-n)}(\kappa) = \hat\omega^{(n)}(\kappa)$. The source asserts this without assuming an
even footprint.

Source: K. Kolodina, J. Wyller, A. Oleynik, M. P. Sørensen, *Pattern formation in a 2-population
homogenized neuronal network model*, Journal of Mathematical Neuroscience 11 (2021), article 9
(Section 4, after (38)). <https://doi.org/10.1186/s13408-021-00107-1> -/
theorem Projection.mode_neg (k : Projection) (hk : k.IsSymmetric) (n : ℤ) (κ : ℝ) :
    k.mode (-n) κ = k.mode n κ := by
  simp only [Projection.mode, fourierCoeff, integral_haarAddCircle_unit, neg_neg]
  conv_lhs => rw [← integral_neg_eq_self]
  congr 1
  ext y
  rw [hk.scale_neg y, fourier_apply, fourier_apply, smul_neg, neg_smul]

/-- For a symmetric projection the microscopic coefficients $\hat\omega^{(n)}(\kappa)$ are real. The
source asserts this without assuming an even footprint.

Source: K. Kolodina, J. Wyller, A. Oleynik, M. P. Sørensen, *Pattern formation in a
2-population homogenized neuronal network model*, Journal of Mathematical Neuroscience 11
(2021), article 9 (Section 4, after (38)).
<https://doi.org/10.1186/s13408-021-00107-1> -/
theorem Projection.im_mode (k : Projection) (hk : k.IsSymmetric) (n : ℤ) (κ : ℝ) :
    (k.mode n κ).im = 0 := by
  have h : conj (k.mode n κ) = k.mode (-n) κ := by
    simp only [Projection.mode, fourierCoeff, integral_haarAddCircle_unit, neg_neg]
    rw [← integral_conj]
    congr 1
    ext y
    rw [smul_eq_mul, smul_eq_mul, map_mul, fourier_neg, Complex.conj_conj,
      Complex.conj_eq_iff_im.2 (k.im_shapeTransform hk.shape_neg _)]
  exact Complex.conj_eq_iff_im.1 (h.trans (k.mode_neg hk n κ))

/-- Real mode matrix: the entrywise real part of $A_n(\kappa)$. When every projection is symmetric,
its trace and determinant are the source's $\varphi_n$ and $\psi_n$ at $\eta = \kappa^2$, the
coordinates of the point $\Gamma_n(\eta)$.

Source: K. Kolodina, J. Wyller, A. Oleynik, M. P. Sørensen, *Pattern formation in a
2-population homogenized neuronal network model*, Journal of Mathematical Neuroscience 11
(2021), article 9 (Section 4, (44) and (45)).
<https://doi.org/10.1186/s13408-021-00107-1> -/
def Circuit.modeMatrixRe (N : Circuit) (P' : Bool → ℝ) (n : ℤ) (κ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (N.modeMatrix P' n κ).map Complex.re

/-- The real mode matrix is obtained from $A_n(\kappa)$ by taking the real part of each entry. -/
theorem Circuit.modeMatrixRe_def (N : Circuit) (P' : Bool → ℝ) (n : ℤ) (κ : ℝ) :
    N.modeMatrixRe P' n κ = (N.modeMatrix P' n κ).map Complex.re := by
  rw [Circuit.modeMatrixRe]

/-- For symmetric projections the mode matrix $A_n(\kappa)$ is real: it is the complexification of
the real mode matrix.

Source: derived here. -/
theorem Circuit.map_modeMatrixRe (N : Circuit) (hN : ∀ q p, (N.kernel q p).IsSymmetric)
    (P' : Bool → ℝ) (n : ℤ) (κ : ℝ) :
    (N.modeMatrixRe P' n κ).map (↑) = N.modeMatrix P' n κ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Circuit.modeMatrixRe, Circuit.modeMatrix, Circuit.stabilityMatrix, Complex.ext_iff,
      Projection.im_mode _ (hN _ _)]

/-- **Eigenvalues.** For symmetric projections the eigenvalues of $A_n(\kappa)$ are the roots of
$\lambda^2 - \varphi_n \lambda + \psi_n$, that is $\lambda_n^{\pm} = \tfrac12\big(\varphi_n \pm
\sqrt{\varphi_n^2 - 4\psi_n}\big)$, where $\varphi_n$ and $\psi_n$ are the trace and determinant of
the real mode matrix.

Source: K. Kolodina, J. Wyller, A. Oleynik, M. P. Sørensen, *Pattern formation in a 2-population
homogenized neuronal network model*, Journal of Mathematical Neuroscience 11 (2021), article 9
(Section 4, (43) and (44)). <https://doi.org/10.1186/s13408-021-00107-1> -/
theorem Circuit.mem_spectrum_modeMatrix_iff (N : Circuit) (hN : ∀ q p, (N.kernel q p).IsSymmetric)
    (P' : Bool → ℝ) (n : ℤ) (κ : ℝ) (μ : ℂ) :
    μ ∈ spectrum ℂ (N.modeMatrix P' n κ) ↔
      μ ^ 2 - (N.modeMatrixRe P' n κ).trace * μ + (N.modeMatrixRe P' n κ).det = 0 := by
  have h := MathlibExt.Biology.Dynamics.PlanarStability.mem_spectrum_iff_isCharRoot
    (N.modeMatrixRe P' n κ) μ
  have hmap : (N.modeMatrixRe P' n κ).map (algebraMap ℝ ℂ) = N.modeMatrix P' n κ := by
    rw [← N.map_modeMatrixRe hN P' n κ]
    rfl
  rwa [hmap] at h

/-! ### Linear stability and the mode dynamics -/

/-- **Linear stability.** The linearized homogenized field with firing slopes $P'_e, P'_i$ is
linearly stable when the origin is a locally exponentially stable point of it: there are $r, C,
\alpha > 0$ such that every forward solution $V$ of $V' = L V$ with $\|V(0)\| \lt r$ satisfies
$\|V(t)\| \le C e^{-\alpha t} \|V(0)\|$ for all $t \ge 0$. The state space is $BC \times BC$, pairs
of real bounded continuous fields on $\mathbb R \times \mathbb T$, the source's phase space, normed
by the larger of the two sup norms, which is equivalent to the source's sum (13).

Source: K. Kolodina, J. Wyller, A. Oleynik, M. P. Sørensen, *Pattern formation in a 2-population
homogenized neuronal network model*, Journal of Mathematical Neuroscience 11 (2021), article 9
(Section 2, (12) and (13); Section 4, (31)). <https://doi.org/10.1186/s13408-021-00107-1> -/
def Circuit.IsLinearlyStable (N : Circuit) (P' : Bool → ℝ) : Prop :=
  MathlibExt.Analysis.ODE.IsLocallyExponentiallyStable (N.linearization (E := ℝ) false P') 0

/-- Linear stability holds exactly when the origin is a locally exponentially stable point of the
linearization built from the scaled kernels. -/
theorem Circuit.isLinearlyStable_iff (N : Circuit) (P' : Bool → ℝ) :
    N.IsLinearlyStable P' ↔
      MathlibExt.Analysis.ODE.IsLocallyExponentiallyStable
        (N.linearization (E := ℝ) false P') 0 := by
  rw [Circuit.IsLinearlyStable]

private def waveField (κ : ℝ) (n : ℤ) : (Fin 2 → ℂ) →L[ℝ] Bool → Site →ᵇ ℂ :=
  ContinuousLinearMap.pi fun p =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) (finTwoEquiv.symm p)).smulRight
      (planeWave κ n)

private theorem waveField_apply (κ : ℝ) (n : ℤ) (v : Fin 2 → ℂ) :
    waveField κ n v = fun p => v (finTwoEquiv.symm p) • planeWave κ n := by
  funext p
  simp [waveField]

/-- **Mode dynamics.** If an amplitude path $v$ solves $v' = A_n(\kappa)\, v$ at time $t$, the
plane-wave field with amplitude $v$ solves the linearized equation at $t$.

Source: K. Kolodina, J. Wyller, A. Oleynik, M. P. Sørensen, *Pattern formation in a
2-population homogenized neuronal network model*, Journal of Mathematical Neuroscience 11
(2021), article 9 (Section 4, (41)).
<https://doi.org/10.1186/s13408-021-00107-1> -/
theorem Circuit.hasDerivAt_planeWave (N : Circuit) (P' : Bool → ℝ) (κ : ℝ) (n : ℤ)
    {v : ℝ → Fin 2 → ℂ} {t : ℝ} (hv : HasDerivAt v (N.modeMatrix P' n κ *ᵥ v t) t) :
    HasDerivAt (fun s => fun p => v s (finTwoEquiv.symm p) • planeWave κ n)
      (N.linearization false P' fun p => v t (finTwoEquiv.symm p) • planeWave κ n) t := by
  have h := (waveField κ n).hasFDerivAt.comp_hasDerivAt t hv
  rw [N.linearization_planeWave_modeMatrix]
  simpa only [Function.comp_def, waveField_apply] using h

private def rePart : (Bool → Site →ᵇ ℂ) →L[ℝ] Bool → Site →ᵇ ℝ :=
  ContinuousLinearMap.pi fun p =>
    (Complex.reCLM.compLeftContinuousBounded Site).comp (ContinuousLinearMap.proj p)

private theorem rePart_apply (W : Bool → Site →ᵇ ℂ) (p : Bool) (z : Site) :
    rePart W p z = (W p z).re := by
  simp [rePart]

private theorem Projection.convolve_re (k : Projection) (a : Bool) (V : Site →ᵇ ℂ) (z : Site) :
    k.convolve a (Complex.reCLM.compLeftContinuousBounded Site V) z = (k.convolve a V z).re := by
  rw [k.convolve_apply, k.convolve_apply, ← Complex.reCLM_apply,
    ← ContinuousLinearMap.integral_comp_comm _ (k.integrable_weight_smul a V z)]
  simp

private theorem Circuit.linearization_rePart (N : Circuit) (a : Bool) (P' : Bool → ℝ)
    (W : Bool → Site →ᵇ ℂ) :
    N.linearization a P' (rePart W) = rePart (N.linearization a P' W) := by
  funext p
  ext z
  have h (q : Bool) : rePart W q = Complex.reCLM.compLeftContinuousBounded Site (W q) := by
    ext y
    simp [rePart_apply]
  simp only [Circuit.linearization_apply, rePart_apply, h, FunLike.coe_smul, FunLike.coe_add,
    FunLike.coe_sub, FunLike.coe_neg, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
    Projection.convolve_re, ContinuousLinearMap.compLeftContinuousBounded_apply,
    Complex.reCLM_apply, smul_eq_mul, Complex.real_smul, Complex.add_re, Complex.sub_re,
    Complex.neg_re, Complex.re_ofReal_mul]

private theorem planeWave_zero_apply (κ : ℝ) (n : ℤ) : planeWave κ n 0 = 1 := by
  simp [planeWave_apply]

/-- **A non-decaying mode rules out linear stability.** If some mode matrix $A_n(\kappa)$ has a
complex eigenvalue $\mu$ with $\mathrm{Re}\,\mu \ge 0$, the constant state is not linearly stable.

Source: derived here. -/
theorem Circuit.not_isLinearlyStable_of_eigenvector (N : Circuit) (P' : Bool → ℝ) {n : ℤ} {κ : ℝ}
    {μ : ℂ} {v : Fin 2 → ℂ} (hv : v ≠ 0) (hμ : N.modeMatrix P' n κ *ᵥ v = μ • v)
    (hre : 0 ≤ μ.re) : ¬ N.IsLinearlyStable P' := by
  rintro ⟨r, M, ω, hr, -, hω, hstab⟩
  -- Rescale the eigenvector so that the two solutions below start inside the ball of radius `r`.
  set δ : ℝ := r / (2 * (‖v‖ + 1)) with hδ_def
  have hδ : 0 < δ := by positivity
  set w : Fin 2 → ℂ := (δ : ℂ) • v with hw_def
  have hw0 : w ≠ 0 := smul_ne_zero (Complex.ofReal_ne_zero.2 hδ.ne') hv
  have hμw : N.modeMatrix P' n κ *ᵥ w = μ • w := by
    rw [hw_def, Matrix.mulVec_smul, hμ, smul_comm]
  have hwr : ‖w‖ < r := by
    rw [hw_def, norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
    have h1 : δ * ‖v‖ ≤ δ * (‖v‖ + 1) := by nlinarith [norm_nonneg v]
    have h2 : δ * (‖v‖ + 1) = r / 2 := by
      rw [hδ_def]
      field_simp
    linarith
  let u (c : ℂ) (s : ℝ) : Fin 2 → ℂ := (Complex.exp (μ * s) * c) • w
  let X (c : ℂ) (s : ℝ) : Bool → Site →ᵇ ℝ :=
    rePart fun p => u c s (finTwoEquiv.symm p) • planeWave κ n
  have hsol (c : ℂ) :
      MathlibExt.Analysis.ODE.IsForwardSolution (N.linearization false P') (X c) := by
    intro t _
    have hu : HasDerivAt (u c) (N.modeMatrix P' n κ *ᵥ u c t) t := by
      have h1 : HasDerivAt (fun s : ℝ => Complex.exp (μ * s) * c)
          (Complex.exp (μ * t) * (μ * 1) * c) t :=
        (((hasDerivAt_id t).ofReal_comp.const_mul μ).cexp).mul_const c
      convert h1.smul_const w using 1
      simp only [u, Matrix.mulVec_smul, hμw, smul_smul]
      ring_nf
    have hW := N.hasDerivAt_planeWave P' κ n hu
    have hR := rePart.hasFDerivAt.comp_hasDerivAt t hW
    rw [← N.linearization_rePart] at hR
    exact hR
  have hsmall (c : ℂ) (hc : ‖c‖ = 1) : ‖X c 0 - 0‖ < r := by
    rw [sub_zero]
    refine lt_of_le_of_lt ?_ hwr
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun p => ?_
    refine (BoundedContinuousFunction.norm_le (norm_nonneg w)).2 fun z => ?_
    rw [rePart_apply, Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    simp only [u, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, one_mul, norm_mul, hc, norm_planeWave_apply, mul_one]
    exact norm_le_pi_norm w _
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hw0
  have hi' : 0 < ‖w i‖ := norm_pos_iff.2 hi
  have hlow (t : ℝ) (ht : 0 ≤ t) : ‖w i‖ ≤ ‖X 1 t‖ + ‖X (-Complex.I) t‖ := by
    have hX (c : ℂ) : X c t (finTwoEquiv i) 0 = (Complex.exp (μ * t) * c * w i).re := by
      simp [X, u, rePart_apply, planeWave_zero_apply]
    have hnorm (c : ℂ) : |(Complex.exp (μ * t) * c * w i).re| ≤ ‖X c t‖ := by
      rw [← hX, ← Real.norm_eq_abs]
      exact ((X c t (finTwoEquiv i)).norm_coe_le_norm 0).trans (norm_le_pi_norm (X c t) _)
    set e := Complex.exp (μ * t) * w i
    have he : ‖w i‖ ≤ ‖e‖ := by
      rw [norm_mul, Complex.norm_exp]
      have : (μ * t).re = μ.re * t := by simp
      rw [this]
      exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hre ht))
    have h1 := hnorm 1
    have h2 := hnorm (-Complex.I)
    rw [mul_one] at h1
    have h2' : (Complex.exp (μ * t) * -Complex.I * w i).re = e.im := by
      simp only [e]; simp [Complex.mul_re, Complex.mul_im]
    rw [h2'] at h2
    linarith [Complex.norm_le_abs_re_add_abs_im e]
  have hdec (c : ℂ) (hc : ‖c‖ = 1) (t : ℝ) (ht : 0 ≤ t) :
      ‖X c t‖ ≤ M * Real.exp (-(ω * t)) * ‖X c 0‖ := by
    simpa only [sub_zero] using hstab (X c) (hsol c) (hsmall c hc) t ht
  set C := ‖X 1 0‖ + ‖X (-Complex.I) 0‖
  have hlim : Tendsto (fun t : ℝ => M * Real.exp (-(ω * t)) * C) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hω)
    simpa using (h.const_mul M).mul_const C
  obtain ⟨t, ht0, htlt⟩ := ((eventually_ge_atTop 0).and
    (hlim.eventually (gt_mem_nhds hi'))).exists
  have := hlow t ht0
  have h1 := hdec 1 norm_one t ht0
  have h2 := hdec (-Complex.I) (by simp) t ht0
  nlinarith [Real.exp_pos (-(ω * t))]

/-- **Instability criterion.** For symmetric projections, if for some mode $n$ and wave number
$\kappa$ the point $\Gamma_n(\kappa^2) = (\varphi_n, \psi_n)$, the trace and determinant of the real
mode matrix, lies outside the open quadrant $\varphi \lt 0 \lt \psi$, the constant state is not
linearly stable. The source states instability when a curve $\Gamma_n$ leaves the quadrant on an
interval of $\eta$.

Source: K. Kolodina, J. Wyller, A. Oleynik, M. P. Sørensen, *Pattern formation in a
2-population homogenized neuronal network model*, Journal of Mathematical Neuroscience 11
(2021), article 9 (Section 4, the conclusion after (46)).
<https://doi.org/10.1186/s13408-021-00107-1> -/
theorem Circuit.not_isLinearlyStable_of_not_mem_quadrant (N : Circuit)
    (hN : ∀ q p, (N.kernel q p).IsSymmetric) (P' : Bool → ℝ) {n : ℤ} {κ : ℝ}
    (h : ¬((N.modeMatrixRe P' n κ).trace < 0 ∧ 0 < (N.modeMatrixRe P' n κ).det)) :
    ¬ N.IsLinearlyStable P' := by
  rw [← MathlibExt.Biology.Dynamics.PlanarStability.isHurwitz_iff_trace_neg_and_det_pos] at h
  simp only [Matrix.IsHurwitz, not_forall, not_lt] at h
  obtain ⟨μ, hμ, hre⟩ := h
  obtain ⟨v, hv, hμv⟩ :=
    (MathlibExt.Biology.Dynamics.PlanarStability.mem_spectrum_iff_exists_mulVec_eq_smul _ μ).1 hμ
  rw [N.map_modeMatrixRe hN] at hμv
  exact N.not_isLinearlyStable_of_eigenvector P' hv hμv hre

/-! ### Continuity, decay and finite bandwidth -/

private theorem Projection.continuous_shapeTransform (k : Projection) :
    Continuous k.shapeTransform :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
    k.integrable.ofReal

/-- Each microscopic coefficient $\hat\omega^{(n)}$ is continuous in the wave number.

Source: K. Kolodina, J. Wyller, A. Oleynik, M. P. Sørensen, *Pattern formation in a
2-population homogenized neuronal network model*, Journal of Mathematical Neuroscience 11
(2021), article 9 (Appendix B, Theorem 2).
<https://doi.org/10.1186/s13408-021-00107-1> -/
theorem Projection.continuous_mode (k : Projection) (n : ℤ) : Continuous (k.mode n) := by
  have hc : Continuous fun q : ℝ × UnitAddCircle =>
      fourier (-n) q.2 • k.shapeTransform (q.1 * k.scale q.2) :=
    ((fourier (-n)).continuous.comp continuous_snd).smul (k.continuous_shapeTransform.comp
      (continuous_fst.mul (k.scale.continuous.comp continuous_snd)))
  have h := continuous_parametric_integral_of_continuous (μ := AddCircle.haarAddCircle)
    (f := fun κ y => fourier (-n) y • k.shapeTransform (κ * k.scale y)) hc isCompact_univ
  have hmode : k.mode n = fun κ =>
      ∫ y, fourier (-n) y • k.shapeTransform (κ * k.scale y) ∂AddCircle.haarAddCircle := by
    funext κ
    simp [Projection.mode, fourierCoeff]
  rw [hmode]
  simpa only [Measure.restrict_univ] using h

/-- **Riemann–Lebesgue, uniformly in the microscopic mode.** For every $\varepsilon > 0$ there is
$K$ with $|\hat\omega^{(n)}(\kappa)| \le \varepsilon$ for every mode $n$ and every $|\kappa| \ge K$.

Source: K. Kolodina, J. Wyller, A. Oleynik, M. P. Sørensen, *Pattern formation in a
2-population homogenized neuronal network model*, Journal of Mathematical Neuroscience 11
(2021), article 9 (Appendix B, Theorem 2 and its proof).
<https://doi.org/10.1186/s13408-021-00107-1> -/
theorem Projection.exists_norm_mode_le (k : Projection) {ε : ℝ} (hε : 0 < ε) :
    ∃ K, ∀ n κ, K ≤ |κ| → ‖k.mode n κ‖ ≤ ε := by
  obtain ⟨y₀, -, hy₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    k.scale.continuous.continuousOn
  have hm := k.pos y₀
  have hRL := (Real.zero_at_infty_fourier (fun x : ℝ => (k.shape x : ℂ))).eventually
    (Metric.closedBall_mem_nhds 0 hε)
  rw [← Metric.cobounded_eq_cocompact, Filter.hasBasis_cobounded_norm.eventually_iff] at hRL
  obtain ⟨R, -, hR⟩ := hRL
  refine ⟨R / k.scale y₀, fun n κ hκ => ?_⟩
  have hbound (y : UnitAddCircle) : ‖fourier (-n) y • k.shapeTransform (κ * k.scale y)‖ ≤ ε := by
    rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
    have hy := hy₀ (mem_univ y)
    have hσ := k.pos y
    have hR' : R ≤ ‖κ * k.scale y‖ := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hσ]
      rw [div_le_iff₀ hm] at hκ
      exact hκ.trans (mul_le_mul_of_nonneg_left hy (abs_nonneg κ))
    simpa [Projection.shapeTransform] using hR hR'
  have h := norm_integral_le_of_norm_le_const (μ := AddCircle.haarAddCircle)
    (Filter.Eventually.of_forall hbound)
  simpa [Projection.mode, fourierCoeff] using h

/-- Each microscopic coefficient $\hat\omega^{(n)}(\kappa)$ tends to $0$ as $|\kappa| \to \infty$.

Source: K. Kolodina, J. Wyller, A. Oleynik, M. P. Sørensen, *Pattern formation in a
2-population homogenized neuronal network model*, Journal of Mathematical Neuroscience 11
(2021), article 9 (Appendix B, Theorem 2).
<https://doi.org/10.1186/s13408-021-00107-1> -/
theorem Projection.tendsto_mode_cocompact (k : Projection) (n : ℤ) :
    Tendsto (k.mode n) (cocompact ℝ) (𝓝 0) := by
  rw [← Metric.cobounded_eq_cocompact, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hK⟩ := k.exists_norm_mode_le (half_pos hε)
  rw [Filter.hasBasis_cobounded_norm.eventually_iff]
  refine ⟨K, trivial, fun κ hκ => ?_⟩
  rw [dist_zero_right]
  exact (hK n κ (by simpa [Real.norm_eq_abs] using hκ)).trans_lt (half_lt_self hε)

/-- Entries of the real mode matrix, in terms of the real parts of the microscopic coefficients.

Source: derived here. -/
theorem Circuit.modeMatrixRe_eq (N : Circuit) (P' : Bool → ℝ) (n : ℤ) (κ : ℝ) :
    N.modeMatrixRe P' n κ = !![-1 + P' false * ((N.kernel false false).mode n κ).re,
      -(P' true * ((N.kernel true false).mode n κ).re);
      N.tau⁻¹ * (P' false * ((N.kernel false true).mode n κ).re),
      -(N.tau⁻¹ * (1 + P' true * ((N.kernel true true).mode n κ).re))] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Circuit.modeMatrixRe, Circuit.modeMatrix, Circuit.stabilityMatrix, Complex.mul_re,
      Complex.inv_re, Complex.inv_im, Complex.normSq_ofReal]

/-- At wave number $0$ every point $\Gamma_n(0)$ with $n \ne 0$ is $(-1 - 1/\tau, 1/\tau)$, in the
open quadrant $\varphi \lt 0 \lt \psi$.

Source: K. Kolodina, J. Wyller, A. Oleynik, M. P. Sørensen, *Pattern formation in a
2-population homogenized neuronal network model*, Journal of Mathematical Neuroscience 11
(2021), article 9 (Section 4, (49)).
<https://doi.org/10.1186/s13408-021-00107-1> -/
theorem Circuit.modeMatrixRe_wave_zero (N : Circuit) (P' : Bool → ℝ) {n : ℤ} (hn : n ≠ 0) :
    (N.modeMatrixRe P' n 0).trace = -1 - N.tau⁻¹ ∧ (N.modeMatrixRe P' n 0).det = N.tau⁻¹ ∧
      (N.modeMatrixRe P' n 0).trace < 0 ∧ 0 < (N.modeMatrixRe P' n 0).det := by
  have h : (N.modeMatrixRe P' n 0).trace = -1 - N.tau⁻¹ ∧
      (N.modeMatrixRe P' n 0).det = N.tau⁻¹ := by
    rw [N.modeMatrixRe_eq, (N.kernel false false).mode_wave_zero,
      (N.kernel true false).mode_wave_zero, (N.kernel false true).mode_wave_zero,
      (N.kernel true true).mode_wave_zero]
    simp [hn, Matrix.trace_fin_two, Matrix.det_fin_two]
    ring
  have hτ : 0 < N.tau⁻¹ := inv_pos.2 N.tau_pos
  exact ⟨h.1, h.2, by rw [h.1]; linarith, by rw [h.2]; exact hτ⟩

/-- **Finite bandwidth.** There is a wave number $K$ such that, for every mode $n$ and every
$|\kappa| \ge K$, the real mode matrix has negative trace and positive determinant. For symmetric
projections these are the points $\Gamma_n(\kappa^2)$, so the gain band, the set of wave numbers at
which some $\Gamma_n$ leaves the open quadrant, is bounded. The source concludes finite bandwidth
under its moment condition (10), which is not assumed here.

Source: K. Kolodina, J. Wyller, A. Oleynik, M. P. Sørensen, *Pattern formation in a
2-population homogenized neuronal network model*, Journal of Mathematical Neuroscience 11
(2021), article 9 (Appendix B, opening paragraph and Theorem 2).
<https://doi.org/10.1186/s13408-021-00107-1> -/
theorem Circuit.exists_forall_mem_quadrant (N : Circuit) (P' : Bool → ℝ) :
    ∃ K, ∀ n κ, K ≤ |κ| →
      (N.modeMatrixRe P' n κ).trace < 0 ∧ 0 < (N.modeMatrixRe P' n κ).det := by
  set ε := 1 / (4 * (1 + |P' false| + |P' true|)) with hε_def
  have hε : 0 < ε := by positivity
  choose K hK using fun q p => (N.kernel q p).exists_norm_mode_le hε
  refine ⟨max (max (K false false) (K true false)) (max (K false true) (K true true)),
    fun n κ hκ => ?_⟩
  have hb (q p : Bool) : |((N.kernel q p).mode n κ).re| ≤ ε := by
    refine (Complex.abs_re_le_norm _).trans (hK q p n κ ?_)
    simp only [max_le_iff] at hκ
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hκ
    cases q <;> cases p <;> assumption
  have hP (q : Bool) : |P' q| * ε ≤ 1 / 4 := by
    rw [hε_def, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    cases q <;> nlinarith [abs_nonneg (P' false), abs_nonneg (P' true)]
  have hm (q p : Bool) (r : Bool) : |P' r * ((N.kernel q p).mode n κ).re| ≤ 1 / 4 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hb q p) (abs_nonneg _)).trans (hP r)
  have hx := abs_le.1 (hm false false false)
  have hy := abs_le.1 (hm true true true)
  have hu := abs_le.1 (hm true false true)
  have hw := abs_le.1 (hm false true false)
  have hτ : 0 < N.tau⁻¹ := inv_pos.2 N.tau_pos
  rw [N.modeMatrixRe_eq, Matrix.trace_fin_two_of, Matrix.det_fin_two_of]
  set x := P' false * ((N.kernel false false).mode n κ).re
  set y := P' true * ((N.kernel true true).mode n κ).re
  set u := P' true * ((N.kernel true false).mode n κ).re
  set w := P' false * ((N.kernel false true).mode n κ).re
  constructor
  · nlinarith
  · have h1 : 9 / 16 ≤ (1 - x) * (1 + y) := by nlinarith
    have h2 : -(1 / 16) ≤ u * w := by nlinarith
    have : (-1 + x) * -(N.tau⁻¹ * (1 + y)) - -u * (N.tau⁻¹ * w) =
        N.tau⁻¹ * ((1 - x) * (1 + y) + u * w) := by ring
    rw [this]
    exact mul_pos hτ (by linarith)

/-- In the translation-invariant limit, a constant footprint $\sigma \equiv s$, every microscopic
coefficient with $n \ne 0$ vanishes.

Source: K. Kolodina, J. Wyller, A. Oleynik, M. P. Sørensen, *Pattern formation in a
2-population homogenized neuronal network model*, Journal of Mathematical Neuroscience 11
(2021), article 9 (Section 4, (52)).
<https://doi.org/10.1186/s13408-021-00107-1> -/
theorem Projection.mode_eq_zero_of_scale_eq (k : Projection) {s : ℝ} (hs : ∀ y, k.scale y = s)
    {n : ℤ} (hn : n ≠ 0) (κ : ℝ) : k.mode n κ = 0 := by
  have h := congr_fun (fourierCoeff_const (T := 1) (k.shapeTransform (κ * s))) n
  simp only [Projection.mode, hs]
  rw [h, Pi.single_apply]
  simp [hn]

/-- **Translation-invariant limit.** If every footprint is constant, every mode matrix with
$n \ne 0$ is $A_n(\kappa) = \mathrm{diag}(-1, -1/\tau)$, at every wave number.

Source: K. Kolodina, J. Wyller, A. Oleynik, M. P. Sørensen, *Pattern formation in a
2-population homogenized neuronal network model*, Journal of Mathematical Neuroscience 11
(2021), article 9 (Section 4, (52)).
<https://doi.org/10.1186/s13408-021-00107-1> -/
theorem Circuit.modeMatrix_of_scale_eq (N : Circuit) (P' : Bool → ℝ)
    (hs : ∀ q p, ∃ s, ∀ y, (N.kernel q p).scale y = s) {n : ℤ} (hn : n ≠ 0) (κ : ℝ) :
    N.modeMatrix P' n κ = !![-1, 0; 0, -(N.tau : ℂ)⁻¹] := by
  have h (q p : Bool) : (N.kernel q p).mode n κ = 0 := by
    obtain ⟨s, hs'⟩ := hs q p
    exact (N.kernel q p).mode_eq_zero_of_scale_eq hs' hn κ
  simp [Circuit.modeMatrix, Circuit.stabilityMatrix, h]

/-! ### The linearization is the Fréchet derivative of the field -/

private theorem Projection.continuous_input (k : Projection) (a : Bool) (f : FiringLaw)
    (u : Site →ᵇ ℝ) : Continuous (k.input a f u) :=
  BddAbove.continuous_convolution_right_of_integrable (L := ContinuousLinearMap.mul ℝ ℝ)
    (μ := volume) (g := fun z => f.rate (u z))
    ⟨1, by
      rintro _ ⟨x, rfl⟩
      change ‖f.rate (u x)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (f.range _).1]
      exact (f.range _).2⟩
    (k.integrable_weight a) (f.lipschitz.continuous.comp u.continuous)

private theorem Projection.input_eq (k : Projection) (a : Bool) (f : FiringLaw) (u : Site →ᵇ ℝ)
    (z : Site) : k.input a f u z = ∫ w, k.weight a w * f.rate (u (z - w)) := rfl

private theorem Projection.integrable_weight_mul (k : Projection) (a : Bool) {g : Site → ℝ}
    (hg : Continuous g) {C : ℝ} (hC : ∀ w, |g w| ≤ C) :
    Integrable fun w => k.weight a w * g w := by
  refine ((k.integrable_weight a).mul_const C).mono'
    ((k.integrable_weight a).aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards with w
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (k.nonneg_weight a w)]
  exact mul_le_mul_of_nonneg_left (hC w) (k.nonneg_weight a w)

/-- Right-hand side of the homogenized field on pairs of real bounded continuous fields, $F(u)_p =
r_p\big(-u_p + \omega_{ep} \otimes\otimes P_e(u_e) - \omega_{ip} \otimes\otimes P_i(u_i)\big)$ with
rates $r_e = 1$ and $r_i = 1/\tau$, for the scaled kernels (`a = false`) or their lifted line
representatives (`a = true`).

Source: K. Kolodina, J. Wyller, A. Oleynik, M. P. Sørensen, *Pattern formation in a 2-population
homogenized neuronal network model*, Journal of Mathematical Neuroscience 11 (2021), article 9
(Section 1, (4) and (5); Section 4, (28)–(30)). <https://doi.org/10.1186/s13408-021-00107-1> -/
def Circuit.field (N : Circuit) (a : Bool) (u : Bool → Site →ᵇ ℝ) : Bool → Site →ᵇ ℝ :=
  fun p => N.speed p • (-u p + BoundedContinuousFunction.ofNormedAddCommGroup (N.drive a u p)
    (((N.kernel false p).continuous_input a _ _).sub ((N.kernel true p).continuous_input a _ _))
    1 fun z => by rw [Real.norm_eq_abs, abs_le]; exact N.drive_mem a u p z)

/-- Component $p$ of the field at the site $z$ is $r_p\big(-u_p(z) + D_p(z)\big)$, where $r_p$ is
the speed and $D_p$ the net input `N.drive a u p` of population $p$. -/
theorem Circuit.field_apply (N : Circuit) (a : Bool) (u : Bool → Site →ᵇ ℝ) (p : Bool)
    (z : Site) : N.field a u p z = N.speed p * (-u p z + N.drive a u p z) := by
  simp only [Circuit.field, FunLike.coe_smul, FunLike.coe_add, FunLike.coe_neg, Pi.smul_apply,
    Pi.add_apply, Pi.neg_apply, smul_eq_mul]
  rfl

private theorem Projection.input_remainder (k : Projection) (a : Bool) (f : FiringLaw)
    {v₀ P B : ℝ} (V : Site →ᵇ ℝ) (hR : ∀ w, |f.rate (v₀ + V w) - f.rate v₀ - P * V w| ≤ B)
    (z : Site) :
    |k.input a f (BoundedContinuousFunction.const Site v₀ + V) z -
      k.input a f (BoundedContinuousFunction.const Site v₀) z - P * k.convolve a V z| ≤ B := by
  have hA : Integrable fun w => k.weight a w * f.rate (v₀ + V (z - w)) :=
    k.integrable_weight_mul a (f.lipschitz.continuous.comp (continuous_const.add
      (V.continuous.comp (continuous_const.sub continuous_id)))) fun w => by
        rw [abs_of_nonneg (f.range _).1]; exact (f.range _).2
  have hB : Integrable fun w => k.weight a w * f.rate v₀ := (k.integrable_weight a).mul_const _
  have hC : Integrable fun w => k.weight a w * V (z - w) := k.integrable_weight_smul a V z
  rw [k.input_eq, k.input_eq, k.convolve_apply]
  simp only [FunLike.coe_add, Pi.add_apply, BoundedContinuousFunction.const_apply, smul_eq_mul]
  have hAB : Integrable fun w => k.weight a w * f.rate (v₀ + V (z - w)) -
      k.weight a w * f.rate v₀ := hA.sub hB
  have hPC : Integrable fun w => P * (k.weight a w * V (z - w)) := hC.const_mul P
  rw [← integral_sub hA hB, ← integral_const_mul, ← integral_sub hAB hPC, ← Real.norm_eq_abs]
  calc ‖∫ w, (k.weight a w * f.rate (v₀ + V (z - w)) - k.weight a w * f.rate v₀) -
        P * (k.weight a w * V (z - w))‖ ≤ ∫ w, k.weight a w * B := by
        refine norm_integral_le_of_norm_le ((k.integrable_weight a).mul_const _) ?_
        filter_upwards with w
        have : (k.weight a w * f.rate (v₀ + V (z - w)) - k.weight a w * f.rate v₀) -
            P * (k.weight a w * V (z - w)) =
            k.weight a w * (f.rate (v₀ + V (z - w)) - f.rate v₀ - P * V (z - w)) := by ring
        rw [this, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (k.nonneg_weight a w)]
        exact mul_le_mul_of_nonneg_left (hR _) (k.nonneg_weight a w)
    _ = B := by rw [integral_mul_const, k.weight_mass, one_mul]

/-- **The linearization is the Fréchet derivative of the field.** If each firing rate $P_q$ has
derivative $P'_q$ at $v_0$, the field is Fréchet differentiable in the sup norm at the constant
state $(v_0, v_0)$, with derivative the linearization with slopes $P'_e, P'_i$. The source states
this derivative without proof.

Source: K. Kolodina, J. Wyller, A. Oleynik, M. P. Sørensen, *Pattern formation in a
2-population homogenized neuronal network model*, Journal of Mathematical Neuroscience 11
(2021), article 9 (Section 4, (31) and (32)).
<https://doi.org/10.1186/s13408-021-00107-1> -/
theorem Circuit.hasFDerivAt_field (N : Circuit) (a : Bool) {v₀ : ℝ} {P' : Bool → ℝ}
    (hP : ∀ q, HasDerivAt (N.firing q).rate (P' q) v₀) :
    HasFDerivAt (N.field a) (N.linearization a P')
      fun _ => BoundedContinuousFunction.const Site v₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hτ : 0 < N.tau⁻¹ := inv_pos.2 N.tau_pos
  set ε := c / (2 * (1 + N.tau⁻¹)) with hε_def
  have hε : 0 < ε := by positivity
  have hd (q : Bool) : ∃ δ > 0, ∀ h : ℝ, |h| < δ →
      |(N.firing q).rate (v₀ + h) - (N.firing q).rate v₀ - P' q * h| ≤ ε * |h| := by
    have h1 := (hasDerivAt_iff_isLittleO_nhds_zero.1 (hP q))
    rw [Asymptotics.isLittleO_iff] at h1
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 (h1 hε)
    refine ⟨δ, hδ, fun h hh => ?_⟩
    have := hδ' (y := h) (by simpa [Real.dist_eq] using hh)
    simpa [Real.norm_eq_abs, smul_eq_mul, mul_comm] using this
  obtain ⟨δe, hδe, he⟩ := hd false
  obtain ⟨δi, hδi, hi⟩ := hd true
  filter_upwards [Metric.ball_mem_nhds (0 : Bool → Site →ᵇ ℝ) (lt_min hδe hδi)] with V hV
  rw [mem_ball_zero_iff] at hV
  have hVq (q : Bool) (w : Site) : |V q w| ≤ ‖V‖ := by
    rw [← Real.norm_eq_abs]
    exact ((V q).norm_coe_le_norm w).trans (norm_le_pi_norm V q)
  have hR (q : Bool) (hq : ∀ h : ℝ, |h| < min δe δi →
      |(N.firing q).rate (v₀ + h) - (N.firing q).rate v₀ - P' q * h| ≤ ε * |h|) (w : Site) :
      |(N.firing q).rate (v₀ + V q w) - (N.firing q).rate v₀ - P' q * V q w| ≤ ε * ‖V‖ :=
    (hq _ ((hVq q w).trans_lt hV)).trans (mul_le_mul_of_nonneg_left (hVq q w) hε.le)
  have hRe := hR false fun h hh => he h (hh.trans_le (min_le_left _ _))
  have hRi := hR true fun h hh => hi h (hh.trans_le (min_le_right _ _))
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => ?_
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun z => ?_
  have hspeed : 0 ≤ N.speed p ∧ N.speed p ≤ 1 + N.tau⁻¹ := by
    cases p <;> simp only [Circuit.speed, Bool.false_eq_true, ↓reduceIte] <;>
      constructor <;> linarith
  have h1 := (N.kernel false p).input_remainder a (N.firing false) (V false) hRe z
  have h2 := (N.kernel true p).input_remainder a (N.firing true) (V true) hRi z
  have heq : ((N.field a ((fun _ => BoundedContinuousFunction.const Site v₀) + V) -
      N.field a (fun _ => BoundedContinuousFunction.const Site v₀) -
      N.linearization a P' V) p) z =
      N.speed p * (((N.kernel false p).input a (N.firing false)
          (BoundedContinuousFunction.const Site v₀ + V false) z -
        (N.kernel false p).input a (N.firing false) (BoundedContinuousFunction.const Site v₀) z -
        P' false * (N.kernel false p).convolve a (V false) z) -
        ((N.kernel true p).input a (N.firing true)
          (BoundedContinuousFunction.const Site v₀ + V true) z -
        (N.kernel true p).input a (N.firing true) (BoundedContinuousFunction.const Site v₀) z -
        P' true * (N.kernel true p).convolve a (V true) z)) := by
    simp only [Pi.sub_apply, FunLike.coe_sub, Pi.add_apply, Circuit.field_apply,
      Circuit.linearization_apply, Circuit.drive, FunLike.coe_smul, FunLike.coe_add,
      FunLike.coe_neg, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
      BoundedContinuousFunction.const_apply]
    ring
  rw [heq, Real.norm_eq_abs, abs_mul, abs_of_nonneg hspeed.1]
  calc N.speed p * |_ - _| ≤ N.speed p * (ε * ‖V‖ + ε * ‖V‖) :=
        mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h1 h2)) hspeed.1
    _ ≤ (1 + N.tau⁻¹) * (ε * ‖V‖ + ε * ‖V‖) :=
        mul_le_mul_of_nonneg_right hspeed.2 (by positivity)
    _ = c * ‖V‖ := by
        have hD0 : (1 + N.tau⁻¹) ≠ 0 := by positivity
        rw [hε_def]
        generalize 1 + N.tau⁻¹ = D at hD0 ⊢
        field_simp
        ring

/-- **Weak modulation.** The microscopic coefficients depend continuously on the footprint,
uniformly in the mode and the wave number: for every $\varepsilon > 0$ there is $\delta > 0$ such
that every projection with the line density of $k_0$ and a footprint within $\delta$ of that of
$k_0$ has $|\hat\omega^{(n)}(\kappa) - \hat\omega_0^{(n)}(\kappa)| \le \varepsilon$ for all $n$ and
$\kappa$, where $\hat\omega_0^{(n)}$ are the coefficients of $k_0$.

Source: K. Kolodina, J. Wyller, A. Oleynik, M. P. Sørensen, *Pattern formation in a
2-population homogenized neuronal network model*, Journal of Mathematical Neuroscience 11
(2021), article 9 (Section 4, (53)).
<https://doi.org/10.1186/s13408-021-00107-1> -/
theorem Projection.exists_forall_norm_mode_sub_le (k₀ : Projection) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ k : Projection, k.shape = k₀.shape → (∀ y, |k.scale y - k₀.scale y| ≤ δ) →
      ∀ n κ, ‖k.mode n κ - k₀.mode n κ‖ ≤ ε := by
  obtain ⟨y₀, -, hy₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    k₀.scale.continuous.continuousOn
  have hm : 0 < k₀.scale y₀ := k₀.pos y₀
  have hRL := Real.zero_at_infty_fourier (fun x : ℝ => (k₀.shape x : ℂ))
  have hRL' := hRL.eventually (Metric.closedBall_mem_nhds 0 (half_pos hε))
  rw [← Metric.cobounded_eq_cocompact, Filter.hasBasis_cobounded_norm.eventually_iff] at hRL'
  obtain ⟨R₀, -, hR⟩ := hRL'
  have huc : UniformContinuous k₀.shapeTransform :=
    k₀.continuous_shapeTransform.uniformContinuous_of_tendsto_cocompact hRL
  obtain ⟨η, hη, hηc⟩ := Metric.uniformContinuous_iff.1 huc ε hε
  set K := 2 * max R₀ 0 / k₀.scale y₀ with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨min (k₀.scale y₀ / 2) (η / (K + 1)), by positivity, fun k hshape hclose n κ => ?_⟩
  have hpt (y : UnitAddCircle) :
      ‖k₀.shapeTransform (κ * k.scale y) - k₀.shapeTransform (κ * k₀.scale y)‖ ≤ ε := by
    have hδ := hclose y
    have hσ0 : k₀.scale y₀ ≤ k₀.scale y := hy₀ (mem_univ y)
    have hσ : k₀.scale y₀ / 2 ≤ k.scale y := by
      have h1 := (abs_le.1 hδ).1
      have h2 := min_le_left (k₀.scale y₀ / 2) (η / (K + 1))
      linarith
    by_cases hκ : K ≤ |κ|
    · have hKR : max R₀ 0 ≤ |κ| * (k₀.scale y₀ / 2) := by
        have := mul_le_mul_of_nonneg_right hκ (by positivity : 0 ≤ k₀.scale y₀ / 2)
        rw [hK] at this
        field_simp at this ⊢
        linarith
      have h1 : R₀ ≤ ‖κ * k.scale y‖ := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (k.pos y)]
        exact (le_max_left _ _).trans (hKR.trans (mul_le_mul_of_nonneg_left hσ (abs_nonneg κ)))
      have h2 : R₀ ≤ ‖κ * k₀.scale y‖ := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (k₀.pos y)]
        exact (le_max_left _ _).trans (hKR.trans (mul_le_mul_of_nonneg_left (by linarith)
          (abs_nonneg κ)))
      have e1 := hR h1
      have e2 := hR h2
      rw [dist_zero_right] at e1 e2
      calc _ ≤ ‖k₀.shapeTransform (κ * k.scale y)‖ + ‖k₀.shapeTransform (κ * k₀.scale y)‖ :=
            norm_sub_le _ _
        _ ≤ ε / 2 + ε / 2 := add_le_add (by simpa [Projection.shapeTransform] using e1)
            (by simpa [Projection.shapeTransform] using e2)
        _ = ε := by ring
    · push Not at hκ
      have hd : dist (κ * k.scale y) (κ * k₀.scale y) < η := by
        rw [Real.dist_eq, ← mul_sub, abs_mul]
        calc |κ| * |k.scale y - k₀.scale y| ≤ K * (η / (K + 1)) :=
              mul_le_mul hκ.le (hδ.trans (min_le_right _ _)) (abs_nonneg _) hK0
          _ < η := by
              rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
              nlinarith
      have := hηc hd
      rw [dist_eq_norm] at this
      exact this.le
  have hc (j : Projection) : Continuous fun y : UnitAddCircle =>
      fourier (-n) y • k₀.shapeTransform (κ * j.scale y) :=
    (fourier (-n)).continuous.smul (k₀.continuous_shapeTransform.comp
      (continuous_const.mul j.scale.continuous))
  have hi (j : Projection) := (hc j).integrable_of_hasCompactSupport
    (μ := AddCircle.haarAddCircle) (HasCompactSupport.of_compactSpace _)
  have hmode : k.mode n κ = fourierCoeff (fun y => k₀.shapeTransform (κ * k.scale y)) n := by
    simp only [Projection.mode, Projection.shapeTransform, hshape]
  rw [hmode, Projection.mode, fourierCoeff, fourierCoeff, ← integral_sub (hi k) (hi k₀)]
  refine (norm_integral_le_of_norm_le_const (C := ε)
    (Filter.Eventually.of_forall fun y => ?_)).trans ?_
  · rw [← smul_sub, norm_smul, fourier_apply, Circle.norm_coe, one_mul]
    exact hpt y
  · simp

end Domains.Biology.Neuroscience.HomogenizedField
