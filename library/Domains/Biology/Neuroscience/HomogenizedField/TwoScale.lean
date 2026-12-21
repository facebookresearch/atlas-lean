/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Two-scale connectivity on the line times the unit circle

A positive continuous periodic footprint dilates a nonnegative Borel probability density on the
line. At Lebesgue-almost every position its phase slice is integrable for Haar probability on the
unit circle. The line kernel is that average where the slice is integrable and zero otherwise.
The scaled kernel and the lift of this representative both have product-measure mass one.
Each firing input is nonnegative, but their excitatory-minus-inhibitory difference can be negative.

Source: K. Kolodina et al., *Pattern formation in a 2-population homogenized neuronal network
model* (2021), equations (4)–(13), (15)–(16) and Appendix A, Lemma 1.
<https://doi.org/10.1186/s13408-021-00107-1>
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BoundedContinuousFunction NNReal

namespace Domains.Biology.Neuroscience.HomogenizedField

/-- Macroscopic position on the real line and microscopic phase modulo one. -/
abbrev Site := ℝ × UnitAddCircle

private local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨by rw [AddCircle.measure_univ, ENNReal.ofReal_one]⟩

/-- Data for one projection: a nonnegative measurable Lebesgue density of mass one and a
strictly positive continuous scale on the unit circle. No moment or smoothness bound is needed. -/
structure Projection where
  shape : ℝ → ℝ
  measurable : Measurable shape
  nonneg : ∀ x, 0 ≤ shape x
  integrable : Integrable shape
  mass : ∫ x, shape x = 1
  scale : C(UnitAddCircle, ℝ)
  pos : ∀ y, 0 < scale y

/-- A nonnegative unit-mass line density dilated by a positive continuous unit-circle footprint:
`Φ(x/σ(y))/σ(y)` at displacement `(x,y)`. -/
def Projection.kernel (k : Projection) (z : Site) : ℝ :=
  k.shape (z.1 / k.scale z.2) / k.scale z.2

private theorem Projection.slice_integrable (k : Projection) (y : UnitAddCircle) :
    Integrable (fun x : ℝ => k.kernel (x, y)) :=
  (k.integrable.comp_div (k.pos y).ne').div_const (k.scale y)

/-- Each positive dilation of the nonnegative mass-one line density has Lebesgue integral one,
with the reciprocal footprint factor included. -/
theorem Projection.slice_mass (k : Projection) (y : UnitAddCircle) :
    ∫ x : ℝ, k.kernel (x, y) = 1 := by
  simp [kernel, integral_div, Measure.integral_comp_div, abs_of_pos (k.pos y), k.mass,
    (k.pos y).ne']

private theorem Projection.kernel_nonneg (k : Projection) (z : Site) : 0 ≤ k.kernel z :=
  div_nonneg (k.nonneg _) (k.pos _).le

/-- A nonnegative integrable unit-mass Borel line density dilated by a positive continuous
unit-circle footprint is integrable for Lebesgue times probability Haar. No common pointwise
majorant for its slices is assumed. -/
theorem Projection.integrable_kernel (k : Projection) : Integrable k.kernel := by
  have h : Measurable k.kernel := (k.measurable.comp (measurable_fst.div
    (k.scale.continuous.measurable.comp measurable_snd))).div
      (k.scale.continuous.measurable.comp measurable_snd)
  apply (integrable_prod_iff' h.aestronglyMeasurable).2
  refine ⟨.of_forall k.slice_integrable, ?_⟩
  simpa only [Real.norm_eq_abs, abs_of_nonneg (k.kernel_nonneg _), k.slice_mass] using
    (integrable_const (μ := (volume : Measure UnitAddCircle)) (1 : ℝ))

/-- A nonnegative mass-one Borel line density, dilated by a positive continuous unit-circle
footprint and divided by the same scale, has Lebesgue × Haar probability integral one. -/
theorem Projection.kernel_mass (k : Projection) : ∫ z, k.kernel z = 1 := by
  rw [Measure.volume_eq_prod, integral_prod_symm _ k.integrable_kernel]
  simp [k.slice_mass]

/-- Real-valued representative of the unit-circle Haar average at displacement `x`. The phase
slice `y ↦ k.kernel (x,y)` is integrable for Lebesgue-almost every `x`, by product integrability.
Where it is integrable, `mean x` is its finite average; on a nonintegrable slice it is zero by the
Bochner integral convention. In contrast, the line slice at each fixed phase has mass one. -/
def Projection.mean (k : Projection) (x : ℝ) : ℝ := ∫ y : UnitAddCircle, k.kernel (x, y)

/-- Choose the scaled kernel or, when `averaged = true`, lift its line representative constantly
in phase. The representative is the Haar probability average on each integrable phase slice
(Lebesgue-almost every displacement), and zero on nonintegrable slices. -/
def Projection.weight (k : Projection) (averaged : Bool) (z : Site) : ℝ :=
  if averaged then k.mean z.1 else k.kernel z

private theorem Projection.mean_integrable (k : Projection) : Integrable k.mean :=
  k.integrable_kernel.integral_prod_left

/-- The line representative of a scaled nonnegative unit-mass density has Lebesgue integral one.
It is the unit-circle Haar probability average at Lebesgue-almost every displacement and zero on
nonintegrable phase slices; those exceptional values do not affect its mass. -/
theorem Projection.mean_mass (k : Projection) : ∫ x, k.mean x = 1 :=
  (integral_prod _ k.integrable_kernel).symm.trans k.kernel_mass

private theorem Projection.weight_integrable (k : Projection) (a : Bool) :
    Integrable (k.weight a) := by
  cases a
  · exact k.integrable_kernel
  · exact k.mean_integrable.comp_fst volume

private theorem Projection.weight_nonneg (k : Projection) (a : Bool) (z : Site) :
    0 ≤ k.weight a z := by
  cases a
  · exact k.kernel_nonneg z
  · exact integral_nonneg fun y => k.kernel_nonneg (z.1, y)

/-- Dilate a nonnegative mass-one line density by a positive continuous unit-circle footprint.
The resulting kernel and its lifted line representative both integrate to one for Lebesgue times
Haar probability. The representative averages integrable phase slices and is zero on the null set
of displacements with nonintegrable slices. -/
theorem Projection.weight_mass (k : Projection) (a : Bool) : ∫ z, k.weight a z = 1 := by
  cases a
  · exact k.kernel_mass
  · rw [Measure.volume_eq_prod, integral_prod _ (k.weight_integrable true)]
    simpa [weight] using k.mean_mass

/-- Product-measure L¹ distance from the scaled kernel to the lift of its line representative:
the Haar probability average on integrable phase slices, zero on nonintegrable slices. Changing
the representative on a Lebesgue-null set of displacements does not change this distance. -/
def Projection.error (k : Projection) : ℝ := ∫ z : Site, |k.kernel z - k.mean z.1|

/-- Firing law for one population: a continuous thresholded rate with values in `[0,1]` and a
specified Lipschitz bound. The input of the law is the membrane potential itself. -/
structure FiringLaw where
  rate : ℝ → ℝ
  range : ∀ v, rate v ∈ Icc 0 1
  slope : ℝ≥0
  lipschitz : LipschitzWith slope rate

/-- A sigmoid into `[0,1]` with Lipschitz bound `L`, evaluated at `β (v − θ)`, gives a rate
in `[0,1]` with Lipschitz bound `β L` for nonnegative steepness `β` and real threshold `θ`. -/
def FiringLaw.ofSigmoid (S : ℝ → ℝ) (L β : ℝ≥0) (θ : ℝ) (h : ∀ x, S x ∈ Icc 0 1)
    (hL : LipschitzWith L S) : FiringLaw where
  rate v := S (β * (v - θ))
  range _ := h _
  slope := β * L
  lipschitz := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    calc
      _ ≤ (L : ℝ) * dist ((β : ℝ) * (u - θ)) (β * (v - θ)) := hL.dist_le_mul _ _
      _ = _ := by simp only [Real.dist_eq, ← mul_sub, sub_sub_sub_cancel_right, abs_mul,
          abs_of_nonneg (NNReal.coe_nonneg β), NNReal.coe_mul]; ring

/-- A differentiable sigmoid into `[0,1]` with nonnegative bounded derivative gives the
thresholded law in (6)–(7) with slope bound `β sup S'`, for nonnegative steepness `β`.
The gain is taken before evaluating the sigmoid, not on its output. -/
def FiringLaw.ofDerivative (S : ℝ → ℝ) (β : ℝ≥0) (θ : ℝ) (h : ∀ x, S x ∈ Icc 0 1)
    (hd : Differentiable ℝ S) (hn : ∀ x, 0 ≤ deriv S x) (hb : BddAbove (Set.range (deriv S))) :
    FiringLaw :=
  FiringLaw.ofSigmoid S ⟨sSup (Set.range (deriv S)),
    (hn 0).trans (le_csSup hb (mem_range_self 0))⟩ β θ h <|
    lipschitzWith_of_nnNorm_deriv_le hd fun x => by
      change |deriv S x| ≤ sSup (Set.range (deriv S))
      rw [abs_of_nonneg (hn x)]
      exact le_csSup hb (mem_range_self x)

/-- Convolve the firing rate with the scaled kernel or its lifted line representative, in
displacement coordinates on the line times the unit circle. The representative is the Haar
probability average at almost every displacement and zero on nonintegrable phase slices. -/
def Projection.input (k : Projection) (a : Bool) (f : FiringLaw) (u : Site →ᵇ ℝ) : Site → ℝ :=
  convolution (k.weight a) (fun z => f.rate (u z)) (ContinuousLinearMap.mul ℝ ℝ) volume

private theorem Projection.input_integrable (k : Projection) (a : Bool) (f : FiringLaw)
    (u : Site →ᵇ ℝ) (z : Site) :
    Integrable (fun w => k.weight a w * f.rate (u (z - w))) := by
  have hc : Continuous (fun w => f.rate (u (z - w))) :=
    f.lipschitz.continuous.comp (u.continuous.comp (continuous_const.sub continuous_id))
  apply (k.weight_integrable a).mono'
    ((k.weight_integrable a).aestronglyMeasurable.mul hc.aestronglyMeasurable)
  filter_upwards with w
  change ‖k.weight a w * f.rate (u (z - w))‖ ≤ k.weight a w
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (f.range _).1, abs_of_nonneg (k.weight_nonneg a w)]
  exact mul_le_of_le_one_right (k.weight_nonneg a w) (f.range _).2

/-- A rate taking values in `[0,1]` gives an input in `[0,1]` for both nonnegative mass-one
kernels: the scaled kernel and the lift of its Haar-mean representative. The latter uses zero on
the Lebesgue-null set of displacements with nonintegrable phase slices. -/
theorem Projection.input_mem (k : Projection) (a : Bool) (f : FiringLaw) (u : Site →ᵇ ℝ)
    (z : Site) : k.input a f u z ∈ Icc 0 1 := by
  change (∫ w, k.weight a w * f.rate (u (z - w))) ∈ Icc 0 1
  exact ⟨integral_nonneg fun w => mul_nonneg (k.weight_nonneg a w) (f.range _).1,
    (integral_mono (k.input_integrable a f u z) (k.weight_integrable a)
      fun w => mul_le_of_le_one_right (k.weight_nonneg a w) (f.range _).2).trans_eq
        (k.weight_mass a)⟩

/-- A line potential lifted to the two-scale space without dependence on the phase. -/
def liftLine (v : ℝ →ᵇ ℝ) : Site →ᵇ ℝ := v.compContinuous ⟨Prod.fst, continuous_fst⟩

/-- For a bounded continuous line potential lifted independently of phase, the input with the
lifted line kernel equals the ordinary line convolution at every site. Both use the same kernel:
the Haar probability average on integrable phase slices (almost every displacement), zero on the
nonintegrable ones. The convolution identity is pointwise; the slice-integrability claim is not. -/
theorem Projection.mean_input_lift (k : Projection) (f : FiringLaw) (v : ℝ →ᵇ ℝ) (z : Site) :
    k.input true f (liftLine v) z =
      convolution k.mean (fun x => f.rate (v x)) (ContinuousLinearMap.mul ℝ ℝ) volume z.1 := by
  change (∫ w : Site, k.mean w.1 * f.rate (v (z.1 - w.1))) = _
  have hi : Integrable (fun w : Site => k.mean w.1 * f.rate (v (z.1 - w.1))) :=
    k.input_integrable true f (liftLine v) z
  rw [Measure.volume_eq_prod, integral_prod _ hi]
  simp [convolution_mul]

/-- In source-position coordinates, evaluate the scaled kernel or its lifted line representative
at `(x − x', y − y')` and integrate with Lebesgue times unit-circle Haar probability. The line
representative is the Haar mean almost everywhere and zero on nonintegrable phase slices. -/
theorem Projection.input_source_coordinates (k : Projection) (a : Bool) (f : FiringLaw)
    (u : Site →ᵇ ℝ) (z : Site) :
    k.input a f u z = ∫ w, k.weight a (z - w) * f.rate (u w) := by
  let μ := (volume : Measure ℝ).prod (volume : Measure UnitAddCircle)
  let : μ.IsNegInvariant := ⟨((Measure.measurePreserving_neg (volume : Measure ℝ)).prod
    (Measure.measurePreserving_neg (volume : Measure UnitAddCircle))).map_eq⟩
  exact convolution_mul_swap (μ := μ)

/-- At every site the absolute input difference is at most the product L¹ kernel error plus the
rate's Lipschitz bound times the sup distance of the bounded continuous potentials. The rate lies
in `[0,1]` and both nonnegative kernels have mass one. The comparison kernel lifts the Haar mean
on integrable phase slices (almost every displacement), using zero on nonintegrable slices.
Kolodina et al., Appendix A, Lemma 1. -/
theorem Projection.input_difference (k : Projection) (f : FiringLaw) (u v : Site →ᵇ ℝ)
    (z : Site) : |k.input false f u z - k.input true f v z| ≤
      k.error + f.slope * dist u v := by
  let c : ℝ := f.slope * dist u v
  have hE : Integrable (fun w => |k.weight false w - k.weight true w|) :=
    ((k.weight_integrable false).sub (k.weight_integrable true)).abs
  have hM := (k.weight_integrable true).mul_const c
  change |(∫ w, k.weight false w * f.rate (u (z - w))) -
    ∫ w, k.weight true w * f.rate (v (z - w))| ≤ _
  rw [← integral_sub (k.input_integrable false f u z) (k.input_integrable true f v z)]
  calc
    _ ≤ ∫ w, |k.weight false w - k.weight true w| + k.weight true w * c := by
      rw [← Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le (g := fun w => |k.weight false w - k.weight true w| +
        k.weight true w * c) (hE.add hM)
      filter_upwards with w
      let A := k.weight false w
      let B := k.weight true w
      let U := f.rate (u (z - w))
      let V := f.rate (v (z - w))
      change |A * U - B * V| ≤ |A - B| + B * c
      have h : |U - V| ≤ c := (f.lipschitz.dist_le_mul _ _).trans
        (mul_le_mul_of_nonneg_left (BoundedContinuousFunction.dist_coe_le_dist (z - w))
          f.slope.coe_nonneg)
      calc
        _ = |(A - B) * U + B * (U - V)| := by ring_nf
        _ ≤ |(A - B) * U| + |B * (U - V)| := abs_add_le _ _
        _ ≤ _ := by
          rw [abs_mul, abs_mul, abs_of_nonneg (f.range _).1, abs_of_nonneg (k.weight_nonneg true w)]
          exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (f.range _).2)
            (mul_le_mul_of_nonneg_left h (k.weight_nonneg true w))
    _ = _ := by rw [integral_add hE hM, integral_mul_const, k.weight_mass, one_mul]; rfl

end Domains.Biology.Neuroscience.HomogenizedField
