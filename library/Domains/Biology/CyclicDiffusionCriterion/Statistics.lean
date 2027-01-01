/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CyclicDiffusionCriterion.CompactTests
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Logarithmic statistics and the power Lyapunov test

All three kinds of test are scalar functions of an affine combination of the densities.
The offset is zero for total biomass and for a single species, and one for the power test.
-/

noncomputable section

namespace WantedExt.Biology.StochasticRockPaperScissorsWanted

open MeasureTheory Filter Topology Set Real
open scoped NNReal

/-- Affine biomass in the ambient variables, with offset `r` and weights `c`. -/
@[expose] public def mass (r : ℝ) (c : Ambient) (z : Ambient) := r + ∑ i, c i * z i

/-- Sum of the per-species drift contributions with weights `c`. -/
@[expose] public def massDrift (d : KolmogorovData) (c : Ambient) (x : State) :=
  ∑ i, c i * (x i : ℝ) * d.f i x

/-- Squared noise amplitude of the weighted biomass. -/
@[expose] public def massNoise (d : KolmogorovData) (c : Ambient) (x : State) :=
  ∑ i, ∑ j, covariance d i j * c i * c j * (x i : ℝ) * (x j : ℝ) * d.g i x * d.g j x

/-- Logarithmic drift for affine biomass at a point of positive mass. The displayed formula
uses real division also at zero. -/
@[expose] public def logDrift (d : KolmogorovData) (r : ℝ) (c : Ambient) (x : State) :=
  massDrift d c x / mass r c (coordinates x) -
    1 / 2 * massNoise d c x / mass r c (coordinates x) ^ 2

/-- Variance rate of the logarithm of affine biomass where the biomass is positive,
with value zero at zero mass. -/
@[expose] public def logNoise (d : KolmogorovData) (r : ℝ) (c : Ambient) (x : State) :=
  massNoise d c x / mass r c (coordinates x) ^ 2

/-- A power of the weighted biomass with offset one. -/
@[expose] public def weight (c : Ambient) (a : ℝ) (x : State) := mass 1 c (coordinates x) ^ a

variable {r : ℝ} {c : Ambient} {x : State}

/-- The affine biomass is twice continuously differentiable. -/
public theorem mass_smooth (r : ℝ) (c : Ambient) : ContDiff ℝ 2 (mass r c) := by
  unfold mass
  fun_prop

private theorem mass_partial (r : ℝ) (c z : Ambient) (i : Fin 3) :
    fderiv ℝ (mass r c) z (Pi.single i 1) = c i := by
  have h (j : Fin 3) (_ : j ∈ Finset.univ) : DifferentiableAt ℝ
      (fun w : Ambient => c j * w j) z := by fun_prop
  unfold mass
  rw [fderiv_const_add, fderiv_fun_sum h, sum_apply]
  have e (j : Fin 3) : fderiv ℝ (fun w : Ambient => c j * w j) z (Pi.single i 1) =
      c j * (Pi.single i 1 : Ambient) j := by
    rw [((hasFDerivAt_apply (𝕜 := ℝ) j z).const_mul (c j)).fderiv]
    rfl
  simp [e, Pi.single_apply]

private theorem scalar_test (d : KolmogorovData) (hx : 0 < mass r c (coordinates x))
    {f g : ℝ → ℝ} {b : ℝ} (h : ∀ u > 0, HasDerivAt f (g u) u)
    (h' : HasDerivAt g b (mass r c (coordinates x))) :
    let v := g (mass r c (coordinates x))
    generator d (f ∘ mass r c) x = v * massDrift d c x + b / 2 * massNoise d c x ∧
      varianceRate d (f ∘ mass r c) x = v ^ 2 * massNoise d c x := by
  intro v
  have hd := (mass_smooth r c).differentiable (by decide)
  have e (z : Ambient) (hz : 0 < mass r c z) (i : Fin 3) :
      fderiv ℝ (f ∘ mass r c) z (Pi.single i 1) = g (mass r c z) * c i := by
    rw [((h _ hz).comp_hasFDerivAt z (hd z).hasFDerivAt).fderiv, smul_apply, mass_partial]
    rfl
  let z := coordinates x
  have e' (i j : Fin 3) :
      fderiv ℝ (fun w => fderiv ℝ (f ∘ mass r c) w (Pi.single i 1)) z (Pi.single j 1) =
        b * c j * c i := by
    have he : (fun w => fderiv ℝ (f ∘ mass r c) w (Pi.single i 1)) =ᶠ[𝓝 z]
        fun w => (g ∘ mass r c) w * c i := by
      filter_upwards [(mass_smooth r c).continuous.continuousAt.eventually (lt_mem_nhds hx)]
        with w hw using e _ hw i
    rw [he.fderiv_eq, ((h'.comp_hasFDerivAt z (hd z).hasFDerivAt).mul_const (c i)).fderiv]
    simp only [smul_apply, smul_eq_mul, mass_partial]
    ring
  unfold z at e'
  constructor
  · unfold generator massDrift massNoise v
    simp only [e', e _ hx, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
  · unfold varianceRate massNoise v
    simp only [e _ hx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

/-- At positive affine biomass the logarithm has drift `logDrift` and variance rate
`logNoise` in the Kolmogorov model. -/
public theorem log_test (d : KolmogorovData) (hx : 0 < mass r c (coordinates x)) :
    generator d (log ∘ mass r c) x = logDrift d r c x ∧
      varianceRate d (log ∘ mass r c) x = logNoise d r c x := by
  have h := scalar_test d hx (fun u hu => hasDerivAt_log hu.ne') (hasDerivAt_inv hx.ne')
  rw [h.1, h.2]
  unfold logDrift logNoise
  constructor <;> ring

/-- At positive offset-one biomass, the drift of the power test with real exponent `a`
is `a` times the weight times the sum of the log drift and `a/2` times the log variance rate.
Its variance rate is the log variance rate times the square of `a` times the weight squared. -/
public theorem power_test (d : KolmogorovData) (a : ℝ) (hx : 0 < mass 1 c (coordinates x)) :
    let f := fun z => mass 1 c z ^ a
    generator d f x = a * weight c a x * (logDrift d 1 c x + a / 2 * logNoise d 1 c x) ∧
      varianceRate d f x = (a * weight c a x) ^ 2 * logNoise d 1 c x := by
  let u := mass 1 c (coordinates x)
  have h := scalar_test d hx (f := fun w => w ^ a) (g := fun w => a * w ^ (a - 1))
    (fun w hw => Real.hasDerivAt_rpow_const (Or.inl hw.ne'))
    ((Real.hasDerivAt_rpow_const (x := u) (p := a - 1) (Or.inl hx.ne')).const_mul a)
  intro f
  change generator d ((fun w : ℝ => w ^ a) ∘ mass 1 c) x = _ ∧
    varianceRate d ((fun w : ℝ => w ^ a) ∘ mass 1 c) x = _
  rw [h.1, h.2]
  unfold weight logDrift logNoise
  simp only [u, Real.rpow_sub_one hx.ne']
  constructor <;> ring

/-- The logarithm of species `i` has drift equal to its corrected growth rate when the
species is present. Its variance rate is the corresponding diagonal noise entry. -/
public theorem coordinate_test (d : KolmogorovData) (i : Fin 3) (hx : 0 < x i) :
    generator d (fun z => log (z i)) x = correctedGrowth d i x ∧
      varianceRate d (fun z => log (z i)) x = covariance d i i * d.g i x ^ 2 := by
  let c : Ambient := Pi.single i 1
  have hm (z : Ambient) : mass 0 c z = z i := by simp [mass, c, Pi.single_apply]
  have hp : 0 < mass 0 c (coordinates x) := by rw [hm]; exact NNReal.coe_pos.mpr hx
  have hd : massDrift d c x = (x i : ℝ) * d.f i x := by
    simp [massDrift, c, Pi.single_apply]
  have hn : massNoise d c x = covariance d i i * (x i : ℝ) * x i * d.g i x * d.g i x := by
    simp [massNoise, c, Pi.single_apply]
  have h := log_test d hp
  simp only [Function.comp_def, hm, logDrift, logNoise, hd, hn, coordinates] at h
  rw [h.1, h.2, correctedGrowth]
  have hxi := (NNReal.coe_pos.mpr hx).ne'
  constructor <;> field_simp

/-- At a state of positive total biomass, the logarithmic drift of total biomass dominates
the average of the corrected growth rates weighted by relative abundance. -/
public theorem total_lower (d : KolmogorovData) (hx : 0 < ∑ i, (x i : ℝ)) :
    (∑ i, (x i : ℝ) * correctedGrowth d i x) / (∑ i, (x i : ℝ)) ≤ logDrift d 0 1 x := by
  let v (i : Fin 3) := covariance d i i * d.g i x ^ 2
  have h (i j : Fin 3) : covariance d i j * d.g i x * d.g j x ≤ (v i + v j) / 2 := by
    simp only [v, covariance, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
      ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_le_sum fun k _ => ?_
    linarith [sq_nonneg (d.Γ k i * d.g i x - d.Γ k j * d.g j x)]
  let t := ∑ i, (x i : ℝ)
  let u := ∑ i, (x i : ℝ) * v i
  have hn : massNoise d 1 x ≤ t * u := by
    calc
      _ ≤ ∑ i, ∑ j, ((x i : ℝ) * (x j : ℝ) * v j + (x i : ℝ) * v i * (x j : ℝ)) / 2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [Pi.one_apply, Pi.one_apply]
        linarith [mul_le_mul_of_nonneg_left (h i j) (by positivity : 0 ≤ (x i : ℝ) * (x j : ℝ))]
      _ = (t * u + u * t) / 2 := by
        unfold t u
        simp only [Finset.sum_mul, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      _ = _ := by ring
  have e : (∑ i, (x i : ℝ) * correctedGrowth d i x) = massDrift d 1 x - u / 2 := by
    simp only [u, v, correctedGrowth, massDrift, Pi.one_apply, Finset.sum_div,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hm : mass 0 1 (coordinates x) = t := by simp [mass, coordinates, t]
  rw [e, logDrift, hm]
  change (massDrift d 1 x - u / 2) / t ≤ massDrift d 1 x / t - 1 / 2 * massNoise d 1 x / t ^ 2
  have ht : 0 < t := hx
  field_simp
  linarith

end WantedExt.Biology.StochasticRockPaperScissorsWanted
