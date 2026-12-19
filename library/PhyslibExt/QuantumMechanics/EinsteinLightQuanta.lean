/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.Basic
public import Physlib.StatisticalMechanics.BoltzmannConstant

/-!
# Einstein's 1905 light-quanta argument

The zero-normalized Wien entropy integral and the full-transfer photoelectric model.

## i. Overview

The entropy and relative-weight results concern a global analytic model, on the parameter
domains stated in each declaration. Interpreting this model as physical radiation additionally
requires the low-density regime where Wien's approximation applies (§§4 and 6).
Writing `A = α * ν ^ 3`, the explicit Wien model equality at temperature `T > 0` is
`ρ = A * Real.exp (-(h * ν) / (kB * T))`. It implies `0 < ρ < A`, a necessary model
condition which does not certify approximation accuracy. At `ρ = A` the analytic inverse
temperature is zero; above it the inverse temperature is negative.

The density integral is oriented and normalized at zero. Its integrand's assigned value at
zero is zero because `Real.log 0 = 0`. Negative-density values use the even extension of
`Real.log`. These zero/negative analytic extension values are not positive-temperature
radiation states of the postulated model and have no asserted physical interpretation.

The band model uses the fixed finite bandwidth `δ`, representing Einstein's `dν`, and density
`ρ = E / (V * δ)`. Physical use requires a narrow band and an applicable positive-temperature
Wien state. A physical comparison of two volumes requires those conditions at both states;
`E / (V * δ) < A` and `E / (V₀ * δ) < A` alone are not accuracy criteria.
No precise experimental validity cutoff is asserted.

Write `kB = R/N` and `h = kB * β` for the historical constants. Physical interpretation
requires consistent units; the scalar functions do not enforce dimensions. The positive-real
`h` parameter and the `BoltzmannConstant` parameter are model inputs. The canonical Planck
constant test with `kB = 1` is a type/API compatibility check, not empirical SI calibration.
Boltzmann's entropy/relative-weight principle is a physical premise, and `E = n * h * ν` is a
conditional integer-energy assumption. General volume comparisons give a relative weight,
not a constructed event probability. The independent-quanta analogy is conditional on the
physical Wien regime; no microscopic independent-particle ensemble is constructed.

The separate full-transfer photoelectric model postulates that one quantum transfers its
entire energy `h * ν` to one surface electron, with a fixed nonnegative work function and no
additional loss for the maximal outgoing energy. Stopping voltage uses a positive charge
magnitude. The resulting balances express energetic feasibility, not an emission rate.
The entropy results do not establish this transfer postulate, intensity independence,
fluorescence, or the partial-transfer alternative.

## ii. Key results

* `wienEntropyDensity_eq`: integration of the inverted Wien law
* `wien_entropy_volume_change`: the fixed-energy entropy change
* `boltzmann_weight`: the relative statistical weight from Boltzmann's relation
* `photoelectric_threshold`: existence of nonnegative kinetic energy
* `existsUnique_stoppingPotential`: the nonnegative stopping voltage

## iii. Table of contents

* A. Wien inversion and zero-normalized entropy
* B. Band energy and volume dependence
* C. Boltzmann relative weight
* D. Full-transfer photoelectric model

## iv. References

* A. Einstein, "Über einen die Erzeugung und Verwandlung des Lichtes betreffenden
  heuristischen Gesichtspunkt", Annalen der Physik 17 (1905), 132-148,
  §§3-6 and §8, https://doi.org/10.1002/andp.19053220607
-/

@[expose] public section

namespace EinsteinLightQuanta

open Real

/-! ## A. Wien inversion and zero-normalized entropy -/

/-- For positive scalar values `kB`, `h`, `α`, `ν` and real `ρ`, set `A = α * ν ^ 3` and
`φ(r) = wienEntropyDensity kB h α ν r`. Its oriented Lebesgue-integral definition is
`φ(ρ) = ∫ x in 0..ρ, -(kB / (h * ν)) * Real.log (x / A)`.
The totalized integrand is zero at `x = 0`, since `Real.log 0 = 0`.
The resulting values are `φ(0) = 0` and `φ(ρ) = -φ(|ρ|)` for `ρ < 0`, using the even real log. -/
noncomputable def wienEntropyDensity (kB : BoltzmannConstant)
    (h α ν : {x : ℝ // 0 < x}) (ρ : ℝ) : ℝ :=
  ∫ x in 0..ρ, -((kB : ℝ) / ((h : ℝ) * ν)) * log (x / ((α : ℝ) * (ν : ℝ) ^ 3))

/-- For positive scalar values `kB`, `h`, `α`, `ν`, the analytic normalization is
`wienEntropyDensity kB h α ν 0 = 0` (§3). -/
@[simp] lemma wienEntropyDensity_zero (kB : BoltzmannConstant)
    (h α ν : {x : ℝ // 0 < x}) : wienEntropyDensity kB h α ν 0 = 0 := by
  simp [wienEntropyDensity]

/-- For positive scalar values `kB`, `h`, `α`, `ν`, `ρ`, set `A = α * ν ^ 3`.
The function `f(x) = -(kB / (h * ν)) * Real.log (x / A)` is Lebesgue interval-integrable
between `0` and `ρ`, despite its logarithmic singularity near zero. Its assigned value is
`f(0) = 0` because `Real.log 0 = 0`. -/
lemma intervalIntegrable_wienInverseTemperature (kB : BoltzmannConstant)
    (h α ν ρ : {x : ℝ // 0 < x}) :
    IntervalIntegrable
      (fun x => -((kB : ℝ) / ((h : ℝ) * ν)) *
        log (x / ((α : ℝ) * (ν : ℝ) ^ 3))) MeasureTheory.volume 0 (ρ : ℝ) := by
  let A := (α : ℝ) * (ν : ℝ) ^ 3
  have ha : A ≠ 0 := ne_of_gt (mul_pos α.property (pow_pos ν.property 3))
  have hl := (intervalIntegral.intervalIntegrable_log' (a := 0) (b := (ρ : ℝ) / A)).comp_mul_right
    (c := A⁻¹)
  have hlog : IntervalIntegrable (fun x => log (x / A)) MeasureTheory.volume 0 (ρ : ℝ) := by
    simpa only [div_inv_eq_mul, zero_mul, inv_inv, div_mul_cancel₀ _ ha,
      div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ ha, mul_one] using hl
  exact hlog.const_mul _

/-- For positive scalar values `kB`, `h`, `α`, `ν`, `ρ`, set `A = α * ν ^ 3`.
The analytic density model satisfies
`wienEntropyDensity kB h α ν ρ = -(kB * ρ / (h * ν)) * (Real.log (ρ / A) - 1)` (§4). -/
lemma wienEntropyDensity_eq (kB : BoltzmannConstant)
    (h α ν ρ : {x : ℝ // 0 < x}) :
    wienEntropyDensity kB h α ν ρ =
      -((kB : ℝ) * ρ / ((h : ℝ) * ν)) *
        (log ((ρ : ℝ) / ((α : ℝ) * (ν : ℝ) ^ 3)) - 1) := by
  have ha : (α : ℝ) * (ν : ℝ) ^ 3 ≠ 0 :=
    ne_of_gt (mul_pos α.property (pow_pos ν.property 3))
  unfold wienEntropyDensity
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div log ha]
  simp only [zero_div, smul_eq_mul, integral_log_from_zero]
  field_simp [ne_of_gt h.property, ne_of_gt α.property, ne_of_gt ν.property]

/-- For positive scalar values `kB`, `h`, `α`, `ν`, `T`, `ρ`, set `A = α * ν ^ 3`.
Assume the Wien model equality `ρ = A * Real.exp (-(h * ν) / (kB * T))`.
Then `1 / T = -(kB / (h * ν)) * Real.log (ρ / A)` (§4). -/
lemma wien_inverse_temperature (kB : BoltzmannConstant)
    (h α ν T ρ : {x : ℝ // 0 < x})
    (hWien : (ρ : ℝ) = (α : ℝ) * (ν : ℝ) ^ 3 *
      exp (-((h : ℝ) * ν) / ((kB : ℝ) * T))) :
    1 / (T : ℝ) = -((kB : ℝ) / ((h : ℝ) * ν)) *
      log ((ρ : ℝ) / ((α : ℝ) * (ν : ℝ) ^ 3)) := by
  have ha : (α : ℝ) * (ν : ℝ) ^ 3 ≠ 0 :=
    ne_of_gt (mul_pos α.property (pow_pos ν.property 3))
  rw [hWien, mul_div_cancel_left₀ _ ha, log_exp]
  field_simp [ne_of_gt h.property, ne_of_gt ν.property,
    ne_of_gt T.property, kB.val_ne_zero]

/-- For positive scalar values `kB`, `h`, `α`, `ν`, `T`, `ρ`, set `A = α * ν ^ 3`.
The Wien model equality `ρ = A * Real.exp (-(h * ν) / (kB * T))` implies `ρ < A`. -/
lemma wien_density_lt_prefactor (kB : BoltzmannConstant)
    (h α ν T ρ : {x : ℝ // 0 < x})
    (hWien : (ρ : ℝ) = (α : ℝ) * (ν : ℝ) ^ 3 *
      exp (-((h : ℝ) * ν) / ((kB : ℝ) * T))) :
    (ρ : ℝ) < (α : ℝ) * (ν : ℝ) ^ 3 := by
  have ha : 0 < (α : ℝ) * (ν : ℝ) ^ 3 := mul_pos α.property (pow_pos ν.property 3)
  have he : -((h : ℝ) * ν) / ((kB : ℝ) * T) < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos h.property ν.property))
      (mul_pos kB.pos T.property)
  rw [hWien]
  simpa only [mul_one] using mul_lt_mul_of_pos_left (exp_lt_one_iff.mpr he) ha

/-- For positive scalar values `kB`, `h`, `α`, `ν`, `ρ`, set `A = α * ν ^ 3` and
`φ(r) = wienEntropyDensity kB h α ν r`. This analytic function is differentiable at `ρ` with
`φ'(ρ) = -(kB / (h * ν)) * Real.log (ρ / A)`. The zero-density point is excluded. -/
lemma hasDerivAt_wienEntropyDensity (kB : BoltzmannConstant)
    (h α ν ρ : {x : ℝ // 0 < x}) :
    HasDerivAt (wienEntropyDensity kB h α ν)
      (-((kB : ℝ) / ((h : ℝ) * ν)) *
        log ((ρ : ℝ) / ((α : ℝ) * (ν : ℝ) ^ 3))) ρ := by
  let C := (kB : ℝ) / ((h : ℝ) * ν)
  let A := (α : ℝ) * (ν : ℝ) ^ 3
  have ha : A ≠ 0 := ne_of_gt (mul_pos α.property (pow_pos ν.property 3))
  have hd := ((hasDerivAt_id (ρ : ℝ)).const_mul (-C)).mul
    ((((hasDerivAt_id (ρ : ℝ)).div_const A).log
      (div_ne_zero (ne_of_gt ρ.property) ha)).sub_const 1)
  have heq : wienEntropyDensity kB h α ν =ᶠ[nhds (ρ : ℝ)]
      (fun x => -C * x * (log (x / A) - 1)) := by
    filter_upwards [eventually_gt_nhds ρ.property] with x hx
    simpa only [C, A, div_eq_mul_inv, neg_mul, mul_neg, mul_assoc, mul_left_comm, mul_comm] using
      wienEntropyDensity_eq kB h α ν ⟨x, hx⟩
  convert hd.congr_of_eventuallyEq heq using 1
  dsimp [C, A]
  field_simp [ne_of_gt ρ.property, ne_of_gt h.property,
    ne_of_gt α.property, ne_of_gt ν.property]
  ring

/-! ## B. Band energy and volume dependence -/

/-- For positive scalar values `kB`, `h`, `α`, `ν`, `δ`, `E`, `V`, set
`A = α * ν ^ 3`, `ρ = E / (V * δ)` and
`φ(r) = ∫ x in 0..r, -(kB / (h * ν)) * Real.log (x / A)` with Lebesgue measure.
The analytic band-entropy definition is `wienEntropy kB h α ν δ E V = V * δ * φ(ρ)`.
The parameter `δ` is the fixed positive bandwidth. -/
noncomputable def wienEntropy (kB : BoltzmannConstant)
    (h α ν δ E V : {x : ℝ // 0 < x}) : ℝ :=
  (V : ℝ) * δ * wienEntropyDensity kB h α ν ((E : ℝ) / ((V : ℝ) * δ))

/-- For positive scalar values `kB`, `h`, `α`, `ν`, `δ`, `E`, `V`, set `A = α * ν ^ 3`.
The analytic band model satisfies
`wienEntropy kB h α ν δ E V = -(kB * E / (h * ν)) * (Real.log (E / (V * δ * A)) - 1)` (§4). -/
lemma wienEntropy_eq (kB : BoltzmannConstant)
    (h α ν δ E V : {x : ℝ // 0 < x}) :
    wienEntropy kB h α ν δ E V =
      -((kB : ℝ) * E / ((h : ℝ) * ν)) *
        (log ((E : ℝ) / ((V : ℝ) * ((δ : ℝ) * ((α : ℝ) * (ν : ℝ) ^ 3)))) - 1) := by
  unfold wienEntropy
  rw [wienEntropyDensity_eq kB h α ν
    ⟨(E : ℝ) / ((V : ℝ) * δ), div_pos E.property (mul_pos V.property δ.property)⟩]
  simp only [div_div, mul_assoc]
  field_simp [ne_of_gt h.property, ne_of_gt ν.property,
    ne_of_gt V.property, ne_of_gt δ.property]

/-- For positive scalar values `kB`, `h`, `α`, `ν`, `δ`, `E`, `V`, `V₀`, keep the parameters
fixed and write `S(v) = wienEntropy kB h α ν δ E v` for positive `v`. The analytic model gives
`S(V) - S(V₀) = (kB * E / (h * ν)) * Real.log (V / V₀)` (§4). -/
theorem wien_entropy_volume_change (kB : BoltzmannConstant)
    (h α ν δ E V V₀ : {x : ℝ // 0 < x}) :
    wienEntropy kB h α ν δ E V - wienEntropy kB h α ν δ E V₀ =
      ((kB : ℝ) * E / ((h : ℝ) * ν)) * log ((V : ℝ) / V₀) := by
  have ha : (δ : ℝ) * ((α : ℝ) * (ν : ℝ) ^ 3) ≠ 0 :=
    ne_of_gt (mul_pos δ.property (mul_pos α.property (pow_pos ν.property 3)))
  rw [wienEntropy_eq, wienEntropy_eq,
    log_div (ne_of_gt E.property) (mul_ne_zero (ne_of_gt V.property) ha),
    log_div (ne_of_gt E.property) (mul_ne_zero (ne_of_gt V₀.property) ha),
    log_mul (ne_of_gt V.property) ha, log_mul (ne_of_gt V₀.property) ha,
    log_div (ne_of_gt V.property) (ne_of_gt V₀.property)]
  ring

/-! ## C. Boltzmann relative weight -/

/-- For positive scalar values `kB`, `h`, `α`, `ν`, `δ`, `E`, `V`, `V₀`, `W`, write
`S(v) = wienEntropy kB h α ν δ E v` for positive `v`.
If `S(V) - S(V₀) = kB * Real.log W`, then the analytic relative weight is
`W = (V / V₀) ^ (E / (h * ν))`, using `Real.rpow` (§§5-6).
No subvolume condition is assumed; this does not construct an event probability. -/
theorem boltzmann_weight (kB : BoltzmannConstant)
    (h α ν δ E V V₀ W : {x : ℝ // 0 < x})
    (hBoltzmann : wienEntropy kB h α ν δ E V - wienEntropy kB h α ν δ E V₀ =
      (kB : ℝ) * log (W : ℝ)) :
    (W : ℝ) = ((V : ℝ) / V₀) ^ ((E : ℝ) / ((h : ℝ) * ν)) := by
  have hv : 0 < (V : ℝ) / V₀ := div_pos V.property V₀.property
  apply log_injOn_pos W.property (rpow_pos_of_pos hv _)
  rw [log_rpow hv]
  apply mul_left_cancel₀ kB.val_ne_zero
  rw [← hBoltzmann, wien_entropy_volume_change]
  ring

/-- For positive scalar values `kB`, `h`, `α`, `ν`, `δ`, `E`, `V`, `V₀`, write
`S(v) = wienEntropy kB h α ν δ E v` for positive `v`.
There is exactly one real `W > 0` satisfying `S(V) - S(V₀) = kB * Real.log W`, namely
`W = (V / V₀) ^ (E / (h * ν))` using `Real.rpow`. This is an analytic relative weight. -/
lemma existsUnique_boltzmann_weight (kB : BoltzmannConstant)
    (h α ν δ E V V₀ : {x : ℝ // 0 < x}) :
    ∃! W : {x : ℝ // 0 < x},
      wienEntropy kB h α ν δ E V - wienEntropy kB h α ν δ E V₀ =
        (kB : ℝ) * log (W : ℝ) := by
  have hv : 0 < (V : ℝ) / V₀ := div_pos V.property V₀.property
  refine ⟨⟨((V : ℝ) / V₀) ^ ((E : ℝ) / ((h : ℝ) * ν)),
    rpow_pos_of_pos hv _⟩, ?_, ?_⟩
  · dsimp only
    rw [wien_entropy_volume_change, log_rpow hv]
    ring
  · intro W hW
    apply Subtype.ext
    exact boltzmann_weight kB h α ν δ E V V₀ W hW

/-- For positive scalar values `kB`, `h`, `α`, `ν`, `δ`, `E`, `V`, `V₀`, `W`, write
`S(v) = wienEntropy kB h α ν δ E v` for positive `v`.
Assume `S(V) - S(V₀) = kB * Real.log W` and `V ≤ V₀`.
Then the analytic relative weight satisfies `0 < W` and `W ≤ 1`. -/
lemma boltzmann_weight_bounds (kB : BoltzmannConstant)
    (h α ν δ E V V₀ W : {x : ℝ // 0 < x})
    (hBoltzmann : wienEntropy kB h α ν δ E V - wienEntropy kB h α ν δ E V₀ =
      (kB : ℝ) * log (W : ℝ)) (hV : (V : ℝ) ≤ V₀) :
    0 < (W : ℝ) ∧ (W : ℝ) ≤ 1 := by
  refine ⟨W.property, ?_⟩
  rw [boltzmann_weight kB h α ν δ E V V₀ W hBoltzmann]
  exact rpow_le_one (div_pos V.property V₀.property).le
    ((div_le_one V₀.property).mpr hV) (div_pos E.property (mul_pos h.property ν.property)).le

/-- For positive scalar values `kB`, `h`, `α`, `ν`, `δ`, `E`, `V`, `V₀`, `W` and `n : ℕ`, write
`S(v) = wienEntropy kB h α ν δ E v` for positive `v`.
Assume both `E = (n : ℝ) * (h * ν)` and `S(V) - S(V₀) = kB * Real.log W`.
Then `W = (V / V₀) ^ n`, using natural-number power and matching the §5 volume law.
This conditional analytic comparison does not derive quantization or independent particles. -/
lemma boltzmann_weight_of_integer_quanta (kB : BoltzmannConstant)
    (h α ν δ E V V₀ W : {x : ℝ // 0 < x}) (n : ℕ)
    (hEnergy : (E : ℝ) = (n : ℝ) * ((h : ℝ) * ν))
    (hBoltzmann : wienEntropy kB h α ν δ E V - wienEntropy kB h α ν δ E V₀ =
      (kB : ℝ) * log (W : ℝ)) :
    (W : ℝ) = ((V : ℝ) / V₀) ^ n := by
  rw [boltzmann_weight kB h α ν δ E V V₀ W hBoltzmann, hEnergy,
    mul_div_cancel_right₀ _ (mul_ne_zero (ne_of_gt h.property) (ne_of_gt ν.property)),
    rpow_natCast]

/-! ## D. Full-transfer photoelectric model

These are algebraic consequences of a separate full-transfer postulate. The global analytic
entropy identities do not justify that postulate for arbitrary physical radiation.
-/

/-- For `h > 0`, `ν > 0` and a fixed work function `work ≥ 0`, the full-transfer model gives
`(∃ K : ℝ, 0 ≤ K ∧ h * ν = K + work) ↔ work / h ≤ ν` (§8).
The balance models complete transfer of quantum energy `h * ν` to one surface electron.
At or above threshold a feasible kinetic energy is `K = h * ν - work`. -/
theorem photoelectric_threshold (h ν : {x : ℝ // 0 < x}) (work : NNReal) :
    (∃ K : ℝ, 0 ≤ K ∧ (h : ℝ) * ν = K + work) ↔
      (work : ℝ) / (h : ℝ) ≤ ν := by
  rw [div_le_iff₀ h.property]
  constructor
  · rintro ⟨K, hK, hEnergy⟩
    nlinarith
  · intro hThreshold
    refine ⟨(h : ℝ) * ν - work, ?_, by ring⟩
    exact sub_nonneg.mpr (by simpa [mul_comm] using hThreshold)

/-- For `h > 0`, `ν > 0`, `work ≥ 0` and `ν < work / h`, the full-transfer model has no real
`K` satisfying both `0 ≤ K` and `h * ν = K + work` (§8).
Here `work` is the fixed work function for a surface electron receiving the full quantum energy. -/
lemma photoelectric_subthreshold (h ν : {x : ℝ // 0 < x}) (work : NNReal)
    (hSubthreshold : (ν : ℝ) < (work : ℝ) / (h : ℝ)) :
    ¬ ∃ K : ℝ, 0 ≤ K ∧ (h : ℝ) * ν = K + work := by
  rw [photoelectric_threshold]
  exact not_le_of_gt hSubthreshold

/-- For `h > 0`, `ν > 0`, charge magnitude `e > 0`, fixed work function `work ≥ 0` and
`work / h ≤ ν`, the full-transfer model has exactly one real `U` with `0 ≤ U` and
`e * U = h * ν - work`. It is `U = (h * ν - work) / e` (§8). -/
theorem existsUnique_stoppingPotential (h ν e : {x : ℝ // 0 < x}) (work : NNReal)
    (hThreshold : (work : ℝ) / (h : ℝ) ≤ ν) :
    ∃! U : ℝ, 0 ≤ U ∧ (e : ℝ) * U = (h : ℝ) * ν - work := by
  have hK : 0 ≤ (h : ℝ) * ν - work :=
    sub_nonneg.mpr (by simpa [mul_comm] using (div_le_iff₀ h.property).mp hThreshold)
  refine ⟨((h : ℝ) * ν - work) / (e : ℝ), ⟨div_nonneg hK e.property.le, ?_⟩, ?_⟩
  · exact mul_div_cancel₀ _ (ne_of_gt e.property)
  · intro U hU
    apply (eq_div_iff (ne_of_gt e.property)).mpr
    simpa [mul_comm] using hU.2

/-- For `h > 0`, `ν₁ > 0`, `ν₂ > 0`, `e > 0` and nonnegative `work`, `U₁`, `U₂`, assume the
full-transfer balances `e * U₁ = h * ν₁ - work` and `e * U₂ = h * ν₂ - work`.
Then `U₂ - U₁ = (h / e) * (ν₂ - ν₁)` (§8), with the same fixed work at both frequencies.
The identity allows coincident frequencies and divides only by positive `e`. -/
lemma stoppingPotential_slope (h ν₁ ν₂ e : {x : ℝ // 0 < x})
    (work U₁ U₂ : NNReal)
    (hU₁ : (e : ℝ) * U₁ = (h : ℝ) * ν₁ - work)
    (hU₂ : (e : ℝ) * U₂ = (h : ℝ) * ν₂ - work) :
    (U₂ : ℝ) - U₁ = ((h : ℝ) / e) * ((ν₂ : ℝ) - ν₁) := by
  apply mul_left_cancel₀ (ne_of_gt e.property)
  calc
    (e : ℝ) * ((U₂ : ℝ) - U₁) = (h : ℝ) * ν₂ - (h : ℝ) * ν₁ := by
      rw [mul_sub, hU₂, hU₁]
      ring
    _ = (e : ℝ) * (((h : ℝ) / e) * ((ν₂ : ℝ) - ν₁)) := by
      field_simp [ne_of_gt e.property]

end EinsteinLightQuanta
