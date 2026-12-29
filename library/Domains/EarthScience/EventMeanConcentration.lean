/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.EarthScience.EventSedimentLoad
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Event-mean sediment concentration

The event and its sediment load use the same outlet and time interval. Each subinterval
contributes to the mean according to the volume of water it carries.
-/

namespace EarthScience

open MeasureTheory Set WantedExt.EarthScience
open scoped Function

variable (a b : ℝ) (hab : a < b) (Q C : ℝ → ℝ)
  (hQ_meas : AEMeasurable Q (volume.restrict (Icc a b)))
  (hC_meas : AEMeasurable C (volume.restrict (Icc a b)))
  (hQ_nonneg : ∀ t ∈ Icc a b, 0 ≤ Q t) (hC_nonneg : ∀ t ∈ Icc a b, 0 ≤ C t)
  (hQ_int : IntegrableOn Q (Icc a b)) (hCQ_int : IntegrableOn (fun t => C t * Q t) (Icc a b))

/-- At one outlet on `[a, b]` with `a < b`, integrate discharge `Q` (m³/s) over time in
seconds to obtain the runoff volume `V` (m³). For `V > 0`, return `some (M / V)` in kg/m³,
where `M` is the sediment load (kg) obtained by integrating `C * Q` for the same event.
Return `none` for zero volume. Discharge and sediment concentration `C` (kg/m³) are real,
nonnegative and Lebesgue measurable on the interval (`AEMeasurable` for restricted Lebesgue
measure); both `Q` and `C * Q` are integrable there.

Source: [Y. Liu et al., *Effect of Urban Stormwater Road Runoff of Different Land Use Types
on an Urban River in Shenzhen, China*, Water 11 (2019), 2545
(§2.3, eq. (1), p. 4)][liu2019stormwater]
for the integral ratio. The units, analytic assumptions and dry-event convention are chosen here. -/
@[expose] public noncomputable def eventMeanConcentration : Option ℝ :=
  let V := ∫ t in Icc a b, Q t
  let M := event_sediment_load a b hab Q C hQ_meas hC_meas hQ_nonneg hC_nonneg hQ_int hCQ_int
  if 0 < V then some (M.val / V) else none

/-- For one outlet on `[a, b]` with `a < b`, let discharge `Q` and sediment concentration `C`
be real, nonnegative and Lebesgue measurable on the interval, with `Q` and `C * Q` integrable
there. The integral of `Q` over the event gives its volume `V`, assumed positive. For any
finite partition into disjoint intervals `I i`, the integrals `v i` of `Q` over those intervals
sum to `V`. The event mean is the sum over positive-volume intervals
of the volume share `v i / V` times the interval concentration `m i / v i`, where `m i` is the
integral of `C * Q` over `I i`.

Source: [Y. Liu et al., *Effect of Urban Stormwater Road Runoff of Different Land Use Types
on an Urban River in Shenzhen, China*, Water 11 (2019), 2545
(§2.3, eq. (1), p. 4)][liu2019stormwater]
for the integral ratio. The exact partition identities, including omission of dry intervals,
are derived here. -/
public theorem eventMeanConcentration_eq_weighted_sum (hV : 0 < ∫ t in Icc a b, Q t)
    {ι : Type*} [Fintype ι] (I : ι → Set ℝ) (hI : ∀ i, OrdConnected (I i))
    (hd : Pairwise (Disjoint on I)) (hu : ⋃ i, I i = Icc a b) :
    let V := ∫ t in Icc a b, Q t
    let v := fun i => ∫ t in I i, Q t
    let m := fun i => ∫ t in I i, C t * Q t
    V = ∑ i, v i ∧
      eventMeanConcentration a b hab Q C hQ_meas hC_meas hQ_nonneg hC_nonneg hQ_int hCQ_int =
        some (∑ i with 0 < v i, v i / V * (m i / v i)) := by
  intro V v m
  have hsub (i) : I i ⊆ Icc a b := hu ▸ subset_iUnion I i
  have hmeas (i) := (hI i).measurableSet
  have splitIntegral (f : ℝ → ℝ) (hf : IntegrableOn f (Icc a b)) :
      (∫ t in Icc a b, f t) = ∑ i, ∫ t in I i, f t := by
    rw [← hu]
    exact integral_iUnion_fintype hmeas hd fun i => hf.mono_set (hsub i)
  refine ⟨splitIntegral Q hQ_int, ?_⟩
  have hM := (event_sediment_load a b hab Q C hQ_meas hC_meas hQ_nonneg hC_nonneg hQ_int
    hCQ_int).property.trans (splitIntegral _ hCQ_int)
  simp only [eventMeanConcentration, ite_eq_left hV, hM, Finset.sum_div, Finset.sum_filter,
    Option.some.injEq]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : 0 < v i
  · rw [ite_eq_left hi, div_mul_eq_mul_div, mul_div_cancel₀ _ hi.ne']
  -- On a dry interval, nonnegative discharge vanishes almost everywhere, hence so does flux.
  have hn : 0 ≤ᵐ[volume.restrict (I i)] Q :=
    (ae_restrict_iff' (hmeas i)).2 (ae_of_all _ fun t ht => hQ_nonneg t (hsub i ht))
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn (hQ_int.mono_set (hsub i))).1
    (le_antisymm (not_lt.mp hi) (integral_nonneg_of_ae hn))
  have hm : (∫ t in I i, C t * Q t) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with t ht
    simp [ht]
  rw [ite_eq_right hi, hm, zero_div]

end EarthScience
