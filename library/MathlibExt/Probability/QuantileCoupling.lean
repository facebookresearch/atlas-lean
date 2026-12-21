/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.Representation
public import MathlibExt.Probability.Quantile

/-!
# Lifting a real quantile to a sample of the original law

For a fixed real observable `s` on a standard Borel space with law `L`, the first uniform
coordinate selects a quantile of `L.map s`. The second samples the original variable given that
value. The resulting pair has the joint law of `(s(x), x)`, even if `s` is constant or has atoms.
The sampling map depends on `s`: changing the observable need not preserve a joint coupling.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory.QuantileCoupling

/-- Given a probability law `L` on a nonempty standard Borel space and a measurable real
observable `s`, take the quantile of `L.map s` at the first uniform coordinate and use the
second, independent uniform to sample from the conditional law of `x` given `s(x)` at that
level. The map is defined for any `s`; measurability is needed for this interpretation.

Sources: construction here using inverse-transform sampling and regular conditional laws;
R. Durrett, *Probability: Theory and Examples*, 5th ed., Theorem 3.2.8; O. Kallenberg,
*Foundations of Modern Probability*, 3rd ed., Lemma 4.22. -/
noncomputable def sample {C : Type*} [Nonempty C] [MeasurableSpace C] [StandardBorelSpace C]
    (L : Measure C) (hL : IsProbabilityMeasure L) (s : C → ℝ)
    (ω : unitInterval × unitInterval) : C :=
  letI := hL
  let κ := (L.map (fun x ↦ (s x, x))).condKernel
  (Kernel.exists_measurable_map_eq_unitInterval κ).choose (cdfQuantile (L.map s) (ω.1 : ℝ)) ω.2

private lemma measurable_sample {C : Type*} [Nonempty C] [MeasurableSpace C]
    [StandardBorelSpace C] (L : Measure C) (hL : IsProbabilityMeasure L) (s : C → ℝ) :
    Measurable (sample L hL s) := by
  let _ := hL
  let κ := (L.map (fun x ↦ (s x, x))).condKernel
  exact (Kernel.exists_measurable_map_eq_unitInterval κ).choose_spec.1.comp
    (((measurable_cdfQuantile _).comp (measurable_subtype_coe.comp measurable_fst)).prodMk
      measurable_snd)

/-- For a probability law `L` on a nonempty standard Borel space and measurable real observable
`s`, the selected quantile and the sample have exactly the joint law of `(s(x),x)` under `L`.
In particular the selected quantile equals `s` of the sample almost surely.

Sources: derived here by inverse-transform sampling and disintegration; O. Kallenberg,
*Foundations of Modern Probability*, 3rd ed., Lemma 4.22 and Theorem 8.5. -/
theorem map_pair_sample {C : Type*} [Nonempty C] [MeasurableSpace C]
    [StandardBorelSpace C] (L : Measure C) (hL : IsProbabilityMeasure L) (s : C → ℝ)
    (hs : Measurable s) :
    volume.map (fun ω : unitInterval × unitInterval ↦
      (cdfQuantile (L.map s) (ω.1 : ℝ), sample L hL s ω)) = L.map (fun x ↦ (s x, x)) := by
  let _ := hL
  let _ : IsProbabilityMeasure (L.map s) :=
    (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).2 hL
  let J := L.map (fun x ↦ (s x, x))
  let κ := J.condKernel
  have hf := (Kernel.exists_measurable_map_eq_unitInterval κ).choose_spec
  let U := fun z : unitInterval ↦ cdfQuantile (L.map s) (z : ℝ)
  have hU : MeasurePreserving U volume (L.map s) :=
    (show MeasurePreserving (cdfQuantile (L.map s)) _ _ from
      ⟨measurable_cdfQuantile _, map_cdfQuantile_restrict_Icc _⟩).comp
      unitInterval.measurePreserving_coe
  have hpair : Measurable (fun ω : unitInterval × unitInterval ↦
      (cdfQuantile (L.map s) (ω.1 : ℝ), sample L hL s ω)) :=
    (hU.measurable.comp measurable_fst).prodMk (measurable_sample L hL s)
  have hfst : J.fst = L.map s := Measure.fst_map_prodMk hs measurable_id
  change _ = J
  rw [← J.disintegrate κ]
  ext A hA
  rw [Measure.map_apply hpair hA, Measure.volume_eq_prod, Measure.prod_apply (hpair hA),
    Measure.compProd_apply hA, hfst]
  conv_rhs => rw [← hU.map_eq, lintegral_map (κ.measurable_kernel_prodMk_left hA) hU.measurable]
  apply lintegral_congr
  intro z
  rw [← hf.2 (U z), Measure.map_apply hf.1.of_uncurry_left (measurable_prodMk_left hA)]
  rfl

/-- For a probability measure `L` on a nonempty standard Borel space and a measurable real
observable, the sample based on two independent uniform coordinates has law `L`, not just the
correct distribution of the observable.

Sources: second marginal of `map_pair_sample`, derived here by disintegration;
O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Theorem 8.5. -/
theorem map_sample {C : Type*} [Nonempty C] [MeasurableSpace C] [StandardBorelSpace C]
    (L : Measure C) (hL : IsProbabilityMeasure L) (s : C → ℝ) (hs : Measurable s) :
    volume.map (sample L hL s) = L := by
  have h := congrArg Measure.snd (map_pair_sample L hL s hs)
  have hq : Measurable (fun ω : unitInterval × unitInterval ↦ cdfQuantile (L.map s) (ω.1 : ℝ)) :=
    (measurable_cdfQuantile _).comp (measurable_subtype_coe.comp measurable_fst)
  rw [Measure.snd_map_prodMk hq (measurable_sample L hL s)] at h
  exact h.trans ((Measure.snd_map_prodMk hs measurable_id).trans (Measure.map_id (μ := L)))

end ProbabilityTheory.QuantileCoupling
