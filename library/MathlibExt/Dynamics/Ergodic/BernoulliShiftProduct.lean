/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Probability.ProductMeasure
public import MathlibExt.Dynamics.Ergodic.BernoulliShift
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.ZeroOne

/-!
# Products with a Bernoulli shift

Let `T` be an ergodic map of a probability space `(X, μX)` and `ν` a probability measure on a
space `A`. The map `Prod.map T shift` of `X × (ℕ → A)`, which moves the first coordinate by `T` and
shifts the sequence in the second, is ergodic for `μX ⊗ ν^ℕ`, where
`ν^ℕ = Measure.infinitePi (fun _ ↦ ν)` makes the coordinates of the sequence independent with
law `ν`.

## Main results

* `MathlibExt.Dynamics.Ergodic.BernoulliShift.ergodic_prodMap_shift`.

## Implementation notes

Let `E` be a measurable set with `Prod.map T shift ⁻¹' E = E`. For every `x` and `n`, the section
`{ω | (x, ω) ∈ E}` is the preimage under `shift^[n]` of the section at `T^[n] x`, so it is a tail
event of the coordinates, which are independent under `ν^ℕ`; by Kolmogorov's zero-one law,
`ProbabilityTheory.measure_zero_or_one_of_measurableSet_limsup_atTop`, its measure is `0` or `1`.
As the shift preserves `ν^ℕ`, the set `F` of the `x` whose section has measure `1` satisfies
`T ⁻¹' F = F`, so `μX F` is `0` or `1`, and `(μX ⊗ ν^ℕ) E = μX F`.
-/

@[expose] public section

namespace MathlibExt.Dynamics.Ergodic.BernoulliShift

open MeasureTheory ProbabilityTheory Filter Set

/-- **Ergodicity of the product of an ergodic map with a Bernoulli shift.** Let `T : X → X` be
ergodic for a probability measure `μX` on `X`, and let `ν` be a probability measure on `A`. Then
`Prod.map T shift`, which applies `T` to the first coordinate and the left shift to the sequence in
the second, is ergodic for the product measure `μX ⊗ ν^ℕ`, where
`ν^ℕ = Measure.infinitePi (fun _ ↦ ν)`.

Source: derived here, by Kolmogorov's zero-one law applied to the sections of an invariant set. -/
theorem ergodic_prodMap_shift {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    {μX : Measure X} [IsProbabilityMeasure μX] {T : X → X} (hT : Ergodic T μX)
    (ν : Measure A) [IsProbabilityMeasure ν] :
    Ergodic (Prod.map T shift) (μX.prod (Measure.infinitePi fun _ : ℕ => ν)) := by
  set P := Measure.infinitePi fun _ : ℕ => ν with hP
  have hshift := measurePreserving_shift ν
  have hmp : MeasurePreserving (Prod.map T shift) (μX.prod P) (μX.prod P) :=
    hT.toMeasurePreserving.prod hshift
  refine Ergodic.of_preimage_eq hmp fun E hE hinv => ?_
  have hsec : ∀ x, Prod.mk x ⁻¹' E = shift ⁻¹' (Prod.mk (T x) ⁻¹' E) := by
    intro x
    ext ω
    simp only [mem_preimage]
    conv_lhs => rw [← hinv]
    rfl
  have hsec_iter : ∀ n x, Prod.mk x ⁻¹' E = shift^[n] ⁻¹' (Prod.mk (T^[n] x) ⁻¹' E) := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [ih x, hsec (T^[n] x), ← preimage_comp, ← Function.iterate_succ',
        ← Function.iterate_succ_apply' T n x]
  have hindep : iIndep (fun i : ℕ => MeasurableSpace.comap (fun ω : ℕ → A => ω i)
      ‹MeasurableSpace A›) P :=
    (iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ a => a) fun _ => measurable_id).iIndep
  have h01 : ∀ x, P (Prod.mk x ⁻¹' E) = 0 ∨ P (Prod.mk x ⁻¹' E) = 1 := by
    intro x
    refine measure_zero_or_one_of_measurableSet_limsup_atTop
      (fun i => (measurable_pi_apply i).comap_le) hindep ?_
    rw [limsup_eq_iInf_iSup_of_nat]
    refine MeasurableSpace.measurableSet_iInf.2 fun n => ?_
    rw [hsec_iter n x]
    have hm : MeasurableSpace.comap (shift^[n]) MeasurableSpace.pi ≤
        ⨆ i ≥ n, MeasurableSpace.comap (fun ω : ℕ → A => ω i) ‹MeasurableSpace A› := by
      rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      refine iSup_le fun k => ?_
      rw [MeasurableSpace.comap_comp]
      have hk : (fun b : ℕ → A => b k) ∘ shift^[n] = fun ω => ω (k + n) :=
        funext fun ω => shift_iterate_apply n ω k
      rw [hk]
      exact le_iSup₂_of_le (k + n) (Nat.le_add_left n k) le_rfl
    exact hm _ ⟨_, measurable_prodMk_left hE, rfl⟩
  set F := {x | P (Prod.mk x ⁻¹' E) = 1} with hF
  have hFm : MeasurableSet F := measurable_measure_prodMk_left hE (measurableSet_singleton 1)
  have hFinv : T ⁻¹' F = F := by
    ext x
    simp only [hF, mem_preimage, mem_ofPred_eq]
    rw [hsec x, hshift.measure_preimage (measurable_prodMk_left hE).nullMeasurableSet]
  have hF01 : μX F = 0 ∨ μX F = 1 :=
    hT.toPreErgodic.prob_eq_zero_or_one hFm.nullMeasurableSet (by rw [hFinv])
  have hprod : (μX.prod P) E = μX F := by
    rw [Measure.prod_apply hE, ← lintegral_indicator_one hFm]
    refine lintegral_congr fun x => ?_
    rcases h01 x with h | h
    · have hx : x ∉ F := by simp [hF, h]
      simp [h, hx]
    · have hx : x ∈ F := h
      simp [h, hx]
  rw [eventuallyEmptyOrUniv_iff']
  rcases hF01 with h | h
  · exact Or.inl (ae_eq_empty.2 (hprod.trans h))
  · refine Or.inr (ae_eq_univ.2 ?_)
    rw [measure_compl hE (measure_ne_top _ _), hprod, h, measure_univ, tsub_self]

end MathlibExt.Dynamics.Ergodic.BernoulliShift
