/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi

/-!
# The head and the tail of an i.i.d. sequence

Under the law `Measure.infinitePi fun _ : ℕ => μ` of an i.i.d. sequence `f 0, f 1, …` of law
`μ`, the first term `f 0` and the shifted sequence `fun i => f (i + 1)` are independent, with
laws `μ` and the law of the whole sequence (`Measure.infinitePi_map_head_tail`).

## Main results

* `MeasureTheory.Measure.infinitePi_map_head_tail`: the joint law of the head and the tail is
  `μ.prod (Measure.infinitePi fun _ => μ)`.

## Implementation notes

This is the `MathlibExt` form of
`MathlibExt.Biology.Epidemiology.StochasticSIR.infinitePi_map_head_tail` from
`library/Domains/Biology/Epidemiology/StochasticSIRChain.lean` (since `MathlibExt` cannot import
`Domains`); `StochasticSIRChain.lean` delegates its lemma directly to this theorem so there is a
single proof.
-/

@[expose] public section

open ProbabilityTheory

namespace MeasureTheory.Measure

/-- **Head and tail of an i.i.d. sequence**: under the i.i.d. product law of a probability
measure `μ`, the first term and the shifted sequence `fun i => f (i + 1)` are independent, with
laws `μ` and the law of the whole sequence. -/
theorem infinitePi_map_head_tail {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] :
    (Measure.infinitePi fun _ : ℕ => μ).map (fun f => (f 0, fun i => f (i + 1))) =
      μ.prod (Measure.infinitePi fun _ : ℕ => μ) := by
  set P := Measure.infinitePi fun _ : ℕ => μ
  have htail : Measurable fun f : ℕ → α => fun i => f (i + 1) :=
    Measurable.of_eval fun i => measurable_pi_apply (i + 1)
  have hind : IndepFun (fun f : ℕ → α => f 0) (fun f => fun i => f (i + 1)) P := by
    have h := iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ x => x)
      (fun _ => measurable_id)
    rw [iIndepFun_iff_iIndep] at h
    have hI := indep_iSup_of_disjoint (fun k => (measurable_pi_apply k).comap_le) h
      (S := Set.Iio 1) (T := Set.Ici 1)
      (Set.disjoint_left.mpr fun k hk hk' => absurd (Set.mem_Iio.mp hk) (not_lt.mpr hk'))
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hI ?_) ?_
    · exact le_iSup₂ (f := fun k (_ : k ∈ Set.Iio 1) =>
        MeasurableSpace.comap (fun f : ℕ → α => f k) inferInstance) 0
        (Set.mem_Iio.mpr Nat.zero_lt_one)
    · rw [MeasurableSpace.comap_le_iff_le_map, MeasurableSpace.pi]
      refine iSup_le fun j => ?_
      rw [← MeasurableSpace.comap_le_iff_le_map, MeasurableSpace.comap_comp]
      exact le_iSup₂ (f := fun k (_ : k ∈ Set.Ici 1) =>
        MeasurableSpace.comap (fun f : ℕ → α => f k) inferInstance) (j + 1)
        (Set.mem_Ici.mpr (Nat.le_add_left 1 j))
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
    htail.aemeasurable).1 hind]
  congr 1
  · exact Measure.infinitePi_map_eval _ 0
  · exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => μ)
      (f := fun j => j + 1) (add_left_injective 1)

end MeasureTheory.Measure
