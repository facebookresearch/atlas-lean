/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Borel images and preimages of analytic sets -/

@[expose] public section

open Set

namespace MeasureTheory

/-- For a Borel-measurable map between Polish spaces with their Borel σ-algebras, the image of
any analytic subset of the source is analytic, and the preimage of any analytic subset of the
target is analytic. Source: D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control:
The Discrete-Time Case* (1978), §7.6.1, Proposition 7.40, pp. 165–166 (stated there for Borel
spaces), <https://web.mit.edu/dimitrib/www/soc.html>. -/
theorem analyticSet_image_preimage_of_measurable {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [PolishSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [PolishSpace Y] [BorelSpace Y]
    {f : X → Y} (hf : Measurable f) :
    (∀ ⦃s : Set X⦄, AnalyticSet s → AnalyticSet (f '' s)) ∧
      ∀ ⦃s : Set Y⦄, AnalyticSet s → AnalyticSet (f ⁻¹' s) := by
  constructor
  · intro s hs
    obtain ⟨Z, _, _, g, hg, rfl⟩ := analyticSet_iff_exists_polishSpace_range.mp hs
    let : MeasurableSpace Z := borel Z
    have : BorelSpace Z := ⟨rfl⟩
    rw [← range_comp, ← image_univ]
    exact MeasurableSet.univ.analyticSet_image (hf.comp hg.measurable)
  · intro s hs
    obtain ⟨Z, _, _, g, hg, rfl⟩ := analyticSet_iff_exists_polishSpace_range.mp hs
    let : MeasurableSpace Z := borel Z
    have : BorelSpace Z := ⟨rfl⟩
    let E : Set (X × Z) := {p | f p.1 = g p.2}
    have hE : MeasurableSet E :=
      measurableSet_eq_fun (hf.comp measurable_fst) (hg.measurable.comp measurable_snd)
    have hpre : f ⁻¹' range g = Prod.fst '' E := by
      ext x
      constructor
      · rintro ⟨z, hz⟩
        exact ⟨(x, z), hz.symm, rfl⟩
      · rintro ⟨⟨y, z⟩, hyz, rfl⟩
        exact ⟨z, hyz.symm⟩
    rw [hpre]
    exact hE.analyticSet_image measurable_fst

end MeasureTheory
