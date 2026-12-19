/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.SetTheory.MeasurableNormalMeasure

/-!
# Tests for measurable cardinals and normal measures

These corollaries of
`MathlibExt.SetTheory.MeasurableNormalMeasureWanted.isMeasurable_iff_exists_normal_measure`
extract a normal measure omitting every set of cardinality below the measurable cardinal,
and recover measurability from a normal measure on an order-isomorphic carrier.
A principal ultrafilter is normal and cardinal-complete but fails nonprincipality.
-/

open Filter Cardinal Set
open MathlibExt.SetTheory.MeasurableNormalMeasureWanted

namespace MathlibExtTest.SetTheory.MeasurableNormalMeasure

universe u

example {κ : Cardinal.{u}} (hκ : MetaMathlibExt.IsMeasurable κ) :
    ∃ U : Ultrafilter κ.ord.ToType,
      U.IsNormal ∧ ∀ s : Set κ.ord.ToType, #s < κ → s ∉ U := by
  obtain ⟨U, hnormal, hcofinite, hcomplete⟩ :=
    isMeasurable_iff_exists_normal_measure.mp hκ
  have : CardinalInterFilter (U : Filter κ.ord.ToType) κ := hcomplete
  refine ⟨U, hnormal, fun s hs ↦ ?_⟩
  have havoid : ∀ᶠ i in U, ∀ a ∈ s, i ≠ a :=
    (eventually_cardinal_ball hs).mpr fun a _ ↦ hcofinite (eventually_cofinite_ne a)
  exact Ultrafilter.eventually_not.mp (havoid.mono fun i hi his ↦ hi i his rfl)

example {κ : Cardinal.{u}} {I : Type u} [LinearOrder I]
    (e : I ≃o κ.ord.ToType) (U : Ultrafilter I) (hnormal : U.IsNormal)
    (hcofinite : (U : Filter I) ≤ cofinite)
    (hcomplete : CardinalInterFilter (U : Filter I) κ) : MetaMathlibExt.IsMeasurable κ := by
  have : CardinalInterFilter (U : Filter I) κ := hcomplete
  apply isMeasurable_iff_exists_normal_measure.mpr
  refine ⟨U.map e, ?_, e.injective.tendsto_cofinite.mono_left hcofinite, ?_⟩
  · intro h hh
    change ∀ᶠ i in U, h (e i) < e i at hh
    obtain ⟨a, ha⟩ := hnormal (fun i ↦ e.symm (h (e i))) (hh.mono fun i hi ↦
      e.lt_iff_lt.mp (by simpa using hi))
    refine ⟨e a, ?_⟩
    change ∀ᶠ i in U, h (e i) = e a
    change ∀ᶠ i in U, e.symm (h (e i)) = a at ha
    exact ha.mono fun i hi ↦ by simpa using congrArg e hi
  · change CardinalInterFilter (Filter.map e (U : Filter I)) κ
    infer_instance

example {κ : Cardinal.{u}} (a : κ.ord.ToType) :
    (pure a : Ultrafilter κ.ord.ToType).IsNormal ∧
      CardinalInterFilter (pure a : Filter κ.ord.ToType) κ ∧
      ¬(pure a : Filter κ.ord.ToType) ≤ cofinite := by
  refine ⟨Ultrafilter.isNormal_pure a, ?_, ?_⟩
  · rw [← Filter.principal_singleton a]
    exact Filter.cardinalInterFilter_principal {a}
  · intro h
    exact (Filter.mem_pure.mp (h (eventually_cofinite_ne a))) rfl

end MathlibExtTest.SetTheory.MeasurableNormalMeasure
