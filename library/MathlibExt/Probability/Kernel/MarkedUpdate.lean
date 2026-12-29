/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Kernels induced by state-dependent marked updates

Disintegrating the mark from the update also gives a weak Feller criterion for a fixed mark law.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace ProbabilityTheory.Kernel

/-- For an s-finite kernel `κ` of marks and a jointly measurable update `S`, sample a mark `u` at
`x` and return `S (x,u)`. The construction uses the joint law of the old state and its mark;
Mathlib's kernel product is zero if `κ` is not s-finite.

Sources: Klimasara and Tyran-Kamińska, *A Model of Seasonal Savanna Dynamics*, §4, (4.4)–(4.5)
(arXiv:2211.05859v1); formulated here for arbitrary measurable spaces. -/
noncomputable def markedUpdate {X U Y : Type*} [MeasurableSpace X] [MeasurableSpace U]
    [MeasurableSpace Y] (κ : Kernel X U) (S : X × U → Y) (hS : Measurable S) : Kernel X Y :=
  Kernel.deterministic S hS ∘ₖ (Kernel.id ×ₖ κ)

/-- For an s-finite mark kernel and jointly measurable update, the updated measure at `x`
is the pushforward of `κ x` by `u ↦ S (x,u)`.

Sources: Klimasara and Tyran-Kamińska, *A Model of Seasonal Savanna Dynamics*, (2.6), (4.4);
pushforward identity derived here. -/
theorem markedUpdate_apply {X U Y : Type*} [MeasurableSpace X] [MeasurableSpace U]
    [MeasurableSpace Y] (κ : Kernel X U) [IsSFiniteKernel κ] {S : X × U → Y}
    (hS : Measurable S) (x : X) : markedUpdate κ S hS x = (κ x).map (fun u => S (x, u)) := by
  ext B hB
  rw [markedUpdate, deterministic_comp_eq_map hS, map_apply _ hS]
  have hm : Measurable (fun u => S (x, u)) := hS.comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply hS hB, id_prod_apply' κ x (hS hB), Measure.map_apply hm hB]
  rfl

/-- A jointly measurable update of a probability kernel is a probability kernel.

Sources: Klimasara and Tyran-Kamińska, *A Model of Seasonal Savanna Dynamics*, (2.6)–(2.7);
derived here by pushforward. -/
instance {X U Y : Type*} [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace Y]
    (κ : Kernel X U) [IsMarkovKernel κ] (S : X × U → Y) (hS : Measurable S) :
    IsMarkovKernel (markedUpdate κ S hS) :=
  ⟨fun x => ⟨by
    have hm : Measurable (fun u => S (x, u)) := hS.comp (measurable_const.prodMk measurable_id)
    rw [markedUpdate_apply κ hS, Measure.map_apply hm MeasurableSet.univ, preimage_univ,
      measure_univ]⟩⟩

/-- For a fixed finite mark measure `μ`, a jointly measurable update continuous in its state
coordinate for `μ`-almost every mark sends bounded continuous real observables to continuous
expectations. The state topology is first-countable, and open output sets are measurable.

Sources: derived here by dominated convergence for the pushforward kernel in Klimasara and
Tyran-Kamińska, *A Model of Seasonal Savanna Dynamics*, (2.6), with fixed mark law. -/
theorem continuous_integral_markedUpdate_const {X U Y : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [MeasurableSpace X] [MeasurableSpace U] [TopologicalSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] (μ : Measure U) [IsFiniteMeasure μ]
    {S : X × U → Y} (hS : Measurable S) (hc : ∀ᵐ u ∂μ, Continuous fun x => S (x, u))
    {f : Y → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ y, ‖f y‖ ≤ C) :
    Continuous fun x => ∫ y, f y ∂markedUpdate (Kernel.const X μ) S hS x := by
  have hm (x : X) : Measurable (fun u => S (x, u)) :=
    hS.comp (measurable_const.prodMk measurable_id)
  have hI (x : X) : (∫ y, f y ∂markedUpdate (Kernel.const X μ) S hS x) =
      ∫ u, f (S (x, u)) ∂μ := by
    rw [markedUpdate_apply, const_apply, integral_map (hm x).aemeasurable hf.aestronglyMeasurable]
  simp_rw [hI]
  exact continuous_of_dominated
    (fun x => (hf.measurable.comp (hm x)).aestronglyMeasurable)
    (fun x => ae_of_all _ fun u => hC (S (x, u))) (integrable_const C)
    (hc.mono fun _ hu => hf.comp hu)

end ProbabilityTheory.Kernel
