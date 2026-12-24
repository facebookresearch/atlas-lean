/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Constructions.ClosedSectionCounterexample

open Set MeasureTheory

-- Both directions of the diagonal test, on a single point and on an arbitrary real set.
example : MeasurableSet ((fun x : ℝ ↦ (x, x)) '' {0}) :=
  (measurableSet_diagonalImage_iff _).mpr (.singleton _)

example {A : Set ℝ} (h : MeasurableSet ((fun x ↦ (x, x)) '' A)) : MeasurableSet A :=
  (measurableSet_diagonalImage_iff A).mp h

-- A null non-Borel example still belongs to the completion of planar Lebesgue measure.
example : ∃ E : Set (ℝ × ℝ), NullMeasurableSet E volume ∧ ¬MeasurableSet E := by
  obtain ⟨E, _, hn, hz, _⟩ := exists_not_borel_closed_sections_volume_zero
  exact ⟨E, .of_null hz, hn⟩

-- Using both families of closed sections to infer product measurability fails.
example : ¬∀ E : Set (ℝ × ℝ), (∀ x : ℝ, IsClosed (Prod.mk x ⁻¹' E) ∧
    IsClosed ((fun y ↦ (y, x)) ⁻¹' E)) → MeasurableSet E := by
  obtain ⟨E, _, hn, _, hsec⟩ := exists_not_borel_closed_sections_volume_zero
  exact fun h ↦ hn (h E hsec)

-- The exact Borel-section claim keeps both sections, even at different coordinates.
example : ∃ E : Set (ℝ × ℝ), ¬MeasurableSet E ∧ MeasurableSet (Prod.mk 0 ⁻¹' E) ∧
    MeasurableSet ((fun y ↦ (y, 1)) ⁻¹' E) := by
  obtain ⟨E, hn, hs⟩ := exists_not_measurableSet_measurable_sections
  exact ⟨E, hn, (hs 0).1, (hs 1).2⟩

-- Requiring all Borel sections does not repair the converse.
example : ¬∀ E : Set (ℝ × ℝ), (∀ a : ℝ, MeasurableSet (Prod.mk a ⁻¹' E) ∧
    MeasurableSet ((fun y ↦ (y, a)) ⁻¹' E)) → MeasurableSet E := by
  obtain ⟨E, hn, hs⟩ := exists_not_measurableSet_measurable_sections
  exact fun h ↦ hn (h E hs)

-- A separately measurable function can be almost everywhere equal to a measurable function.
example : ∃ f : ℝ × ℝ → ℝ, AEMeasurable f volume ∧ ¬Measurable f := by
  obtain ⟨f, _, _, _, hn, hz⟩ := exists_separately_measurable_not_measurable_ae_zero
  exact ⟨f, ⟨0, measurable_const, hz⟩, hn⟩

-- Joint measurability does not follow from measurability of both coordinate sections.
example : ¬∀ f : ℝ × ℝ → ℝ, (∀ x : ℝ, Measurable (fun y ↦ f (x, y))) →
    (∀ y : ℝ, Measurable (fun x ↦ f (x, y))) → Measurable f := by
  obtain ⟨f, _, h₁, h₂, hn, _⟩ := exists_separately_measurable_not_measurable_ae_zero
  exact fun h ↦ hn (h f h₁ h₂)
