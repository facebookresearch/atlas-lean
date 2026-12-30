/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.RiemannExceptionalSets
import Mathlib.MeasureTheory.Measure.OpenPos

open Set MeasureTheory BoxIntegral RiemannExceptionalSets

local notation "RI" => IntegrationParams.Riemann
local notation "V" => BoxAdditiveMap.volume

-- Jiří Lebl, Basic Analysis II, v6.3, §10.4, Exercise 10.4.5(a), p. 121,
-- https://www.jirka.org/ra/: bounded continuity off a closed null set suffices. No
-- continuity in the ambient space is required at the faces of the box.
example {ι : Type*} [Fintype ι] (I : Box ι) {E : Set (ι → ℝ)} (hE : IsClosed E)
    (hm : volume E = 0) (f : (ι → ℝ) → ℝ) (hb : ∃ C, ∀ x ∈ Box.Icc I, |f x| ≤ C)
    (hc : ContinuousOn f (Box.Icc I \ E)) : BoxIntegral.Integrable I RI f V :=
  integrable_of_null_closure hb hc (measure_mono_null (closure_minimal inter_subset_right hE) hm)

-- Part (b) of the same exercise: on a concrete unit interval take a countable dense subset
-- of the closed box. Its indicator is zero on the complement, but has no tagged integral.
private def unitBox : Box Unit := ⟨fun _ => 0, fun _ => 1, fun _ => zero_lt_one⟩

example : ∃ E ⊆ Box.Icc unitBox, E.Countable ∧ volume E = 0 ∧ ¬ IsClosed E ∧
    (∀ x, |E.indicator (fun _ => (1 : ℝ)) x| ≤ 1) ∧
    ContinuousOn (E.indicator (fun _ => (1 : ℝ))) (Box.Icc unitBox \ E) ∧
    ¬ BoxIntegral.Integrable unitBox RI (E.indicator (fun _ => (1 : ℝ))) V := by
  obtain ⟨D, hD, cnt, he, hiff⟩ := countable_test unitBox (Box.Icc unitBox)
  have hcl : IsClosed (Box.Icc unitBox) := isClosed_Icc
  have hv : volume (Box.Icc unitBox) = 1 := by simp [Box.Icc_def, Real.volume_Icc_pi, unitBox]
  simp only [inter_self, hcl.closure_eq] at hD he hiff
  have hn := cnt.measure_zero volume
  refine ⟨D, hD, cnt, hn, ?_, ?_, ?_, fun h => one_ne_zero (hv.symm.trans (hiff.mp h))⟩
  · intro hd
    rw [hd.closure_eq] at he; rw [he, hv] at hn; exact one_ne_zero hn
  · intro x; by_cases hx : x ∈ D <;> simp [hx]
  · apply (continuousOn_const (c := (0 : ℝ))).congr; intro x hx; exact indicator_of_notMem hx.2 _

-- A large exceptional set lying wholly outside the closed box imposes no obstruction.
example {ι : Type*} [Fintype ι] [Nonempty ι] (I : Box ι) :
    ∀ f : (ι → ℝ) → ℝ, (∃ C, ∀ x ∈ Box.Icc I, |f x| ≤ C) →
      ContinuousOn f (Box.Icc I \ (Box.Icc I)ᶜ) → BoxIntegral.Integrable I RI f V := by
  apply (universal_iff I (Box.Icc I)ᶜ).mpr; simp

-- Conversely, if every bounded extension works, even the closure of a nonclosed exceptional
-- subset of the box must be null.
example {ι : Type*} [Fintype ι] [Nonempty ι] (I : Box ι) {E : Set (ι → ℝ)} (hE : E ⊆ Box.Icc I)
    (h : ∀ f : (ι → ℝ) → ℝ, (∃ C, ∀ x ∈ Box.Icc I, |f x| ≤ C) → ContinuousOn f (Box.Icc I \ E) →
      BoxIntegral.Integrable I RI f V) : volume (closure E) = 0 := by
  simpa only [inter_eq_right.mpr hE] using (universal_iff I E).mp h
