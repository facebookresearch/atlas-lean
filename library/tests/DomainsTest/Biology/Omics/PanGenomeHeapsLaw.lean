/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.PanGenomeHeapsLaw

/-! # Tests for Heaps' law on pan-genome curves -/

namespace Domains.Biology.Omics.PanGenomeCurves.Tests

open Asymptotics Filter Finset MeasureTheory
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] (μ : ProbabilityMeasure Ω)

-- Genome i has just family e i. Every prefix, including the empty one, has size k.
open Classical in
example {F : Type*} (e : ℕ ↪ F) : ¬Bornology.IsBounded (Set.range fun n : ℕ => (n : ℝ)) := by
  have h := heaps_law μ (fun _ i => {e i}) (P := fun n => (n : ℝ)) (κ := 1) (α := 0)
    (by
      intro k
      rw [integral_const, sizeCurves.at_card _ _ (by
        intro f
        obtain ⟨i, hi, hfi⟩ := mem_biUnion.mp f.property
        exact ⟨⟨i, mem_range.mp hi⟩, hfi⟩)]
      simp [biUnion_singleton, card_image_of_injective _ e.injective])
    zero_lt_one (by intro n; simp)
  exact fun hb => (not_lt_of_ge zero_le_one) (h.1.mp hb)

open Classical in
section

variable {F : Type*} (genome : Ω → ℕ → Finset F) (P : ℕ → ℝ)
  (hP : ∀ k, P k = ∫ ω, ((sizeCurves
    (fun (i : Fin k) (f : ↥((range k).biUnion (genome ω))) => f.val ∈ genome ω i)
    (Equiv.refl _) k).1 : ℝ) ∂(μ : Measure Ω))

include hP

-- At the threshold the curve is still unbounded, and its scale is logarithmic.
example (h : ∀ n : ℕ, P (n + 1) - P n = 2 / ((n : ℝ) + 1)) :
    ¬Bornology.IsBounded (Set.range P) ∧ (P ~[atTop] fun n : ℕ => 2 * Real.log n) := by
  have t := heaps_law μ genome hP (κ := 2) (α := 1) zero_lt_two
    (by simp [h, Real.rpow_neg_one, div_eq_mul_inv])
  exact ⟨fun hb => lt_irrefl _ (t.1.mp hb), t.2.2.2 rfl⟩

-- Inverse-square increments give both boundedness and a finite limit.
example (h : ∀ n : ℕ, P (n + 1) - P n = 1 / ((n : ℝ) + 1) ^ 2) :
    Bornology.IsBounded (Set.range P) ∧ ∃ L : ℝ, Tendsto P atTop (𝓝 L) := by
  have t := heaps_law μ genome hP (κ := 1) (α := 2) zero_lt_one (by
    intro n
    rw [h, Real.rpow_neg (by positivity), Real.rpow_two, one_div, one_mul])
  exact ⟨t.1.mpr one_lt_two, t.2.1 one_lt_two⟩

end

end Domains.Biology.Omics.PanGenomeCurves.Tests
