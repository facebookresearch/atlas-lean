/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Quotient.CollapsedRay.Closure
import Mathlib.Tactic

/-!
# Ray fibers, collar widths and marked boundary tests
-/

noncomputable section
open Set Filter Metric Complex Topology Topology.CollapsedPlaneRay
namespace CollapsedRayTest

example (x : ℝ) : point (foot x) = tip := (point_eq_tip _).mpr rfl
example : Quotient.mk (identify ray) (4 : ℂ) = Quotient.mk _ 0 := by
  apply Quotient.sound; right; norm_num [ray]
example : Quotient.mk (identify ray) (-1 : ℂ) ≠ Quotient.mk _ 0 := by
  intro eq; have h := Quotient.exact eq
  change (-1 : ℂ) = 0 ∨ (-1 : ℂ) ∈ ray ∧ 0 ∈ ray at h; norm_num [ray] at h
example (x : ℝ) : square_model (Quotient.mk _ (foot x)) = tip :=
  (square_read _).trans ((point_eq_tip _).mpr rfl)
example (f : C(ℝ, ℝ)) (pos : ∀ x, 0 < f x) : IsOpen (collar f) ∧ collar f ∈ 𝓝 tip :=
  ⟨collar_open pos, collar_nhds pos⟩
example (f : C(ℝ, ℝ)) (pos : ∀ x, 0 < f x) (x : ℝ) :
    point (⟨⟨x,f x⟩,(pos x).le⟩ : half) ∉ collar f := by rw [mem_collar pos]; exact lt_irrefl _
example (x : ℕ → ℝ) : Tendsto (fun n => point (foot (x n))) atTop (𝓝 tip) := by
  have e : (fun n => point (foot (x n))) = fun _ => tip := funext fun n => (point_eq_tip _).mpr rfl
  rw [e]; exact tendsto_const_nhds
example : IsEmpty (Quotient (identify ray) ≃ₜ candidate) := not_homeomorphic
example (y : candidate) : ∃! q, comparison q = y := by
  obtain ⟨q,hq⟩ := comparison_bijective.1.surjective y
  exact ⟨q,hq,fun a ha => comparison_bijective.1.injective (ha.trans hq.symm)⟩
example (q : Quotient (identify ray)) : (comparison q).val = I ↔ q = tip := unique_top q
example : (comparison tip).val = I := comparison_tip
example : FrechetUrysohnSpace (Quotient (identify ray)) := frechet
example : ¬ Nonempty (Quotient (identify ray) ≃ₜ candidate) := fun ⟨e⟩ => not_homeomorphic.false e
example : ¬ Continuous (Equiv.ofBijective comparison comparison_bijective.1).symm := by
  intro h; exact not_homeomorphic.false
    (⟨Equiv.ofBijective comparison comparison_bijective.1, comparison.continuous, h⟩ :
      Quotient (identify ray) ≃ₜ candidate)

end CollapsedRayTest
