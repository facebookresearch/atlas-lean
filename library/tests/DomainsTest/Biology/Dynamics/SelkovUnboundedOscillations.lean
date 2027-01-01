/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.SelkovUnboundedOscillations
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Tests for the unbounded oscillations of the basic Selkov system

Values of the vector field at cooperativity `γ = 2`, a forward solution from a concrete point,
and the four regimes of the theorem at `γ = 2`, where the lower threshold is `1`: for `1 < α < α₁`
a periodic solution whose image is shared by every periodic solution, at the threshold `α₁`
an unbounded solution, above it no periodic solution at all, and just below it periodic orbits of
diameter larger than `100`. The constant solution at `(1, 1)` is bounded for every `α`, so the
exclusion of the initial point `(1, 1)` cannot be dropped.
-/

open Filter Set
open scoped Topology
open MathlibExt.Dynamics.PoincareBendixsonWanted.Dynamics
open WantedExt.Biology.SelkovUnboundedOscillationsWanted

namespace DomainsTest.Biology.Dynamics.SelkovUnboundedOscillations

/-- At `(2, 1)` with `α = 3` the substrate decreases and the product increases. -/
example : selkovField 3 2 (WithLp.toLp 2 ![2, 1]) = WithLp.toLp 2 ![-1, 3] := by
  ext i
  fin_cases i <;> norm_num [selkovField]

/-- The equilibrium. -/
theorem field_equilibrium (α γ : ℝ) :
    selkovField α γ (WithLp.toLp 2 ![(1 : ℝ), 1]) = 0 := by
  ext i
  fin_cases i <;> simp [selkovField]

/-- The constant solution at `(1, 1)` is a bounded forward solution for every parameter. -/
theorem equilibrium_forward (α γ : ℝ) :
    IsForwardSolution α γ (fun _ => WithLp.toLp 2 ![(1 : ℝ), 1]) ∧
      Bornology.IsBounded
        ((fun _ : ℝ => (WithLp.toLp 2 ![(1 : ℝ), 1] : Plane)) '' Ici (0 : ℝ)) := by
  refine ⟨⟨fun t _ => ?_, fun t _ => ⟨?_, ?_⟩⟩, ?_⟩
  · simp only [field_equilibrium]
    exact hasDerivWithinAt_const _ _ _
  · simp
  · simp
  · exact Bornology.isBounded_singleton.subset (by rintro _ ⟨t, -, rfl⟩; rfl)

/-- A forward solution from the point `(3, 1 / 2)`. -/
example : ∃ z : ℝ → Plane, z 0 = WithLp.toLp 2 ![3, 1 / 2] ∧ IsForwardSolution 5 2 z :=
  (selkov_unbounded_oscillations 2 one_lt_two).1 5 (by norm_num) _
    ⟨by norm_num, by norm_num⟩

/-- A periodic solution at `γ = 2` starts away from `(1, 1)` after a suitable shift. -/
theorem periodic_shift {α : ℝ} {z : ℝ → Plane} (hz : IsPeriodicSolution α 2 z) :
    ∃ s, IsForwardSolution α 2 (fun t => z (t + s)) ∧
      z s ≠ WithLp.toLp 2 ![(1 : ℝ), 1] := by
  obtain ⟨h1, h2, -, s, t, hst⟩ := hz
  have hs : ∀ s, IsForwardSolution α 2 (fun t => z (t + s)) := fun s =>
    ⟨fun t _ => (HasDerivAt.comp_add_const t s (h1 (t + s))).hasDerivWithinAt, fun t _ => h2 _⟩
  by_cases h : z s = WithLp.toLp 2 ![(1 : ℝ), 1]
  · exact ⟨t, hs t, fun h' => hst (h.trans h'.symm)⟩
  · exact ⟨s, hs s, h⟩

/-- The regimes at cooperativity `2`: one periodic orbit between `1` and `α₁`, none above `α₁`,
an unbounded solution at `α₁`, and periodic orbits of diameter larger than `100` below `α₁`. -/
example : ∃ α₁ : ℝ, 1 < α₁ ∧
    (∀ α, 1 < α → α < α₁ →
      ∃ z0, IsPeriodicSolution α 2 z0 ∧ ∀ z, IsPeriodicSolution α 2 z → range z = range z0) ∧
    (∀ α, α₁ < α → ¬ ∃ z, IsPeriodicSolution α 2 z) ∧
    (∃ z, IsForwardSolution α₁ 2 z ∧ ¬ Bornology.IsBounded (z '' Ici (0 : ℝ))) ∧
    ∃ α, 1 < α ∧ α < α₁ ∧ ∃ z, IsPeriodicSolution α 2 z ∧ 100 < Metric.diam (range z) := by
  obtain ⟨-, α₁, ⟨h1, ⟨z, hz, hosc⟩, h3, h4, h5⟩, -⟩ :=
    selkov_unbounded_oscillations 2 one_lt_two
  norm_num at h1 h3
  refine ⟨α₁, h1, fun α hα hα' => ?_, fun α hα => ?_, ⟨z, hz, fun hb => ?_⟩, ?_⟩
  · obtain ⟨z0, hz0, -, h⟩ := h3 α hα hα'
    exact ⟨z0, hz0, h⟩
  · rintro ⟨z, hz⟩
    obtain ⟨s, h6, h7⟩ := periodic_shift hz
    have h8 := (h4 α hα _ h6 (by simpa using h7)).2.2.1
    obtain ⟨T, hT, hper⟩ := hz.2.2.1
    have h9 : Tendsto (fun n : ℕ => (n : ℝ) * T) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hT
    have h10 := h8.comp h9
    have e : ((fun t => z (t + s) 0) ∘ fun n : ℕ => (n : ℝ) * T) = fun _ => z s 0 := by
      funext n
      change z (n * T + s) 0 = z s 0
      rw [add_comm, hper.nat_mul n s]
    rw [e] at h10
    exact not_tendsto_const_atTop _ _ h10
  · obtain ⟨C, hC⟩ := hb.exists_norm_le
    obtain ⟨t, ht, -, h6⟩ := hosc.2 0 C 0
    have h7 := (PiLp.norm_apply_le (z t) 0).trans (hC _ (mem_image_of_mem z ht))
    exact absurd ((Real.le_norm_self _).trans h7) (not_le.2 h6)
  · obtain ⟨δ, hδ, h6⟩ := h5 100
    obtain ⟨α, hα, hα'⟩ := exists_between (max_lt h1 (sub_lt_self α₁ hδ))
    have h7 := (le_max_left _ _).trans_lt hα
    obtain ⟨z, h8, -⟩ := h3 α h7 hα'
    exact ⟨α, h7, hα', z, h8, h6 α (by norm_num; exact h7) hα' ((le_max_right _ _).trans_lt hα)
      z h8⟩

end DomainsTest.Biology.Dynamics.SelkovUnboundedOscillations
