/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.IntegralFlowHomologousArcsUnitCapacitiesIntegralFlowHomologousArcsUnitCapacitiesMemNP
import Mathlib.Algebra.BigOperators.Fin

/-! # Tests for NP membership of unit-capacity integral flow with homologous arcs -/

namespace CSLibExtTest.Complexity.NPComplete.IntegralFlowHomologousArcsUnitCapacities

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.IntegralFlowHomologousArcsUnitCapacities
open MetaMathlibExt.Complexity.NPComplete.IntegralFlowHomologousArcs
  (IntegralFlowHomologousArcsInstance IntegralFlowHomologousArcsFeasible capacity)

/-- A triangle `0 → 1 → 2`, `0 → 2` with unit capacities, requirement `2`, and the homologous
pair `((0, 1), (1, 2))`. Both `s`-`t` paths carry one unit. -/
private abbrev triangle : IntegralFlowHomologousArcsInstance :=
  (3, [(0, 1, 1), (1, 2, 1), (0, 2, 1)], 0, 2, 2, [((0, 1), (1, 2))])

/-- The same triangle with capacity `2` on the arc `(0, 2)`: not a unit-capacity instance. -/
private abbrev wideTriangle : IntegralFlowHomologousArcsInstance :=
  (3, [(0, 1, 1), (1, 2, 1), (0, 2, 2)], 0, 2, 2, [((0, 1), (1, 2))])

private theorem triangle_wellFormed : WellFormed triangle := by
  unfold WellFormed MetaMathlibExt.Complexity.NPComplete.IntegralFlowHomologousArcs.WellFormed
  decide

private theorem wideTriangle_not_wellFormed : ¬WellFormed wideTriangle := by
  unfold WellFormed MetaMathlibExt.Complexity.NPComplete.IntegralFlowHomologousArcs.WellFormed
  decide

/-- The flow with one unit on every arc of the triangle. -/
private def unitFlow (u v : Fin 3) : ℕ :=
  if ((u : ℕ), (v : ℕ)) ∈ [(0, 1), (1, 2), (0, 2)] then 1 else 0

private theorem unitFlow_le_capacity (u v : Fin 3) : unitFlow u v ≤ capacity triangle u v := by
  revert u v
  decide

private theorem triangle_feasible : IntegralFlowHomologousArcsFeasible triangle := by
  refine ⟨by decide, by decide, unitFlow, ⟨fun _ _ => Nat.cast_nonneg _, ?_, ?_⟩, ?_, ?_⟩
  · intro u v
    change (unitFlow u v : ℝ) ≤ (capacity triangle u v : ℝ)
    exact_mod_cast unitFlow_le_capacity u v
  · intro v hv₀ hv₂
    have hv : v = 1 := by
      revert v
      decide
    subst hv
    change (∑ u, (unitFlow u 1 : ℝ)) = ∑ w, (unitFlow 1 w : ℝ)
    have hsum : ∑ u, unitFlow u 1 = ∑ w, unitFlow 1 w := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      decide
    exact_mod_cast hsum
  · intro h hh u v u' v' h₁ h₂
    simp only [List.mem_singleton] at hh
    subst hh
    obtain ⟨hu, hv⟩ := Prod.mk.inj h₁
    obtain ⟨hu', hv'⟩ := Prod.mk.inj h₂
    obtain rfl : u = 0 := Fin.ext hu
    obtain rfl : v = 1 := Fin.ext hv
    obtain rfl : u' = 1 := Fin.ext hu'
    obtain rfl : v' = 2 := Fin.ext hv'
    decide
  · have hin : ∑ u, unitFlow u 2 = 2 := by
      rw [Fin.sum_univ_three]
      decide
    have hout : ∑ w, unitFlow 2 w = 0 := by
      rw [Fin.sum_univ_three]
      decide
    change ((2 : ℕ) : ℝ) ≤ (∑ u, (unitFlow u 2 : ℝ)) - ∑ w, (unitFlow 2 w : ℝ)
    rw [← Nat.cast_sum, ← Nat.cast_sum, hin, hout]
    norm_num

/-- The encoded triangle is a yes-instance. -/
theorem triangle_dec :
    integralFlowHomologousArcsUnitCapacitiesDec (bitEncode triangle) = true := by
  simp only [integralFlowHomologousArcsUnitCapacitiesDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  exact ⟨triangle_wellFormed, triangle_feasible⟩

/-- The encoded wide triangle is a no-instance. -/
theorem wideTriangle_dec :
    integralFlowHomologousArcsUnitCapacitiesDec (bitEncode wideTriangle) = false := by
  simp only [integralFlowHomologousArcsUnitCapacitiesDec, bitDecode_bitEncode,
    decide_eq_false_iff_not, not_and]
  exact fun h => absurd h wideTriangle_not_wellFormed

/-- The NP verifier accepts a polynomially short certificate for the triangle, and rejects
every polynomially short certificate for the wide triangle. -/
example : ∃ p : Polynomial ℕ, ∃ verify : List Bool × List Bool → Bool,
    Cslib.Complexity.IsPolyTime verify ∧
      (∃ w, w.length ≤ p.eval (bitEncode triangle).length ∧
        verify (bitEncode triangle, w) = true) ∧
      ∀ w, w.length ≤ p.eval (bitEncode wideTriangle).length →
        verify (bitEncode wideTriangle, w) = false := by
  obtain ⟨p, verify, hp, h⟩ := integralFlowHomologousArcsUnitCapacities_mem_NP
  refine ⟨p, verify, hp, (h _).mp triangle_dec, fun w hl => ?_⟩
  cases hw : verify (bitEncode wideTriangle, w) with
  | false => rfl
  | true =>
    have hyes := (h _).mpr ⟨w, hl, hw⟩
    rw [wideTriangle_dec] at hyes
    exact absurd hyes Bool.false_ne_true

end CSLibExtTest.Complexity.NPComplete.IntegralFlowHomologousArcsUnitCapacities
