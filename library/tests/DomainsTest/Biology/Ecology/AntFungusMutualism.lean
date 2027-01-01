/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.AntFungusMutualism
import Mathlib.Tactic.NormNum

/-! # Tests for the ant–fungus mutualism model

Two parameter sets with all rates `1` and half-saturation `b = 1`: with maximal fungal growth
`r_f = 10` the critical division of labour is `a_c = 4/25 < a = 1`, so there are two interior
equilibria, the lower one unstable and the upper one locally exponentially stable; with `r_f = 1`
it is `a_c = 16 > a = 1`, and the only equilibrium is extinction. The constant solution at the
stable interior equilibrium and the zero solution show that the hypotheses of the invariance and
stable-extinction statements can hold.
-/

public section

namespace DomainsTest.Biology.Ecology.AntFungusMutualism

open Domains.Biology.Ecology.AntFungusMutualism

/-- Unit rates and maximal fungal growth `10`. -/
noncomputable def bistable : Params where
  ra := 1
  da := 1
  df := 1
  rc := 1
  rf := 10
  b := 1
  a := 1
  ra_pos := one_pos
  da_pos := one_pos
  df_pos := one_pos
  rc_pos := one_pos
  rf_pos := by norm_num
  b_pos := one_pos
  a_pos := one_pos

/-- Unit rates and maximal fungal growth `1`. -/
noncomputable def extinction : Params where
  ra := 1
  da := 1
  df := 1
  rc := 1
  rf := 1
  b := 1
  a := 1
  ra_pos := one_pos
  da_pos := one_pos
  df_pos := one_pos
  rc_pos := one_pos
  rf_pos := one_pos
  b_pos := one_pos
  a_pos := one_pos

private lemma bistable_lt : bistable.criticalLabour < bistable.a := by
  rw [Params.criticalLabour_eq]
  norm_num [bistable]

private lemma extinction_gt : extinction.a < extinction.criticalLabour := by
  rw [Params.criticalLabour_eq]
  norm_num [extinction]

/-- With `r_f = 10`: two interior equilibria with `0 < A^{i1} < A^{i2}`, at which the field
vanishes; the upper one is locally exponentially stable. -/
example : 0 < bistable.lowerAnts ∧ bistable.lowerAnts < bistable.upperAnts ∧
    bistable.field ![bistable.upperAnts, bistable.da / bistable.ra * bistable.upperAnts] = 0 ∧
    MathlibExt.Analysis.ODE.IsLocallyExponentiallyStable bistable.field
      ![bistable.upperAnts, bistable.da / bistable.ra * bistable.upperAnts] := by
  obtain ⟨heq, hpos, -, hloc⟩ := bistable.equilibria_and_local_stability
  exact ⟨(hpos bistable_lt).1, (hpos bistable_lt).2,
    (heq _).2 (Or.inr ⟨bistable_lt.le, Or.inr rfl⟩), (hloc bistable_lt).2.2.2⟩

/-- With `r_f = 10` the lower interior equilibrium is unstable. -/
example : ∃ ε > 0, ∀ δ > 0, ∃ x₀ : Fin 2 → ℝ,
    ‖x₀ - ![bistable.lowerAnts, bistable.da / bistable.ra * bistable.lowerAnts]‖ < δ ∧
      ∃ T : ℝ, 0 ≤ T ∧ ∃ x : ℝ → Fin 2 → ℝ, x 0 = x₀ ∧
        (∀ t ∈ Set.Icc 0 T, HasDerivAt x (bistable.field (x t)) t) ∧
          ε ≤ ‖x T - ![bistable.lowerAnts, bistable.da / bistable.ra * bistable.lowerAnts]‖ :=
  (bistable.equilibria_and_local_stability.2.2.2 bistable_lt).2.1

/-- The constant solution at the stable interior equilibrium of `bistable` is a forward solution
with positive ant and fungus biomasses. -/
example : MathlibExt.Analysis.ODE.IsForwardSolution bistable.field
      (fun _ => ![bistable.upperAnts, bistable.da / bistable.ra * bistable.upperAnts]) ∧
    0 < (![bistable.upperAnts, bistable.da / bistable.ra * bistable.upperAnts] : Fin 2 → ℝ) 0 ∧
    0 < (![bistable.upperAnts, bistable.da / bistable.ra * bistable.upperAnts] : Fin 2 → ℝ) 1 := by
  obtain ⟨heq, hpos, -, -⟩ := bistable.equilibria_and_local_stability
  have hu : 0 < bistable.upperAnts := (hpos bistable_lt).1.trans (hpos bistable_lt).2
  have hz := (heq ![bistable.upperAnts, bistable.da / bistable.ra * bistable.upperAnts]).2
    (Or.inr ⟨bistable_lt.le, Or.inr rfl⟩)
  refine ⟨fun t _ => ?_, by simpa using hu, ?_⟩
  · rw [hz]; exact hasDerivAt_const t _
  · have : 0 < bistable.da / bistable.ra := by norm_num [bistable]
    simpa using mul_pos this hu

/-- The zero solution is a forward solution starting in the closed positive quadrant. -/
example : MathlibExt.Analysis.ODE.IsForwardSolution bistable.field (fun _ => 0) ∧
    0 ≤ (0 : Fin 2 → ℝ) 0 ∧ 0 ≤ (0 : Fin 2 → ℝ) 1 := by
  have hz := (bistable.equilibria_and_local_stability.1 0).2 (Or.inl rfl)
  refine ⟨fun t _ => ?_, le_rfl, le_rfl⟩
  rw [hz]; exact hasDerivAt_const t _

/-- With `r_f = 1` the only equilibrium is extinction. -/
example (x : Fin 2 → ℝ) (hx : extinction.field x = 0) : x = 0 := by
  rcases (extinction.equilibria_and_local_stability.1 x).1 hx with h | ⟨h, -⟩
  · exact h
  · exact absurd h (not_le.2 extinction_gt)

/-- The field at a state, unfolded. -/
example : bistable.field ![1, 2] = ![1, 4] := by
  rw [Params.field_apply]
  norm_num [bistable]

end DomainsTest.Biology.Ecology.AntFungusMutualism
