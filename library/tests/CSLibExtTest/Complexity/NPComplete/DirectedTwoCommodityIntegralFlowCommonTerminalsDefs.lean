/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowCommonTerminalsDefs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowCommonTerminals

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open DirectedTwoCommodityIntegralFlow

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : DirectedTwoCommodityIntegralFlowCommonTerminalsInstance) :
    directedTwoCommodityIntegralFlowCommonTerminalsDec (bitEncode i) = true ↔
      WellFormed i ∧ DirectedTwoCommodityIntegralFlowCommonTerminalsFeasible i := by
  simp [directedTwoCommodityIntegralFlowCommonTerminalsDec, bitDecode_bitEncode]

/-- One arc `0 → 1` of capacity `c` and the commodities `(0, 1, R₁)` and `(0, 1, R₂)`. -/
private abbrev one (c R₁ R₂ : ℕ) : DirectedTwoCommodityIntegralFlowInstance :=
  (2, [(0, 1, c)], (0, 1, R₁), (0, 1, R₂))

/-- The capacity of `one c R₁ R₂` is `c` on the arc `0 → 1` and `0` elsewhere. -/
private theorem cap_one (c R₁ R₂ : ℕ) (u v : Fin 2) :
    capacity (one c R₁ R₂) u v = if (u : ℕ) = 0 ∧ (v : ℕ) = 1 then c else 0 := by
  fin_cases u <;> fin_cases v <;> simp [capacity]

/-- One unit on the arc `0 → 1`. -/
private def ind (u v : Fin 2) : ℕ := if (u : ℕ) = 0 ∧ (v : ℕ) = 1 then 1 else 0

/-- No flow at all. -/
private def zero (_ _ : Fin 2) : ℕ := 0

/-- A flow `f` on `one c R₁ R₂` that stays within the capacity is a flow for any requirement
`R` up to its net inflow at `1`. -/
private theorem flow_one (c R₁ R₂ R : ℕ) (f : Fin 2 → Fin 2 → ℕ)
    (hf : ∀ u v, f u v ≤ capacity (one c R₁ R₂) u v)
    (hR : (R : ℝ) ≤ (f 0 1 + f 1 1 : ℝ) - (f 1 0 + f 1 1 : ℝ)) :
    CommodityFlow (one c R₁ R₂) (0, 1, R) f := by
  refine ⟨show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide, ⟨fun u v => by positivity,
    fun u v => show (f u v : ℝ) ≤ capacity (one c R₁ R₂) u v by exact_mod_cast hf u v,
    fun v hs ht => ?_⟩, ?_⟩
  · exfalso
    fin_cases v
    · exact hs rfl
    · exact ht rfl
  · rw [Fin.sum_univ_two, Fin.sum_univ_two]
    exact hR

/-- On `one c R₁ R₂` a commodity flow of requirement `R` puts at least `R` on the arc `0 → 1`. -/
private theorem arc_ge (c R₁ R₂ R : ℕ) (f : Fin 2 → Fin 2 → ℕ)
    (h : CommodityFlow (one c R₁ R₂) (0, 1, R) f) : R ≤ f 0 1 := by
  obtain ⟨hs, ht, hfeas, hR⟩ := h
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at hR
  have h0 : (0 : ℝ) ≤ f 1 0 := by positivity
  have : (R : ℝ) ≤ f 0 1 := by
    change (R : ℝ) ≤ (f 0 1 + f 1 1 : ℝ) - (f 1 0 + f 1 1 : ℝ) at hR
    linarith
  exact_mod_cast this

/-- No restriction on `one 2 1 1`, where both commodities run from `0` to `1`. -/
private abbrev free : DirectedTwoCommodityIntegralFlowCommonTerminalsInstance := (one 2 1 1, [])

/-- The arc `0 → 1` restricted to commodity `k`. -/
private abbrev restricted (k : ℕ) : DirectedTwoCommodityIntegralFlowCommonTerminalsInstance :=
  (one 2 1 1, [(0, 1, k)])

/-- The base instance `one 2 1 1` is a well-formed two-commodity instance. -/
private theorem base_wellFormed : DirectedTwoCommodityIntegralFlow.WellFormed (one 2 1 1) := by
  unfold DirectedTwoCommodityIntegralFlow.WellFormed arcs; decide

/-- `free` is well formed: both commodities share `s = 0` and `t = 1`. -/
private theorem free_wellFormed : WellFormed free :=
  ⟨base_wellFormed, rfl, rfl, by decide, by simp⟩

/-- `restricted 1` is well formed. -/
private theorem restricted_wellFormed : WellFormed (restricted 1) :=
  ⟨base_wellFormed, rfl, rfl, by decide, by unfold arcs; decide⟩

/-- Both commodities send one unit along the arc, `ind` within capacity `2`. -/
private theorem two_flows :
    (∀ u v, ind u v + ind u v ≤ capacity (one 2 1 1) u v) ∧
      CommodityFlow (one 2 1 1) (0, 1, 1) ind := by
  refine ⟨fun u v => ?_, flow_one 2 1 1 1 ind (fun u v => ?_) (by norm_num [ind])⟩ <;>
    (rw [cap_one]; fin_cases u <;> fin_cases v <;> decide)

/-- Without restrictions the two commodities share the arc. -/
private theorem free_feasible : DirectedTwoCommodityIntegralFlowCommonTerminalsFeasible free :=
  ⟨ind, ind, two_flows.1, two_flows.2, two_flows.2, fun r hr => by simp at hr⟩

/-- Restricted to commodity `1`, the one arc cannot carry commodity `2`, which needs it. -/
private theorem restricted_infeasible :
    ¬ DirectedTwoCommodityIntegralFlowCommonTerminalsFeasible (restricted 1) := by
  rintro ⟨f₁, f₂, -, -, h₂, hr⟩
  have := arc_ge 2 1 1 1 f₂ h₂
  have h0 := ((hr (0, 1, 1) (List.mem_singleton_self _) 0 1 rfl rfl).1 rfl)
  omega

/-- The decision problem accepts the encoding of `free`. -/
example : directedTwoCommodityIntegralFlowCommonTerminalsDec (bitEncode free) = true := by
  simp [directedTwoCommodityIntegralFlowCommonTerminalsDec, bitDecode_bitEncode,
    free_wellFormed, free_feasible]

/-- It rejects the encoding of the well-formed instance `restricted 1`. -/
example : WellFormed (restricted 1) ∧
    directedTwoCommodityIntegralFlowCommonTerminalsDec (bitEncode (restricted 1)) = false :=
  ⟨restricted_wellFormed, by
    simp [directedTwoCommodityIntegralFlowCommonTerminalsDec, bitDecode_bitEncode,
      restricted_infeasible]⟩

/-- Malformed: a restriction to commodity `3`. It constrains nothing, so the feasibility
predicate alone accepts the instance. -/
example : DirectedTwoCommodityIntegralFlowCommonTerminalsFeasible (restricted 3) ∧
    ¬ WellFormed (restricted 3) :=
  ⟨⟨ind, ind, two_flows.1, two_flows.2, two_flows.2, fun r hr u v _ _ => by
    simp only [List.mem_singleton] at hr; subst hr; simp⟩,
    fun h => absurd (h.2.2.2.2 _ (List.mem_singleton_self _)).2 (by decide)⟩

/-- Malformed: a restriction on `1 → 0`, which is not an arc. The flows do not use it, so the
feasibility predicate alone accepts the instance. -/
example : DirectedTwoCommodityIntegralFlowCommonTerminalsFeasible (one 2 1 1, [(1, 0, 1)]) ∧
    ¬ WellFormed ((one 2 1 1, [(1, 0, 1)]) :
        DirectedTwoCommodityIntegralFlowCommonTerminalsInstance) :=
  ⟨⟨ind, ind, two_flows.1, two_flows.2, two_flows.2, fun r hr u v hu hv => by
    simp only [List.mem_singleton] at hr; subst hr
    refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    simp only at hu hv
    simp [ind, hu]⟩,
    fun h => absurd (h.2.2.2.2 _ (List.mem_singleton_self _)).1 (by unfold arcs; decide)⟩

/-- Malformed: different sources `s₁ = 0` and `s₂ = 1`. -/
example : ¬ WellFormed (((2, [(0, 1, 2), (1, 0, 2)], (0, 1, 1), (1, 0, 1)), []) :
    DirectedTwoCommodityIntegralFlowCommonTerminalsInstance) :=
  fun h => absurd h.2.1 (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : directedTwoCommodityIntegralFlowCommonTerminalsDec [true] = false := by
  have h : bitDecode (α := DirectedTwoCommodityIntegralFlowCommonTerminalsInstance) [true] =
      none := rfl
  simp [directedTwoCommodityIntegralFlowCommonTerminalsDec, h]

end MetaMathlibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowCommonTerminals
