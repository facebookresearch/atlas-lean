/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Externalities.VarianTotalEffort
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Tests for `Domains.Economics.Externalities.VarianTotalEffort`

Reliability `P t = 1 - exp (-t)` for `t ≥ 0`. Agent `0` has benefit `10` and unit cost `2`
(ratio `5`), agent `1` has benefit `1` and unit cost `1` (ratio `1`). Their stand-alone optima are
`log 5` and `0`, and the unique equilibrium has agent `0` alone exert `log 5`, although agent `1`
has the lower cost. The social optimum has the cheaper agent `1` exert `log 11`, strictly more
than `log 5`. Adding an agent `2` with benefit `20` and cost `2` (ratio `10`) cannot lower
equilibrium reliability under total effort.
-/

namespace DomainsTest.Economics.Externalities.VarianTotalEffort

open Finset MathlibExt.GameTheory MathlibExt.Economics.SystemReliability
open Domains.Economics.Externalities.VarianTotalEffort
open Set (Ici mem_Ici)
open scoped NNReal

/-- Two agents: benefits `10, 1`, unit costs `2, 1`. -/
noncomputable def G2 : Params (Fin 2) where
  P := expReliability
  monotone_P := expReliability_spec.1
  P_mem_Icc := expReliability_spec.2.1
  agg := .totalEffort
  v := ![10, 1]
  c := ![2, 1]
  v_pos := Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩
  c_pos := Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩

/-- Three agents: agent `2` with benefit `20` and unit cost `2` joins. -/
noncomputable def G3 : Params (Fin 3) where
  P := expReliability
  monotone_P := expReliability_spec.1
  P_mem_Icc := expReliability_spec.2.1
  agg := .totalEffort
  v := ![10, 1, 20]
  c := ![2, 1, 2]
  v_pos := Fin.forall_fin_succ.2 ⟨by norm_num, Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩⟩
  c_pos := Fin.forall_fin_succ.2 ⟨by norm_num, Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩⟩

-- The stand-alone optima, from the module's `isStandaloneOptimum_log`: `log 5` and `log 1 = 0`.
theorem standalone_zero : IsStandaloneOptimum G2 0 (Real.log 5).toNNReal := by
  have := isStandaloneOptimum_log (G := G2) rfl (i := 0) (by norm_num [G2])
  norm_num [G2] at this
  exact this

theorem standalone_one : IsStandaloneOptimum G2 1 0 := by
  have := isStandaloneOptimum_log (G := G2) rfl (i := 1) (by norm_num [G2])
  norm_num [G2] at this
  exact this

theorem xbar_spec : ∀ i, IsStandaloneOptimum G2 i (![(Real.log 5).toNNReal, 0] i) :=
  Fin.forall_fin_two.2 ⟨standalone_zero, standalone_one⟩

theorem sup'_xbar :
    univ.sup' univ_nonempty ![(Real.log 5).toNNReal, 0] = (Real.log 5).toNNReal :=
  le_antisymm (sup'_le _ _ fun b _ => by fin_cases b <;> simp)
    (le_sup' (f := ![(Real.log 5).toNNReal, 0]) (mem_univ (0 : Fin 2)))

-- Agent `0` alone has the largest benefit-cost ratio, so it alone provides all the effort.
theorem isNash_G2 : (game G2).IsNash (Pi.single 0 (Real.log 5).toNNReal) := by
  rw [isNash_iff_eq_single rfl expReliability_spec.2.2.1 expReliability_spec.2.2.2 xbar_spec
    (k := 0) (Fin.forall_fin_two.2 ⟨fun h => absurd rfl h, fun _ => by norm_num [G2]⟩),
    sup'_xbar]

-- Clause (3): the active agent `0` has the higher unit cost.
example : 0 < (Pi.single 0 (Real.log 5).toNNReal : Fin 2 → ℝ≥0) 0 ∧ G2.c 1 < G2.c 0 :=
  ⟨by simp [Real.log_pos (by norm_num : (1 : ℝ) < 5)], by norm_num [G2]⟩

/-- One agent with benefit `11 = 10 + 1` and unit cost `1`: its stand-alone problem is the social
problem of `G2` with all effort on the cheapest agent. -/
noncomputable def G1 : Params (Fin 1) where
  P := expReliability
  monotone_P := expReliability_spec.1
  P_mem_Icc := expReliability_spec.2.1
  agg := .totalEffort
  v := fun _ => 11
  c := fun _ => 1
  v_pos := fun _ => by norm_num
  c_pos := fun _ => by norm_num

-- The social optimum of `G2`: the cheaper agent `1` exerts `log 11`.
theorem isSocialOptimum_G2 : IsSocialOptimum G2 (Pi.single 1 (Real.log 11).toNNReal) := by
  have hl : 0 ≤ Real.log 11 := Real.log_nonneg (by norm_num)
  have hopt := isStandaloneOptimum_log (G := G1) rfl (i := 0) (by norm_num [G1])
  norm_num [G1] at hopt
  intro z
  have h := hopt (z 0 + z 1)
  simp only [cost, G2, Fin.sum_univ_two, Aggregation.eval, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), NNReal.coe_zero, zero_add,
    Real.coe_toNNReal _ hl, NNReal.coe_add] at h ⊢
  nlinarith [(z 0).coe_nonneg]

-- Clause (2) at this equilibrium, strictly: `log 5 < log 11`.
example : ∑ i, (Pi.single 0 (Real.log 5).toNNReal : Fin 2 → ℝ≥0) i <
    ∑ i, (Pi.single 1 (Real.log 11).toNNReal : Fin 2 → ℝ≥0) i :=
  (sum_le_sum_of_isNash_of_isSocialOptimum rfl expReliability_spec.2.2.1 expReliability_spec.2.2.2
    isNash_G2 isSocialOptimum_G2).2 (by simp) (by simp [Real.log_pos (by norm_num : (1 : ℝ) < 11)])

-- Clause (4): adding agent `2` cannot lower equilibrium reliability under total effort.
example {x' : Fin 3 → ℝ≥0} (hx' : (game G3).IsNash x') :
    G2.P (G2.agg.eval fun i => ((Pi.single 0 (Real.log 5).toNNReal : Fin 2 → ℝ≥0) i : ℝ)) ≤
      G3.P (G3.agg.eval fun i => (x' i : ℝ)) :=
  reliability_le_of_embedding_totalEffort Fin.castSuccEmb rfl rfl rfl
    (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    expReliability_spec.2.2.1 expReliability_spec.2.2.2 isNash_G2 hx'

end DomainsTest.Economics.Externalities.VarianTotalEffort
