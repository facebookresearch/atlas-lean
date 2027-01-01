/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.KineticFluxProfiling
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tests for the scaled kinetic flux profiling model

On the two-metabolite chain $r \to c$ fed with labeled nutrient only at $r$, the steady state of
the scaled model is $(1/2, 3/4)$, the pathway is tree-shaped and the steady state satisfies the
tree recurrence; doubling the total concentrations changes the turnover rates but not the steady
state. When labeled nutrient also enters $c$, the tree recurrence fails, and two pathways on the
same chain have the same steady state $(1/2, 3/8)$ but different flux ratios, so the steady state
no longer determines them. For a single metabolite with labeled and unlabeled inflow $1$, outflow
$2$ and unit concentration, $1/2 + e^{-2t}/2$ solves the unlabeled-concentration system, and so,
divided by the concentration, the scaled model.
-/

namespace DomainsTest.Biology.SystemsBiology.KineticFluxProfiling

open Domains.Biology.SystemsBiology.KineticFluxProfiling LabelingPathway

-- The chain `0 → 1` with labeled and unlabeled inflow `4` at `0`, internal flux `2`, outflow `6`
-- at `0`, unlabeled inflow `2` and outflow `4` at `1`, and unit total concentrations.
noncomputable def chain : LabelingPathway (Fin 2) where
  labeledInflow := ![4, 0]
  unlabeledInflow := ![4, 2]
  outflow := ![6, 4]
  flux := !![0, 2; 0, 0]
  concentration := ![1, 1]
  labeledInflow_nonneg := by intro i; fin_cases i <;> norm_num
  unlabeledInflow_nonneg := by intro i; fin_cases i <;> norm_num
  outflow_nonneg := by intro i; fin_cases i <;> norm_num
  flux_nonneg := by intro i j; fin_cases i <;> fin_cases j <;> simp
  concentration_pos := by intro i; fin_cases i <;> norm_num
  inflow_eq_outflow := by intro i; fin_cases i <;> norm_num [Fin.sum_univ_two]
  reachable := by
    intro i
    fin_cases i
    · exact ⟨0, by norm_num, Relation.ReflTransGen.refl⟩
    · exact ⟨0, by norm_num, Relation.ReflTransGen.single (by simp)⟩

-- The steady state of the chain is `(1/2, 3/4)`.
theorem steadyState_chain : chain.steadyState = ![1 / 2, 3 / 4] := by
  rw [steadyState_eq_iff]
  intro i
  fin_cases i <;>
    simp [unlabeledFraction_eq, fluxRatio_apply, totalFlux_eq, chain, Fin.sum_univ_two] <;>
    norm_num

-- The chain is tree-shaped with root `0`.
theorem isTreeShaped_chain : chain.IsTreeShaped 0 fun _ => 0 := by
  rw [isTreeShaped_iff]
  refine ⟨fun a => ?_, fun i hi a => ?_, fun i => ?_⟩
  · fin_cases a <;> simp [chain]
  · fin_cases i
    · exact absurd rfl hi
    · fin_cases a <;> simp [chain]
  · fin_cases i
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (by simp [chain])

-- Labeled nutrient enters the chain only at its root.
theorem labeledInflow_chain : ∀ i, i ≠ 0 → chain.labeledInflow i = 0 := by
  intro i hi
  fin_cases i
  · exact absurd rfl hi
  · simp [chain]

-- The steady state of the chain satisfies the tree recurrence at its second metabolite.
example : chain.steadyState 1 = 1 - (1 - chain.unlabeledFraction 1) * (1 - chain.steadyState 0) :=
  chain.steadyState_eq_of_ne_root isTreeShaped_chain (by decide) (labeledInflow_chain 1 (by decide))

-- Doubling the total concentrations of the chain changes its turnover rates but not its steady
-- state.
example (i : Fin 2) :
    ∃ Q : LabelingPathway (Fin 2),
      Q.steadyState = chain.steadyState ∧ Q.turnoverRate i ≠ chain.turnoverRate i :=
  chain.exists_steadyState_eq_turnoverRate_ne i

-- A chain where labeled nutrient also enters `1`: internal flux `2`, outflow `6` at `0`, labeled
-- inflow `4`, unlabeled inflow `2` and outflow `8` at `1`.
noncomputable def chainA : LabelingPathway (Fin 2) where
  labeledInflow := ![4, 4]
  unlabeledInflow := ![4, 2]
  outflow := ![6, 8]
  flux := !![0, 2; 0, 0]
  concentration := ![1, 1]
  labeledInflow_nonneg := by intro i; fin_cases i <;> norm_num
  unlabeledInflow_nonneg := by intro i; fin_cases i <;> norm_num
  outflow_nonneg := by intro i; fin_cases i <;> norm_num
  flux_nonneg := by intro i j; fin_cases i <;> fin_cases j <;> simp
  concentration_pos := by intro i; fin_cases i <;> norm_num
  inflow_eq_outflow := by intro i; fin_cases i <;> norm_num [Fin.sum_univ_two]
  reachable := by
    intro i
    fin_cases i
    · exact ⟨0, by norm_num, Relation.ReflTransGen.refl⟩
    · exact ⟨1, by norm_num, Relation.ReflTransGen.refl⟩

-- The same chain with internal flux `4`, outflow `4` at `0`, labeled inflow `3`, unlabeled inflow
-- `1` and outflow `8` at `1`.
noncomputable def chainB : LabelingPathway (Fin 2) where
  labeledInflow := ![4, 3]
  unlabeledInflow := ![4, 1]
  outflow := ![4, 8]
  flux := !![0, 4; 0, 0]
  concentration := ![1, 1]
  labeledInflow_nonneg := by intro i; fin_cases i <;> norm_num
  unlabeledInflow_nonneg := by intro i; fin_cases i <;> norm_num
  outflow_nonneg := by intro i; fin_cases i <;> norm_num
  flux_nonneg := by intro i j; fin_cases i <;> fin_cases j <;> simp
  concentration_pos := by intro i; fin_cases i <;> norm_num
  inflow_eq_outflow := by intro i; fin_cases i <;> norm_num [Fin.sum_univ_two]
  reachable := by
    intro i
    fin_cases i
    · exact ⟨0, by norm_num, Relation.ReflTransGen.refl⟩
    · exact ⟨1, by norm_num, Relation.ReflTransGen.refl⟩

-- Both chains have the steady state `(1/2, 3/8)`.
theorem steadyState_chainA : chainA.steadyState = ![1 / 2, 3 / 8] := by
  rw [steadyState_eq_iff]
  intro i
  fin_cases i <;>
    simp [unlabeledFraction_eq, fluxRatio_apply, totalFlux_eq, chainA, Fin.sum_univ_two] <;>
    norm_num

theorem steadyState_chainB : chainB.steadyState = ![1 / 2, 3 / 8] := by
  rw [steadyState_eq_iff]
  intro i
  fin_cases i <;>
    simp [unlabeledFraction_eq, fluxRatio_apply, totalFlux_eq, chainB, Fin.sum_univ_two] <;>
    norm_num

-- The two chains are tree-shaped with the same root, but their flux ratios differ.
theorem isTreeShaped_chainA : chainA.IsTreeShaped 0 fun _ => 0 := by
  rw [isTreeShaped_iff]
  refine ⟨fun a => ?_, fun i hi a => ?_, fun i => ?_⟩
  · fin_cases a <;> simp [chainA]
  · fin_cases i
    · exact absurd rfl hi
    · fin_cases a <;> simp [chainA]
  · fin_cases i
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (by simp [chainA])

theorem isTreeShaped_chainB : chainB.IsTreeShaped 0 fun _ => 0 := by
  rw [isTreeShaped_iff]
  refine ⟨fun a => ?_, fun i hi a => ?_, fun i => ?_⟩
  · fin_cases a <;> simp [chainB]
  · fin_cases i
    · exact absurd rfl hi
    · fin_cases a <;> simp [chainB]
  · fin_cases i
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (by simp [chainB])

theorem unlabeledFraction_chainA_ne_chainB :
    chainA.unlabeledFraction 1 ≠ chainB.unlabeledFraction 1 := by
  norm_num [unlabeledFraction_eq, totalFlux_eq, chainA, chainB, Fin.sum_univ_two]

-- Without the condition on labeled inflow the tree recurrence fails: it would give `5/8` at `1`.
example : chainA.steadyState 1 ≠
    1 - (1 - chainA.unlabeledFraction 1) * (1 - chainA.steadyState 0) := by
  rw [steadyState_chainA]
  simp [unlabeledFraction_eq, totalFlux_eq, chainA, Fin.sum_univ_two]
  norm_num

-- So without the condition on labeled inflow the steady state does not determine the flux
-- ratios.
example : chainA.steadyState = chainB.steadyState ∧
    chainA.unlabeledFraction ≠ chainB.unlabeledFraction :=
  ⟨steadyState_chainA.trans steadyState_chainB.symm,
    fun h => unlabeledFraction_chainA_ne_chainB (congrFun h 1)⟩

-- One metabolite with labeled and unlabeled inflow `1`, outflow `2` and unit total concentration.
noncomputable def single : LabelingPathway (Fin 1) where
  labeledInflow := ![1]
  unlabeledInflow := ![1]
  outflow := ![2]
  flux := 0
  concentration := ![1]
  labeledInflow_nonneg := by intro i; fin_cases i; norm_num
  unlabeledInflow_nonneg := by intro i; fin_cases i; norm_num
  outflow_nonneg := by intro i; fin_cases i; norm_num
  flux_nonneg := by intro i j; simp
  concentration_pos := by intro i; fin_cases i; norm_num
  inflow_eq_outflow := by intro i; fin_cases i; norm_num
  reachable := by
    intro i
    fin_cases i
    exact ⟨0, by norm_num, Relation.ReflTransGen.refl⟩

-- Its unlabeled concentration `1/2 + e^{-2t}/2` solves the unlabeled-concentration system.
theorem isUnlabeledSolution_single :
    single.IsUnlabeledSolution fun t _ => 1 / 2 + Real.exp (-2 * t) / 2 := by
  refine single.isUnlabeledSolution_iff.2 ⟨?_, fun t _ => ?_⟩
  · funext i
    fin_cases i
    norm_num [single]
  · rw [hasDerivWithinAt_pi]
    intro i
    fin_cases i
    have h := ((((hasDerivAt_id' t).const_mul (-2)).exp).div_const 2).const_add (1 / 2)
    convert h.hasDerivWithinAt using 1
    rw [unlabeledField_apply]
    simp [single]
    ring

-- Divided by the concentration, it solves the scaled model.
example : single.IsScaledSolution fun t i =>
    (1 / 2 + Real.exp (-2 * t) / 2) / single.concentration i :=
  single.isScaledSolution_of_isUnlabeledSolution isUnlabeledSolution_single

end DomainsTest.Biology.SystemsBiology.KineticFluxProfiling
