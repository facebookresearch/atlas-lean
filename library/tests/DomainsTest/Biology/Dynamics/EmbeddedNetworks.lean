/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Dynamics.EmbeddedNetworks
import Mathlib.Analysis.Calculus.FDeriv.Add

namespace DomainsTest.Biology.Dynamics.EmbeddedNetworks

open MathlibExt.Biology.Dynamics.ComplexBalanced
open Domains.Biology.Dynamics.EmbeddedNetworks

/-- A fully open CFSTR on the species `A, B, C` (coordinates `0, 1, 2`): the flows
`0 ⇄ A`, `0 ⇄ B`, `0 ⇄ C` (reactions `0`–`5`) and `2A ⇄ A + B`, `A + B ⇄ A + C`
(reactions `6`–`9`). -/
def openNet : ReactionNetwork (Fin 3) (Fin 10) where
  src := ![![0, 0, 0], ![1, 0, 0], ![0, 0, 0], ![0, 1, 0], ![0, 0, 0], ![0, 0, 1],
    ![2, 0, 0], ![1, 1, 0], ![1, 1, 0], ![1, 0, 1]]
  prod := ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0], ![0, 0, 0], ![0, 0, 1], ![0, 0, 0],
    ![1, 1, 0], ![2, 0, 0], ![1, 0, 1], ![1, 1, 0]]

-- The network contains every inflow and every outflow reaction.
example : IsFullyOpen openNet := by
  unfold IsFullyOpen IsCFSTR
  decide

-- So its stoichiometric subspace is all of `ℝ³`, and every species has a flow-type subnetwork.
example : openNet.stoichiometricSubspace = ⊤ :=
  stoichiometricSubspace_eq_top_of_isCFSTR _ (by unfold IsCFSTR; decide)

example (s : Fin 3) : ∃ R' : Finset (Fin 10), IsFlowTypeSubnetwork openNet s R' :=
  isFlowTypeSubnetwork_of_isFullyOpen _ (by unfold IsFullyOpen IsCFSTR; decide) s

/-- Drop the reactions `2A → A + B` and `A + B → A + C`, keeping reactions `0`–`5`, `7`, `9`. -/
def keptReactions : Finset (Fin 10) := {0, 1, 2, 3, 4, 5, 7, 9}

-- These reactions involve the species `A` and `B`.
example : InvolvesAll openNet {0, 1} keptReactions := by
  unfold InvolvesAll
  decide

-- Deleting `C` turns `0 ⇄ C` into the trivial `0 → 0`, which is discarded, and `A + C → A + B`
-- into `A → A + B`: six reactions remain, `0 ⇄ A`, `0 ⇄ B`, `A + B → 2A` and `A → A + B`.
example : (embeddedReactions openNet {0, 1} keptReactions).card = 6 := by decide

-- The embedded network keeps both outflows, so it is a CFSTR on `A, B`.
example : IsCFSTR (embeddedNetwork openNet {0, 1} keptReactions) := by
  unfold IsCFSTR
  decide

-- The embedded network is a CFSTR, so its stoichiometric subspace is all of `ℝ²`.
example : (embeddedNetwork openNet {0, 1} keptReactions).stoichiometricSubspace = ⊤ :=
  stoichiometricSubspace_eq_top_of_isCFSTR _ (by unfold IsCFSTR; decide)

/-- The reactions `A → 2A` (`false`) and `2A → A` (`true`) on one species. -/
def unitAuto : ReactionNetwork Unit Bool :=
  ⟨fun r _ => if r then 2 else 1, fun r _ => if r then 1 else 2⟩

-- `A ⇄ 2A` is a flow-type subnetwork for `A` although neither reaction is a flow reaction: with
-- unit rates, `g(x) = x - x²` vanishes at `x = 1` and `g'(1) = 1 - 2 = -1`.
example : IsFlowTypeSubnetwork unitAuto () Finset.univ := by
  refine ⟨Finset.univ_nonempty, fun _ _ t ht => absurd (Subsingleton.elim t ()) ht, fun _ => 1,
    fun _ _ => one_pos, ?_, ?_⟩
  · norm_num [unitAuto]
  · norm_num [unitAuto]

/-- The flows on one species: reaction `false` is the inflow `0 → A`, reaction `true` the
outflow `A → 0`. -/
def unitFlow : ReactionNetwork Unit Bool :=
  ⟨fun r _ => if r then 1 else 0, fun r _ => if r then 0 else 1⟩

-- With unit rates the mass-action field of `0 ⇄ A` is `x ↦ 1 - x`, with derivative `-1`.
theorem unitFlow_field :
    unitFlow.massActionField (fun _ => 1) = fun x => (fun _ => (1 : ℝ)) - x := by
  funext x u
  simp [ReactionNetwork.massActionField, unitFlow]
  ring

theorem unitFlow_fderiv (x : Unit → ℝ) : fderiv ℝ (unitFlow.massActionField (fun _ => 1)) x =
    -ContinuousLinearMap.id ℝ (Unit → ℝ) := by
  rw [unitFlow_field, fderiv_const_sub, fderiv_fun_id]

theorem unitFlow_top : unitFlow.stoichiometricSubspace = ⊤ :=
  stoichiometricSubspace_eq_top_of_isCFSTR _ fun _ => ⟨true, rfl, rfl⟩

-- So `x = 1` is an exponentially stable steady state: the Jacobian is `-1`, whose characteristic
-- polynomial `X + 1` has the single root `-1`.
example : IsExponentiallyStable unitFlow (fun _ => 1) (fun _ => 1) := by
  have hJ : jacobian unitFlow (fun _ => 1) (fun _ => 1) = -1 := by
    rw [jacobian, unitFlow_fderiv]
    ext i j
    simp
  have hchar : (jacobian unitFlow (fun _ => 1) (fun _ => 1)).charpoly.map (algebraMap ℝ ℂ) =
      Polynomial.X - Polynomial.C (-1) := by
    rw [hJ, Matrix.charpoly, Matrix.det_unique, Matrix.charmatrix_apply_eq]
    simp
  refine ⟨⟨by rw [unitFlow_field]; simp, by rw [unitFlow_fderiv, unitFlow_top]; simp⟩, ?_, ?_⟩
  · rw [hchar, Polynomial.rootMultiplicity_X_sub_C, unitFlow_top, finrank_top]
    simp
  · rw [hchar, Polynomial.roots_X_sub_C]
    intro z hz _
    rw [Multiset.mem_singleton.mp hz]
    norm_num

-- In particular `0 ⇄ A` admits one nondegenerate positive steady state.
example : AdmitsNondegenerateSteadyStates unitFlow 1 := by
  refine ⟨fun _ => 1, fun _ => one_pos, fun _ => 1, {fun _ => 1}, by simp, ?_⟩
  intro x hx
  rw [Finset.mem_singleton.mp hx]
  refine ⟨⟨fun _ => zero_le_one, by simp⟩, fun _ => one_pos, ?_, ?_⟩
  · rw [unitFlow_field]
    simp
  · rw [unitFlow_fderiv, unitFlow_top]
    simp

-- Under mass-action kinetics, the vector field of `openNet` is its mass-action vector field.
example (κ : Fin 10 → ℝ) :
    kineticsField massActionKinetics openNet κ = openNet.massActionField κ :=
  kineticsField_massActionKinetics openNet κ

-- Mass-action kinetics with parameter `0` gives the rate `0`.
example (y y' : Fin 3 → ℕ) (x : Fin 3 → ℝ) : massActionKinetics y y' 0 x = 0 := by
  simp [massActionKinetics]

end DomainsTest.Biology.Dynamics.EmbeddedNetworks
