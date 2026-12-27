/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Dynamics.MassActionEquilibriumBounds
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Data.Fin.VecNotation

/-! Tests for the positive equilibria of mass-action networks: the $(1, 2, 1)$ network
`0 → X`, `2X → X`, whose mass-action field is `κ₀ - κ₁ x²`. It has full rank, two distinct
sources and a positive flux, and for the rate constants `κ₀ = 4`, `κ₁ = 1` its only positive
equilibrium is `x = 2`, which is not a degenerate steady state (the derivative there is `-4`). The
degenerate alternative: for `X → 2X`, `X → 0` with the rate constants `κ₀ = κ₁ = 1`, the field
vanishes identically, every positive point is an equilibrium, and every point is a degenerate
steady state. -/

namespace DomainsTest.Biology.Dynamics.MassActionEquilibriumBounds

open MathlibExt.Biology.Dynamics.ComplexBalanced
open Domains.Biology.Dynamics.MassActionEquilibriumBounds
open Domains.Biology.Dynamics.MassActionInjectivity (IsDegenerateSteadyState)
open WantedExt.Biology.Biophysics.SiphonPersistenceWanted (IsConsistent stoich)

/-- The network `0 → X`, `2X → X` on the one species `X`. -/
private def net : ReactionNetwork Unit (Fin 2) where
  src := ![fun _ => 0, fun _ => 2]
  prod := ![fun _ => 1, fun _ => 1]

/-- The reaction vectors `1` and `-1` span the line. -/
private theorem net_stoichiometricSubspace : net.stoichiometricSubspace = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro v
  have h0 : (fun s => (net.prod 0 s : ℝ) - net.src 0 s) ∈ net.stoichiometricSubspace :=
    Submodule.subset_span ⟨0, rfl⟩
  convert net.stoichiometricSubspace.smul_mem (v ()) h0 using 1
  ext s
  simp [net]

-- The network has full rank `1`.
example : stoichiometricRank net = 1 := by
  rw [stoichiometricRank, net_stoichiometricSubspace, finrank_top,
    Module.finrank_fintype_fun_eq_card, Fintype.card_unit]

-- It has two distinct sources, `0` and `2X`.
example : (sources net).card = 2 := by
  decide

-- The flux `(1, 1)` is positive and in the kernel of the stoichiometric matrix.
example : IsConsistent net :=
  ⟨fun _ => 1, fun _ => one_pos, fun j => by simp [stoich, net, Fin.sum_univ_two]; norm_num⟩

/-- For rate constants `κ`, the mass-action field of the network is `κ₀ - κ₁ x²`. -/
private theorem massActionField_net (κ : Fin 2 → ℝ) (x : Unit → ℝ) :
    net.massActionField κ x = fun _ => κ 0 - κ 1 * x () ^ 2 := by
  ext s
  simp [ReactionNetwork.massActionField, net, Fin.sum_univ_two]
  ring

-- For the rate constants `κ₀ = 4`, `κ₁ = 1`, the only positive equilibrium is `x = 2`.
example : positiveEquilibria net ![4, 1] = {fun _ => 2} := by
  ext x
  simp only [positiveEquilibria, massActionField_net, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hpos, hzero⟩
    have h4 : (4 : ℝ) - 1 * x () ^ 2 = 0 := by simpa using congrFun hzero ()
    have hx : x () = 2 := by nlinarith [hpos ()]
    funext s
    exact hx
  · rintro rfl
    exact ⟨fun _ => two_pos, by funext s; norm_num⟩

-- The equilibrium `x = 2` is not a degenerate steady state: the Jacobian there is multiplication
-- by `-4`.
example : ¬ IsDegenerateSteadyState net ![4, 1] (fun _ => 2) := by
  have hderiv : HasFDerivAt (net.massActionField ![4, 1])
      ((-4 : ℝ) • ContinuousLinearMap.id ℝ (Unit → ℝ)) (fun _ => 2) := by
    rw [show net.massActionField ![4, 1] = fun x _ => 4 - 1 * x () ^ 2 from
      funext fun x => by simp [massActionField_net]]
    refine hasFDerivAt_pi'' fun i => ?_
    cases i
    have h := ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit => ℝ) ()).hasFDerivAt
      (x := fun _ => (2 : ℝ))).pow 2).const_mul 1).const_sub 4
    refine h.congr_fderiv ?_
    ext v
    simp
    norm_num
  rintro ⟨-, hker⟩
  refine hker (eq_bot_iff.2 fun v hv => ?_)
  rw [Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hderiv.fderiv] at hv
  rw [Submodule.mem_bot]
  simpa using hv.1

/-- The network `X → 2X`, `X → 0` on the one species `X`. -/
private def net₂ : ReactionNetwork Unit (Fin 2) where
  src := ![fun _ => 1, fun _ => 1]
  prod := ![fun _ => 2, fun _ => 0]

/-- For the rate constants `κ₀ = κ₁ = 1`, the mass-action field `x - x` vanishes identically. -/
private theorem massActionField_net₂ : net₂.massActionField ![1, 1] = 0 := by
  funext x s
  simp [ReactionNetwork.massActionField, net₂, Fin.sum_univ_two]
  ring

-- Every positive point is an equilibrium ...
example : positiveEquilibria net₂ ![1, 1] = {x | ∀ s, 0 < x s} := by
  ext x
  simp [positiveEquilibria, massActionField_net₂]

-- ... and every point is a degenerate steady state: the Jacobian vanishes on the reaction vector
-- `1`.
example (x : Unit → ℝ) : IsDegenerateSteadyState net₂ ![1, 1] x := by
  refine ⟨by simp [massActionField_net₂], fun hbot => ?_⟩
  have hmem : (fun _ => (1 : ℝ)) ∈ net₂.stoichiometricSubspace := by
    have h0 : (fun s => (net₂.prod 0 s : ℝ) - net₂.src 0 s) ∈ net₂.stoichiometricSubspace :=
      Submodule.subset_span ⟨0, rfl⟩
    convert h0 using 1
    funext s
    simp [net₂]
    norm_num
  have hker : (fun _ => (1 : ℝ)) ∈
      LinearMap.ker (fderiv ℝ (net₂.massActionField ![1, 1]) x).toLinearMap ⊓
        net₂.stoichiometricSubspace := by
    refine Submodule.mem_inf.2 ⟨?_, hmem⟩
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    simp [massActionField_net₂]
  rw [hbot, Submodule.mem_bot] at hker
  exact one_ne_zero (congrFun hker ())

end DomainsTest.Biology.Dynamics.MassActionEquilibriumBounds
