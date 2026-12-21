/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Exchange.DifferentialInformation
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Inseparable
import Mathlib.Topology.Order
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# Tests for differential information economies

* A one-agent, one-state economy over `ℝ` whose agent prefers nothing to anything: the endowment
  allocation with the evaluation price is a nontrivial equilibrium, both by the general
  construction and through the wanted definition with `ℝ` as an ordered Hausdorff locally convex
  space.
* When the agent prefers the zero bundle to every bundle, that pair is not even a quasi-equilibrium.
* Outside the source's hypotheses: `ℝ` with the indiscrete topology is no ordered Hausdorff locally
  convex space, so the wanted definition cannot take it, but the general construction builds the
  same one-agent economy over it, where the endowment allocation is feasible and individually
  rational.
-/

open WantedExt.Economics.DifferentialInformationEconomyWanted
open Domains.Economics.Exchange.DifferentialInformation

namespace DomainsTest.Economics.Exchange.DifferentialInformation

/-- The partition of the one state into one part. -/
def onePart : Finpartition (Finset.univ : Finset Unit) :=
  Finpartition.indiscrete (by simp)

/-- One agent, one state, endowment `1`, and a preference relation `pref`. -/
def oneAgent (pref : ∀ i, ↥(consumptionSet ℝ Unit (fun _ : Fin 1 => onePart) i) →
    Set ↥(consumptionSet ℝ Unit (fun _ : Fin 1 => onePart) i)) : EconomyData ℝ Unit 1 where
  info _ := onePart
  pref := pref
  endow _ _ := 1
  endow_mem _ := ⟨fun _ => zero_le_one, fun _ _ _ => rfl⟩
  total_nonzero h := by simpa using congrFun h ()
  agents_nonempty := le_rfl

/-- The agent prefers nothing to anything. -/
def satiated : EconomyData ℝ Unit 1 := oneAgent fun _ _ => ∅

/-- The endowment allocation. -/
def atEndowment (d : EconomyData ℝ Unit 1) : Allocation ℝ Unit d :=
  fun i => ⟨d.endow i, d.endow_mem i⟩

/-- The price that evaluates a bundle at the one state. -/
def evaluation : (Unit → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ()

theorem evaluation_ne_zero : evaluation ≠ 0 := fun h => by
  simpa [evaluation] using congrArg (fun p : (Unit → ℝ) →L[ℝ] ℝ => p fun _ => 1) h

/-- With satiated preferences, the endowment allocation and the evaluation price form an
equilibrium. -/
theorem isEquilibrium_satiated :
    (differentialInformationEconomy satiated).IsEquilibrium (atEndowment satiated, evaluation) :=
  ⟨⟨rfl, evaluation_ne_zero, fun _ => le_rfl, fun _ _ h => h.elim⟩, fun _ _ h => h.elim⟩

/-- That equilibrium is nontrivial: the zero bundle costs less than the endowment. -/
theorem isNontrivial_satiated :
    (differentialInformationEconomy satiated).IsNontrivial (atEndowment satiated, evaluation) :=
  ⟨isEquilibrium_satiated.1, 0, 0, ⟨le_rfl, fun _ _ _ => rfl⟩, by simp [evaluation, satiated,
    oneAgent]⟩

/-- The agent prefers the zero bundle to every bundle. -/
def prefersZero : EconomyData ℝ Unit 1 := oneAgent fun _ _ => {⟨0, le_rfl, fun _ _ _ => rfl⟩}

/-- When the agent prefers the zero bundle to every bundle, the endowment allocation and the
evaluation price form no quasi-equilibrium: the preferred bundle is cheaper than the endowment. -/
theorem not_isQuasiEquilibrium_prefersZero :
    ¬(differentialInformationEconomy prefersZero).IsQuasiEquilibrium
      (atEndowment prefersZero, evaluation) := by
  rintro ⟨-, -, -, h⟩
  have := h 0 ⟨0, le_rfl, fun _ _ _ => rfl⟩ rfl
  norm_num [evaluation, prefersZero, oneAgent] at this

/-- `ℝ` with its order and topology is an ordered Hausdorff locally convex space. -/
theorem realOrderedHausdorffLCS : OrderedHausdorffLCS ℝ :=
  { add_le_add_left := fun _ _ h c => (add_le_add_iff_left c).2 h
    smul_mono := fun _ _ _ hc h => smul_le_smul_of_nonneg_left h hc
    continuous_add := inferInstance
    continuous_smul := inferInstance
    isT2 := inferInstance
    locallyConvex := inferInstance
    positive_cone_closed := isClosed_Ici }

/-- Through the wanted definition, the same pair is a nontrivial equilibrium. -/
example : (WantedExt.Economics.DifferentialInformationEconomyWanted.differentialInformationEconomy
    ℝ Unit realOrderedHausdorffLCS 1 satiated).IsNontrivial (atEndowment satiated, evaluation) :=
  isNontrivial_satiated

/-- The wanted definition is the general construction. -/
example (hE : OrderedHausdorffLCS ℝ) (d : EconomyData ℝ Unit 1) :
    WantedExt.Economics.DifferentialInformationEconomyWanted.differentialInformationEconomy
      ℝ Unit hE 1 d = differentialInformationEconomy d :=
  rfl

/-- `ℝ` with the indiscrete topology. -/
def IndiscreteReal : Type := ℝ

instance : AddCommGroup IndiscreteReal := inferInstanceAs (AddCommGroup ℝ)
instance : Module ℝ IndiscreteReal := inferInstanceAs (Module ℝ ℝ)
instance : PartialOrder IndiscreteReal := inferInstanceAs (PartialOrder ℝ)
instance : TopologicalSpace IndiscreteReal := ⊤

/-- The indiscrete topology is not Hausdorff, so `IndiscreteReal` is no ordered Hausdorff
locally convex space, and the wanted definition cannot take it. -/
theorem not_orderedHausdorffLCS_indiscreteReal : ¬OrderedHausdorffLCS IndiscreteReal := by
  intro h
  have := h.isT2
  have hsep : Inseparable (0 : IndiscreteReal) (1 : ℝ) := nhds_top.trans nhds_top.symm
  exact zero_ne_one (α := ℝ) hsep.eq

/-- The same one-agent economy over `IndiscreteReal`. -/
def indiscreteEconomy : EconomyData IndiscreteReal Unit 1 where
  info _ := onePart
  pref _ _ := ∅
  endow _ _ := (1 : ℝ)
  endow_mem _ := ⟨fun _ => zero_le_one (α := ℝ), fun _ _ _ => rfl⟩
  total_nonzero := satiated.total_nonzero
  agents_nonempty := le_rfl

/-- The general construction applies there: the endowment allocation is feasible and
individually rational. -/
example : (differentialInformationEconomy indiscreteEconomy).IsFeasible
      (fun i => ⟨indiscreteEconomy.endow i, indiscreteEconomy.endow_mem i⟩) ∧
    (differentialInformationEconomy indiscreteEconomy).IsIndividuallyRational
      (fun i => ⟨indiscreteEconomy.endow i, indiscreteEconomy.endow_mem i⟩) :=
  ⟨rfl, fun _ h => h⟩

end DomainsTest.Economics.Exchange.DifferentialInformation
