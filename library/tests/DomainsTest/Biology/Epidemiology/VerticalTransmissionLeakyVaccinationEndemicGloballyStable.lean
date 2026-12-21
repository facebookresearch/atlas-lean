/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.VerticalTransmissionLeakyVaccinationEndemicGloballyStable

/-!
# Tests for global stability in the SVEIL model

Both extreme vaccine susceptibilities are allowed. In the first case the initial state
has four zero coordinates and has no infectious individuals yet.
-/

open Filter Topology
open Domains.Biology.Epidemiology.VerticalTransmissionLeakyVaccination
open WantedExt.Biology.Epidemiology.VerticalTransmissionLeakyVaccinationWanted
open MathlibExt.Analysis.ODE (solidSimplex)

namespace DomainsTest.Biology.Epidemiology.VerticalTransmissionLeakyVaccinationEndemicGloballyStable

private noncomputable def perfect : Params := ⟨1, 8, 0, 1, 0, 0, 0, 1, 1 / 2, 0, 0⟩

private noncomputable def endemic : State :=
  Sum.elim (Sum.elim ![1 / 4] ![1 / 8, 1 / 8]) ![1 / 4, 1 / 4]

private noncomputable def exposed : State := Sum.elim (Sum.elim ![1] ![0, 0]) ![0, 0]

-- Perfect protection with no waning: the solution from an entirely exposed population
-- tends to the endemic equilibrium, not the disease-free one.
example : ∃ x : ℝ → State, x 0 = exposed ∧ IsSolution perfect x ∧ Tendsto x atTop (𝓝 endemic) := by
  have hp : perfect.IsAdmissible := by constructor <;> norm_num [perfect]
  have h₀ : exposed ∈ feasible := by
    norm_num [feasible, solidSimplex, exposed, Sum.forall, Fin.forall_fin_one, Fin.forall_fin_two,
      Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two]
  have hz : endemic ∈ feasible := by
    norm_num [feasible, solidSimplex, endemic, Sum.forall, Fin.forall_fin_one, Fin.forall_fin_two,
      Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two]
  have hf : field perfect endemic = 0 := by
    norm_num [funext_iff, Sum.forall, Fin.forall_fin_one, Fin.forall_fin_two, field,
      perfect, endemic]
  obtain ⟨x, hx₀, hx⟩ := exists_isSolution hp h₀
  refine ⟨x, hx₀, hx, (endemic_globallyStable hp rfl rfl (by norm_num [perfect])
    (by norm_num [perfect]) (by norm_num [perfect]) ?_ hz hf (by norm_num [endemic])).2 x hx
    (hx₀.symm ▸ h₀) ?_⟩
  · norm_num [R0, RE, RI, RL, susceptiblePool, S0, V0, perfect]
  · norm_num [hx₀, exposed]

private noncomputable def leaky : Params := ⟨1, 12, 0, 2, 0, 1, 1, 1, 1 / 3, 1, 3⟩

private noncomputable def endemicLeaky : State :=
  Sum.elim (Sum.elim ![1 / 4] ![1 / 24, 1 / 24]) ![3 / 10, 1 / 5]

-- With full susceptibility after vaccination and unequal recovery rates, a single
-- initial radius suffices for all forward solutions and all times.
example : ∃ δ > 0, ∀ x : ℝ → State, IsSolution leaky x → x 0 ∈ feasible →
    ‖x 0 - endemicLeaky‖ < δ → ∀ t, 0 ≤ t → ‖x t - endemicLeaky‖ < 1 / 100 := by
  have hp : leaky.IsAdmissible := by constructor <;> norm_num [leaky]
  have hz : endemicLeaky ∈ feasible := by
    norm_num [feasible, solidSimplex, endemicLeaky, Sum.forall, Fin.forall_fin_one,
      Fin.forall_fin_two, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two]
  have hf : field leaky endemicLeaky = 0 := by
    norm_num [funext_iff, Sum.forall, Fin.forall_fin_one, Fin.forall_fin_two, field,
      leaky, endemicLeaky]
  refine (endemic_globallyStable hp rfl rfl (by norm_num [leaky]) (by norm_num [leaky])
    (by norm_num [leaky]) ?_ hz hf (by norm_num [endemicLeaky])).1 _ (by norm_num)
  norm_num [R0, RE, RI, RL, susceptiblePool, S0, V0, leaky]

end DomainsTest.Biology.Epidemiology.VerticalTransmissionLeakyVaccinationEndemicGloballyStable
