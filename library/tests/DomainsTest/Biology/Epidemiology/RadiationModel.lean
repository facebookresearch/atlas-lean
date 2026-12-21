/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.RadiationModel
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the radiation model of commuting fluxes

On three locations with populations `2`, `4`, `6`, commuter counts `12`, `6`, `0`
and distances from the origin `2`, `4`, the tests check the radiation weight
identity at both destinations, the prefix-sum, telescoping and outflow identities
for the enumeration by increasing distance, and order preservation, including a
tied-distance case.

Sources: M. Tizzoni, P. Bajardi, A. Decuyper, et al., "On the use of human mobility proxies
for modeling epidemics", PLoS Computational Biology 10(7) (2014) e1003716, Materials and
Methods, radiation model Eq. (1), doi:10.1371/journal.pcbi.1003716; F. Simini,
M. C. González, A. Maritan, A.-L. Barabási, "A universal model for mobility and migration
patterns", Nature 484 (2012) 96–100, doi:10.1038/nature10856.
-/

@[expose] public section

namespace DomainsTest.Biology.RadiationModel

open WantedExt.Biology.RadiationModelWanted
open scoped BigOperators

private def pop : Fin 3 → ℝ := ![2, 4, 6]
private def comm : Fin 3 → ℝ := ![12, 6, 0]
private def dist : Fin 3 → Fin 3 → ℝ := ![![0, 2, 4], ![2, 0, 2], ![4, 2, 0]]
private def dist' : Fin 3 → Fin 3 → ℝ := ![![0, 5, 7], ![5, 0, 5], ![7, 5, 0]]
private def distT : Fin 3 → Fin 3 → ℝ := ![![0, 3, 3], ![3, 0, 3], ![3, 3, 0]]
private def distT' : Fin 3 → Fin 3 → ℝ := ![![0, 9, 9], ![9, 0, 9], ![9, 9, 0]]

private def eTo (k : Fin 2) : {j : Fin 3 // j ≠ 0} :=
  ⟨⟨k.val + 1, by have h2 := k.2; omega⟩, by fin_cases k <;> decide⟩
private def eInv (j : {j : Fin 3 // j ≠ 0}) : Fin 2 :=
  ⟨j.val.val - 1, by
    have h3 := j.val.2
    have hv : j.val.val ≠ 0 := fun hh => j.2 (Fin.ext hh)
    omega⟩
private def e : Fin 2 ≃ {j : Fin 3 // j ≠ 0} where
  toFun := eTo
  invFun := eInv
  left_inv k := by
    apply Fin.ext
    change k.val + 1 - 1 = k.val
    omega
  right_inv j := by
    have h3 := j.val.2
    have hv : j.val.val ≠ 0 := fun hh => j.2 (Fin.ext hh)
    apply Subtype.ext
    apply Fin.ext
    change j.val.val - 1 + 1 = j.val.val
    omega

private theorem he0 : ↑(e 0) = (1 : Fin 3) := rfl
private theorem he1 : ↑(e 1) = (2 : Fin 3) := rfl
private theorem hpop : ∀ j, 0 < pop j := by
  intro j
  fin_cases j <;> norm_num [pop]
private theorem hcomm : ∀ j, 0 ≤ comm j := by
  intro j
  fin_cases j <;> norm_num [comm]
private theorem hdist : ∀ j k, 0 ≤ dist j k := by
  intro j k
  fin_cases j <;> fin_cases k <;> norm_num [dist]
private theorem hdist' : ∀ j k, 0 ≤ dist' j k := by
  intro j k
  fin_cases j <;> fin_cases k <;> norm_num [dist']
private theorem hdistT : ∀ j k, 0 ≤ distT j k := by
  intro j k
  fin_cases j <;> fin_cases k <;> norm_num [distT]
private theorem hdistT' : ∀ j k, 0 ≤ distT' j k := by
  intro j k
  fin_cases j <;> fin_cases k <;> norm_num [distT']
private theorem hmono : StrictMono (fun k => dist 0 ↑(e k)) := by
  intro a b hab
  fin_cases a <;> fin_cases b
  · simp at hab
  · change dist (0 : Fin 3) 1 < dist 0 2
    norm_num [dist]
  · simp at hab
  · simp at hab
private theorem hp0 : pop 0 = 2 := by norm_num [pop]
private theorem hp1 : pop 1 = 4 := by norm_num [pop]
private theorem hp2 : pop 2 = 6 := by norm_num [pop]
private theorem hc0 : comm 0 = 12 := by norm_num [comm]
private theorem M_value : (∑ j, pop j) = 12 := by
  obtain ⟨_, hB, _⟩ := radiationModel_properties pop comm dist hpop hcomm hdist 0
  obtain ⟨_, _, _, _, hB5, _, _, _, _, _, _⟩ := hB 2 e hmono
  have herase : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
  rw [hB5, herase, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), hp0, hp1, hp2]
  norm_num
private theorem s_one : interveningPopulation pop dist 0 1 = 0 := by
  obtain ⟨_, hB, _⟩ := radiationModel_properties pop comm dist hpop hcomm hdist 0
  obtain ⟨_, hB2, _, _, _, _, _, _, _, _, _⟩ := hB 2 e hmono
  exact hB2 (by decide : 0 < 2)
private theorem s_two : interveningPopulation pop dist 0 2 = 4 := by
  obtain ⟨_, hB, _⟩ := radiationModel_properties pop comm dist hpop hcomm hdist 0
  obtain ⟨hB1, _, _, _, _, _, _, _, _, _, _⟩ := hB 2 e hmono
  have h := hB1 1
  have hsing : Finset.univ.filter (fun a : Fin 2 => a < 1) = {0} := by decide
  have hpop1 : pop ↑(e 0) = 4 := by
    rw [he0]
    norm_num [pop]
  simp only [hsing, Finset.sum_singleton] at h
  rw [hpop1] at h
  exact h
private theorem f_one : flux pop comm dist 0 1 = 8 := by
  simp only [flux]
  rw [s_one]
  norm_num [pop, comm]
private theorem weight_one :
    pop 0 * pop 1 / ((pop 0 + 0) * (pop 0 + pop 1 + 0)) = 2 / 3 := by
  obtain ⟨hA, _, _⟩ := radiationModel_properties pop comm dist hpop hcomm hdist 0
  have h1 := hA 1 (by decide)
  rw [s_one] at h1
  rw [h1]
  norm_num [pop]
private theorem weight_two :
    pop 0 * pop 2 / ((pop 0 + 4) * (pop 0 + pop 2 + 4)) = 1 / 6 := by
  obtain ⟨hA, _, _⟩ := radiationModel_properties pop comm dist hpop hcomm hdist 0
  have h2 := hA 2 (by decide)
  rw [s_two] at h2
  rw [h2]
  norm_num [pop]
private theorem prefix_zero :
    (∑ k ∈ Finset.univ.filter (fun k : Fin 2 => k.val < 0), flux pop comm dist 0 ↑(e k)) =
      comm 0 * (1 - pop 0 / (pop 0 + 0)) := by
  obtain ⟨_, hB, _⟩ := radiationModel_properties pop comm dist hpop hcomm hdist 0
  obtain ⟨_, _, _, hB4, _, _, _, _, _, _, _⟩ := hB 2 e hmono
  have h := hB4 0 (by decide)
  have hempty : Finset.univ.filter (fun k : Fin 2 => k.val < 0) = ∅ := by decide
  rw [hempty, Finset.sum_empty, Finset.sum_empty] at h
  rw [hempty, Finset.sum_empty]
  exact h
private theorem prefix_one :
    (∑ k ∈ Finset.univ.filter (fun k : Fin 2 => k.val < 1), flux pop comm dist 0 ↑(e k)) = 8 := by
  obtain ⟨_, hB, _⟩ := radiationModel_properties pop comm dist hpop hcomm hdist 0
  obtain ⟨_, _, _, hB4, _, _, _, _, _, _, _⟩ := hB 2 e hmono
  have h := hB4 1 (by decide)
  have hsing : Finset.univ.filter (fun k : Fin 2 => k.val < 1) = {0} := by decide
  rw [h]
  simp only [hsing, Finset.sum_singleton, he0, hp1, hc0, hp0]
  norm_num
private theorem prefix_two :
    (∑ k ∈ Finset.univ.filter (fun k : Fin 2 => k.val < 2), flux pop comm dist 0 ↑(e k)) = 10 := by
  obtain ⟨_, hB, _⟩ := radiationModel_properties pop comm dist hpop hcomm hdist 0
  obtain ⟨_, _, _, hB4, _, _, _, _, _, _, _⟩ := hB 2 e hmono
  have h := hB4 2 (by decide)
  have huniv2 : Finset.univ.filter (fun k : Fin 2 => k.val < 2) = Finset.univ := by decide
  have u2 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [h, huniv2, u2, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), hc0, hp0]
  change 12 * (1 - 2 / (2 + (pop 1 + pop 2))) = 10
  norm_num [pop]
private theorem step_recurrence :
    interveningPopulation pop dist 0 2 =
      interveningPopulation pop dist 0 1 + pop 1 := by
  obtain ⟨_, hB, _⟩ := radiationModel_properties pop comm dist hpop hcomm hdist 0
  obtain ⟨_, _, hB3, _, _, _, _, _, _, _, _⟩ := hB 2 e hmono
  exact hB3 ⟨0, by decide⟩ (by decide)
private theorem outflow_value :
    (∑ j ∈ Finset.univ.erase 0, flux pop comm dist 0 j) = 10 := by
  obtain ⟨_, hB, _⟩ := radiationModel_properties pop comm dist hpop hcomm hdist 0
  obtain ⟨_, _, _, _, _, _, hB7, _, _, _, _⟩ := hB 2 e hmono
  rw [hB7, hc0, hp0, M_value]
  norm_num
private theorem outflow_value_dest :
    (∑ j ∈ Finset.univ.erase 0, flux pop comm dist 0 j) = 10 := by
  obtain ⟨_, hB, _⟩ := radiationModel_properties pop comm dist hpop hcomm hdist 0
  obtain ⟨_, _, _, _, _, hB6, _, _, _, _, _⟩ := hB 2 e hmono
  have herase : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
  rw [hB6, herase, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), hp0, hp1, hp2, hc0]
  norm_num
private theorem shortfall_value :
    comm 0 - (∑ j ∈ Finset.univ.erase 0, flux pop comm dist 0 j) = 2 := by
  obtain ⟨_, hB, _⟩ := radiationModel_properties pop comm dist hpop hcomm hdist 0
  obtain ⟨_, _, _, _, _, _, _, hB8, _, _, _⟩ := hB 2 e hmono
  rw [hB8, hc0, hp0, M_value]
  norm_num
private theorem outflow_bounds :
    0 ≤ (∑ j ∈ Finset.univ.erase 0, flux pop comm dist 0 j) ∧
      (∑ j ∈ Finset.univ.erase 0, flux pop comm dist 0 j) ≤ 12 := by
  obtain ⟨_, hB, _⟩ := radiationModel_properties pop comm dist hpop hcomm hdist 0
  obtain ⟨_, _, _, _, _, _, _, _, h9, h10, _⟩ := hB 2 e hmono
  rw [hc0] at h10
  exact ⟨h9, h10⟩
private theorem outflow_strict :
    (∑ j ∈ Finset.univ.erase 0, flux pop comm dist 0 j) < 12 := by
  obtain ⟨_, hB, _⟩ := radiationModel_properties pop comm dist hpop hcomm hdist 0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hB11⟩ := hB 2 e hmono
  have hTpos : 0 < comm 0 := by norm_num [comm]
  have h := (hB11 hTpos).1
  rw [hc0] at h
  exact h
private theorem rel_shortfall_value :
    (comm 0 - (∑ j ∈ Finset.univ.erase 0, flux pop comm dist 0 j)) / comm 0 = 1 / 6 := by
  obtain ⟨_, hB, _⟩ := radiationModel_properties pop comm dist hpop hcomm hdist 0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hB11⟩ := hB 2 e hmono
  have hTpos : 0 < comm 0 := by norm_num [comm]
  rw [(hB11 hTpos).2, hp0, M_value]
  norm_num
private theorem order_strict : ∀ j ∈ Finset.univ.erase (0 : Fin 3),
    ∀ k ∈ Finset.univ.erase 0, dist' 0 k ≤ dist' 0 j ↔ dist 0 k ≤ dist 0 j := by
  intro j hj k hk
  fin_cases j <;> fin_cases k
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hk (by decide)
  · norm_num [dist, dist']
  · norm_num [dist, dist']
  · exact absurd hk (by decide)
  · norm_num [dist, dist']
  · norm_num [dist, dist']
private theorem ip_order_strict :
    interveningPopulation pop dist' 0 1 = interveningPopulation pop dist 0 1 := by
  obtain ⟨_, _, hC⟩ := radiationModel_properties pop comm dist hpop hcomm hdist 0
  exact (hC dist' hdist' order_strict 1 (by decide)).1
private theorem flux_order_strict :
    flux pop comm dist' 0 1 = flux pop comm dist 0 1 := by
  obtain ⟨_, _, hC⟩ := radiationModel_properties pop comm dist hpop hcomm hdist 0
  exact (hC dist' hdist' order_strict 1 (by decide)).2
private theorem flux_order_strict_value : flux pop comm dist' 0 1 = 8 := by
  rw [flux_order_strict]
  exact f_one
private theorem order_tie : ∀ j ∈ Finset.univ.erase (0 : Fin 3),
    ∀ k ∈ Finset.univ.erase 0, distT' 0 k ≤ distT' 0 j ↔ distT 0 k ≤ distT 0 j := by
  intro j hj k hk
  fin_cases j <;> fin_cases k
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hk (by decide)
  · norm_num [distT, distT']
  · norm_num [distT, distT']
  · exact absurd hk (by decide)
  · norm_num [distT, distT']
  · norm_num [distT, distT']
private theorem ip_order_tie :
    interveningPopulation pop distT' 0 1 = interveningPopulation pop distT 0 1 := by
  obtain ⟨_, _, hC⟩ := radiationModel_properties pop comm distT hpop hcomm hdistT 0
  exact (hC distT' hdistT' order_tie 1 (by decide)).1
private theorem flux_order_tie :
    flux pop comm distT' 0 1 = flux pop comm distT 0 1 := by
  obtain ⟨_, _, hC⟩ := radiationModel_properties pop comm distT hpop hcomm hdistT 0
  exact (hC distT' hdistT' order_tie 1 (by decide)).2
private theorem sT_one : interveningPopulation pop distT 0 1 = 6 := by
  simp only [interveningPopulation]
  have h2 : (∑ k ∈ ({2} : Finset (Fin 3)), pop k) = 6 := by
    rw [Finset.sum_singleton]
    norm_num [pop]
  rw [← h2]
  refine Finset.sum_congr ?_ (fun k _ => rfl)
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  fin_cases k <;> simp [distT]
private theorem tie_flux_one : flux pop comm distT 0 1 = 1 := by
  simp only [flux]
  rw [sT_one]
  norm_num [pop, comm]
private theorem tie_flux_value : flux pop comm distT' 0 1 = 1 := by
  rw [flux_order_tie]
  exact tie_flux_one

end DomainsTest.Biology.RadiationModel
