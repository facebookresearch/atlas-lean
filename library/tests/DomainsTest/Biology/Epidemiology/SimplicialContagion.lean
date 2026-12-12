/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SimplicialContagion
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Set.Basic

/-!
# Tests for the simplicial contagion mean-field equation

Concrete corollaries of `WantedExt.Biology.SimplicialContagionWanted.mean_field_equation`.
On two vertices (`N = 2`) at order `D = 1`, the full complex has computed average degree
`1`: the expected-density identity, the mean-field derivative together with the SIS
reduction at effective transmission `a = 1`, the interior endemic equilibrium `r* = 1 / 2`
with threshold `a / μ = 2`, and the disease-free equilibrium. The threshold boundary case
`a = μ` uses infection parameter `β 1 = 1 / 2` with recovery `μ = 1 / 2`, giving zero
disease-free slope, unit ratio and the continuous endemic branch. On three vertices
(`N = 3`) at order `D = 2`, the full 2-simplex has computed average degrees `2` and `1`,
and the mean-field derivative gains the `ω = 2` channel `β 2 ρ ^ 2 (1 - ρ)` through
2-simplices.
-/

namespace DomainsTest.Biology.SimplicialContagion

open Set Filter
open scoped BigOperators Topology

/-- The only 1-simplex of the full complex on two vertices is the single edge. -/
private theorem incident_one_full_two (i : Fin 2) :
    WantedExt.Biology.SimplicialContagionWanted.incidentSimplices
      (⊤ : AbstractSimplicialComplex (Fin 2)) 1 i = {{0, 1}} := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  ext σ
  simp only [WantedExt.Biology.SimplicialContagionWanted.incidentSimplices,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨hmem, hcard, hi⟩
    have hσ : σ = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ σ)
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    rw [hσ, huniv]
  · intro h
    rw [h]
    have hmem2 : ∀ j : Fin 2, j ∈ ({0, 1} : Finset (Fin 2)) := by decide
    refine ⟨Finset.nonempty_iff_ne_empty.mpr (by decide), by decide, hmem2 i⟩

/-- The full complex on two vertices has average 1-degree `1`. -/
private theorem avg_degree_full_two :
    WantedExt.Biology.SimplicialContagionWanted.averageDegree
      (⊤ : AbstractSimplicialComplex (Fin 2)) 1 = 1 := by
  have hdeg : ∀ i : Fin 2,
      WantedExt.Biology.SimplicialContagionWanted.generalizedDegree
        (⊤ : AbstractSimplicialComplex (Fin 2)) 1 i = 1 := by
    intro i
    simp only [WantedExt.Biology.SimplicialContagionWanted.generalizedDegree,
      incident_one_full_two i, Finset.card_singleton]
  simp only [WantedExt.Biology.SimplicialContagionWanted.averageDegree,
    Fin.sum_univ_two, hdeg]
  norm_num

/-- The only 2-simplex of the full complex on three vertices is the triangle. -/
private theorem incident_two_full_three (i : Fin 3) :
    WantedExt.Biology.SimplicialContagionWanted.incidentSimplices
      (⊤ : AbstractSimplicialComplex (Fin 3)) 2 i = {{0, 1, 2}} := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  ext σ
  simp only [WantedExt.Biology.SimplicialContagionWanted.incidentSimplices,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨hmem, hcard, hi⟩
    have hσ : σ = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ σ)
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    rw [hσ, huniv]
  · intro h
    rw [h]
    have hmem3 : ∀ j : Fin 3, j ∈ ({0, 1, 2} : Finset (Fin 3)) := by decide
    refine ⟨Finset.nonempty_iff_ne_empty.mpr (by decide), by decide, hmem3 i⟩

/-- The full 2-simplex has average 2-degree `1`. -/
private theorem avg_degree_two_full_three :
    WantedExt.Biology.SimplicialContagionWanted.averageDegree
      (⊤ : AbstractSimplicialComplex (Fin 3)) 2 = 1 := by
  have hdeg : ∀ i : Fin 3,
      WantedExt.Biology.SimplicialContagionWanted.generalizedDegree
        (⊤ : AbstractSimplicialComplex (Fin 3)) 2 i = 1 := by
    intro i
    simp only [WantedExt.Biology.SimplicialContagionWanted.generalizedDegree,
      incident_two_full_three i, Finset.card_singleton]
  simp only [WantedExt.Biology.SimplicialContagionWanted.averageDegree,
    Fin.sum_univ_three, hdeg]
  norm_num

/-- The 1-simplices at vertex `0` of the full 2-simplex are its two edges. -/
private theorem incident_one_full_three_zero :
    WantedExt.Biology.SimplicialContagionWanted.incidentSimplices
      (⊤ : AbstractSimplicialComplex (Fin 3)) 1 0 = {{0, 1}, {0, 2}} := by
  ext σ
  simp only [WantedExt.Biology.SimplicialContagionWanted.incidentSimplices,
    Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hmem, hcard, hi⟩
    have herase : (σ.erase 0).card = 1 := by
      rw [Finset.card_erase_of_mem hi]
      omega
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp herase
    have hbmem : b ∈ σ.erase 0 := hb ▸ Finset.mem_singleton_self b
    have hb0 : b ≠ 0 := Finset.ne_of_mem_erase hbmem
    have hall : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide
    rcases hall b with rfl | rfl | rfl
    · exact absurd rfl hb0
    · have hins := Finset.insert_erase hi
      rw [hb] at hins
      exact Or.inl hins.symm
    · have hins := Finset.insert_erase hi
      rw [hb] at hins
      exact Or.inr hins.symm
  · rintro (rfl | rfl)
    · refine ⟨Finset.nonempty_iff_ne_empty.mpr (by decide), by decide, by decide⟩
    · refine ⟨Finset.nonempty_iff_ne_empty.mpr (by decide), by decide, by decide⟩

/-- The 1-simplices at vertex `1` of the full 2-simplex are its two edges. -/
private theorem incident_one_full_three_one :
    WantedExt.Biology.SimplicialContagionWanted.incidentSimplices
      (⊤ : AbstractSimplicialComplex (Fin 3)) 1 1 = {{0, 1}, {1, 2}} := by
  ext σ
  simp only [WantedExt.Biology.SimplicialContagionWanted.incidentSimplices,
    Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hmem, hcard, hi⟩
    have herase : (σ.erase 1).card = 1 := by
      rw [Finset.card_erase_of_mem hi]
      omega
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp herase
    have hbmem : b ∈ σ.erase 1 := hb ▸ Finset.mem_singleton_self b
    have hb1 : b ≠ 1 := Finset.ne_of_mem_erase hbmem
    have hall : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide
    rcases hall b with rfl | rfl | rfl
    · have hins := Finset.insert_erase hi
      rw [hb, show (insert (1 : Fin 3) {0} : Finset (Fin 3)) = {0, 1} from by decide] at hins
      exact Or.inl hins.symm
    · exact absurd rfl hb1
    · have hins := Finset.insert_erase hi
      rw [hb] at hins
      exact Or.inr hins.symm
  · rintro (rfl | rfl)
    · refine ⟨Finset.nonempty_iff_ne_empty.mpr (by decide), by decide, by decide⟩
    · refine ⟨Finset.nonempty_iff_ne_empty.mpr (by decide), by decide, by decide⟩

/-- The 1-simplices at vertex `2` of the full 2-simplex are its two edges. -/
private theorem incident_one_full_three_two :
    WantedExt.Biology.SimplicialContagionWanted.incidentSimplices
      (⊤ : AbstractSimplicialComplex (Fin 3)) 1 2 = {{0, 2}, {1, 2}} := by
  ext σ
  simp only [WantedExt.Biology.SimplicialContagionWanted.incidentSimplices,
    Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hmem, hcard, hi⟩
    have herase : (σ.erase 2).card = 1 := by
      rw [Finset.card_erase_of_mem hi]
      omega
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp herase
    have hbmem : b ∈ σ.erase 2 := hb ▸ Finset.mem_singleton_self b
    have hb2 : b ≠ 2 := Finset.ne_of_mem_erase hbmem
    have hall : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide
    rcases hall b with rfl | rfl | rfl
    · have hins := Finset.insert_erase hi
      rw [hb, show (insert (2 : Fin 3) {0} : Finset (Fin 3)) = {0, 2} from by decide] at hins
      exact Or.inl hins.symm
    · have hins := Finset.insert_erase hi
      rw [hb, show (insert (2 : Fin 3) {1} : Finset (Fin 3)) = {1, 2} from by decide] at hins
      exact Or.inr hins.symm
    · exact absurd rfl hb2
  · rintro (rfl | rfl)
    · refine ⟨Finset.nonempty_iff_ne_empty.mpr (by decide), by decide, by decide⟩
    · refine ⟨Finset.nonempty_iff_ne_empty.mpr (by decide), by decide, by decide⟩

/-- The full 2-simplex has average 1-degree `2`. -/
private theorem avg_degree_one_full_three :
    WantedExt.Biology.SimplicialContagionWanted.averageDegree
      (⊤ : AbstractSimplicialComplex (Fin 3)) 1 = 2 := by
  have hdeg0 : WantedExt.Biology.SimplicialContagionWanted.generalizedDegree
      (⊤ : AbstractSimplicialComplex (Fin 3)) 1 0 = 2 := by
    simp only [WantedExt.Biology.SimplicialContagionWanted.generalizedDegree,
      incident_one_full_three_zero]
    exact Finset.card_pair (by decide)
  have hdeg1 : WantedExt.Biology.SimplicialContagionWanted.generalizedDegree
      (⊤ : AbstractSimplicialComplex (Fin 3)) 1 1 = 2 := by
    simp only [WantedExt.Biology.SimplicialContagionWanted.generalizedDegree,
      incident_one_full_three_one]
    exact Finset.card_pair (by decide)
  have hdeg2 : WantedExt.Biology.SimplicialContagionWanted.generalizedDegree
      (⊤ : AbstractSimplicialComplex (Fin 3)) 1 2 = 2 := by
    simp only [WantedExt.Biology.SimplicialContagionWanted.generalizedDegree,
      incident_one_full_three_two]
    exact Finset.card_pair (by decide)
  simp only [WantedExt.Biology.SimplicialContagionWanted.averageDegree,
    Fin.sum_univ_three, hdeg0, hdeg1, hdeg2]
  norm_num

/-- The expected-density identity on two vertices. -/
private theorem expected_density_two
    (ρ : ℝ → ℝ) (hρ : ∀ t, 0 ≤ t → ρ t ∈ Icc 0 1)
    (law : ℝ → (Fin 2 → Bool) → ℝ)
    (hmixing : ∀ t, 0 ≤ t → ∀ x : Fin 2 → Bool,
      law t x = ∏ i : Fin 2, if x i then ρ t else 1 - ρ t)
    (hbalance : ∀ t, 0 ≤ t → HasDerivAt ρ
      (∑ x : Fin 2 → Bool, law t x *
        WantedExt.Biology.SimplicialContagionWanted.microscopicDrift
          (⊤ : AbstractSimplicialComplex (Fin 2)) 1 (fun _ => 1) (1 / 2) x) t) :
    ∀ t, 0 ≤ t → (∑ x : Fin 2 → Bool, law t x *
      WantedExt.Biology.SimplicialContagionWanted.density x) = ρ t := by
  have hmain := WantedExt.Biology.SimplicialContagionWanted.mean_field_equation
    (⊤ : AbstractSimplicialComplex (Fin 2)) 1
    le_rfl (by decide) (by decide) (fun _ => (1 : ℝ)) (fun ω _ => ⟨zero_le_one, le_rfl⟩)
    (1 / 2 : ℝ) ⟨by norm_num, by norm_num⟩ ρ hρ law hmixing hbalance
  exact hmain.1

/-- The mean-field derivative at order one with unit average degree. -/
private theorem meanfield_deriv_one
    (ρ : ℝ → ℝ) (hρ : ∀ t, 0 ≤ t → ρ t ∈ Icc 0 1)
    (law : ℝ → (Fin 2 → Bool) → ℝ)
    (hmixing : ∀ t, 0 ≤ t → ∀ x : Fin 2 → Bool,
      law t x = ∏ i : Fin 2, if x i then ρ t else 1 - ρ t)
    (hbalance : ∀ t, 0 ≤ t → HasDerivAt ρ
      (∑ x : Fin 2 → Bool, law t x *
        WantedExt.Biology.SimplicialContagionWanted.microscopicDrift
          (⊤ : AbstractSimplicialComplex (Fin 2)) 1 (fun _ => 1) (1 / 2) x) t) :
    ∀ t, 0 ≤ t → HasDerivAt ρ (-(1 / 2) * ρ t + ρ t * (1 - ρ t)) t := by
  have hmain := WantedExt.Biology.SimplicialContagionWanted.mean_field_equation
    (⊤ : AbstractSimplicialComplex (Fin 2)) 1
    le_rfl (by decide) (by decide) (fun _ => (1 : ℝ)) (fun ω _ => ⟨zero_le_one, le_rfl⟩)
    (1 / 2 : ℝ) ⟨by norm_num, by norm_num⟩ ρ hρ law hmixing hbalance
  intro t ht
  have h2 := hmain.2.1 t ht
  refine h2.congr_deriv ?_
  have hS : (∑ ω ∈ Finset.Icc 1 1, (fun _ => (1 : ℝ)) ω *
      WantedExt.Biology.SimplicialContagionWanted.averageDegree
        (⊤ : AbstractSimplicialComplex (Fin 2)) ω * ρ t ^ ω * (1 - ρ t))
      = ρ t * (1 - ρ t) := by
    simp only [Finset.Icc_self, Finset.sum_singleton, avg_degree_full_two]
    ring
  rw [hS]

/-- The SIS reduction at effective transmission `a = 1`. -/
private theorem sis_reduction_one
    (ρ : ℝ → ℝ) (hρ : ∀ t, 0 ≤ t → ρ t ∈ Icc 0 1)
    (law : ℝ → (Fin 2 → Bool) → ℝ)
    (hmixing : ∀ t, 0 ≤ t → ∀ x : Fin 2 → Bool,
      law t x = ∏ i : Fin 2, if x i then ρ t else 1 - ρ t)
    (hbalance : ∀ t, 0 ≤ t → HasDerivAt ρ
      (∑ x : Fin 2 → Bool, law t x *
        WantedExt.Biology.SimplicialContagionWanted.microscopicDrift
          (⊤ : AbstractSimplicialComplex (Fin 2)) 1 (fun _ => 1) (1 / 2) x) t) :
    MathlibExt.Biology.Epidemiology.SIS.IsSolution 1 (1 / 2) 1 (fun t => 1 - ρ t) ρ := by
  have hmain := WantedExt.Biology.SimplicialContagionWanted.mean_field_equation
    (⊤ : AbstractSimplicialComplex (Fin 2)) 1
    le_rfl (by decide) (by decide) (fun _ => (1 : ℝ)) (fun ω _ => ⟨zero_le_one, le_rfl⟩)
    (1 / 2 : ℝ) ⟨by norm_num, by norm_num⟩ ρ hρ law hmixing hbalance
  have h3 := hmain.2.2 rfl
  have ha1 : (fun _ => (1 : ℝ)) 1 *
      WantedExt.Biology.SimplicialContagionWanted.averageDegree
        (⊤ : AbstractSimplicialComplex (Fin 2)) 1 = 1 := by
    rw [avg_degree_full_two]; simp
  simp only [ha1] at h3
  obtain ⟨hSIS, -, -, -, -, -, -, -⟩ := h3
  exact hSIS

/-- The interior endemic equilibrium `r* = 1 / 2` with threshold `a / μ = 2`. -/
private theorem endemic_equilibrium_half
    (ρ : ℝ → ℝ) (hρ : ∀ t, 0 ≤ t → ρ t ∈ Icc 0 1)
    (law : ℝ → (Fin 2 → Bool) → ℝ)
    (hmixing : ∀ t, 0 ≤ t → ∀ x : Fin 2 → Bool,
      law t x = ∏ i : Fin 2, if x i then ρ t else 1 - ρ t)
    (hbalance : ∀ t, 0 ≤ t → HasDerivAt ρ
      (∑ x : Fin 2 → Bool, law t x *
        WantedExt.Biology.SimplicialContagionWanted.microscopicDrift
          (⊤ : AbstractSimplicialComplex (Fin 2)) 1 (fun _ => 1) (1 / 2) x) t) :
    WantedExt.Biology.SimplicialContagionWanted.meanField
        (⊤ : AbstractSimplicialComplex (Fin 2)) 1 (fun _ => 1) (1 / 2) (1 / 2)
      = 0 ∧ (1 : ℝ) < 1 / (1 / 2) := by
  have hmain := WantedExt.Biology.SimplicialContagionWanted.mean_field_equation
    (⊤ : AbstractSimplicialComplex (Fin 2)) 1
    le_rfl (by decide) (by decide) (fun _ => (1 : ℝ)) (fun ω _ => ⟨zero_le_one, le_rfl⟩)
    (1 / 2 : ℝ) ⟨by norm_num, by norm_num⟩ ρ hρ law hmixing hbalance
  have h3 := hmain.2.2 rfl
  have ha1 : (fun _ => (1 : ℝ)) 1 *
      WantedExt.Biology.SimplicialContagionWanted.averageDegree
        (⊤ : AbstractSimplicialComplex (Fin 2)) 1 = 1 := by
    rw [avg_degree_full_two]; simp
  simp only [ha1] at h3
  obtain ⟨-, -, -, h4, -, h6, -, -⟩ := h3
  have hmem : (1 / 2 : ℝ) ∈ Ioc 0 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨(h4 (1 / 2) hmem).mpr ⟨by norm_num, by norm_num⟩, ?_⟩
  exact h6.mp (by norm_num)

/-- The disease-free equilibrium `0`, while full infection `1` is not an equilibrium. -/
private theorem equilibria_zero_one
    (ρ : ℝ → ℝ) (hρ : ∀ t, 0 ≤ t → ρ t ∈ Icc 0 1)
    (law : ℝ → (Fin 2 → Bool) → ℝ)
    (hmixing : ∀ t, 0 ≤ t → ∀ x : Fin 2 → Bool,
      law t x = ∏ i : Fin 2, if x i then ρ t else 1 - ρ t)
    (hbalance : ∀ t, 0 ≤ t → HasDerivAt ρ
      (∑ x : Fin 2 → Bool, law t x *
        WantedExt.Biology.SimplicialContagionWanted.microscopicDrift
          (⊤ : AbstractSimplicialComplex (Fin 2)) 1 (fun _ => 1) (1 / 2) x) t) :
    WantedExt.Biology.SimplicialContagionWanted.meanField
        (⊤ : AbstractSimplicialComplex (Fin 2)) 1 (fun _ => 1) (1 / 2) 0
      = 0 ∧
      WantedExt.Biology.SimplicialContagionWanted.meanField
          (⊤ : AbstractSimplicialComplex (Fin 2)) 1 (fun _ => 1) (1 / 2) 1
        ≠ 0 := by
  have hmain := WantedExt.Biology.SimplicialContagionWanted.mean_field_equation
    (⊤ : AbstractSimplicialComplex (Fin 2)) 1
    le_rfl (by decide) (by decide) (fun _ => (1 : ℝ)) (fun ω _ => ⟨zero_le_one, le_rfl⟩)
    (1 / 2 : ℝ) ⟨by norm_num, by norm_num⟩ ρ hρ law hmixing hbalance
  have h3 := hmain.2.2 rfl
  have ha1 : (fun _ => (1 : ℝ)) 1 *
      WantedExt.Biology.SimplicialContagionWanted.averageDegree
        (⊤ : AbstractSimplicialComplex (Fin 2)) 1 = 1 := by
    rw [avg_degree_full_two]; simp
  simp only [ha1] at h3
  obtain ⟨-, h2, h3c, -, -, -, -, -⟩ := h3
  refine ⟨h2, ?_⟩
  intro hcon
  have hne := (h3c one_ne_zero 1).mp hcon
  rcases hne with h | h
  · exact absurd h (by norm_num)
  · exact absurd h (by norm_num)

/-- The threshold boundary case `a = μ`: zero slope, unit ratio, continuous branch. -/
private theorem threshold_boundary_half
    (ρ : ℝ → ℝ) (hρ : ∀ t, 0 ≤ t → ρ t ∈ Icc 0 1)
    (law : ℝ → (Fin 2 → Bool) → ℝ)
    (hmixing : ∀ t, 0 ≤ t → ∀ x : Fin 2 → Bool,
      law t x = ∏ i : Fin 2, if x i then ρ t else 1 - ρ t)
    (hbalance : ∀ t, 0 ≤ t → HasDerivAt ρ
      (∑ x : Fin 2 → Bool, law t x *
        WantedExt.Biology.SimplicialContagionWanted.microscopicDrift
          (⊤ : AbstractSimplicialComplex (Fin 2)) 1 (fun _ => 1 / 2) (1 / 2) x) t) :
    HasDerivAt (WantedExt.Biology.SimplicialContagionWanted.meanField
        (⊤ : AbstractSimplicialComplex (Fin 2)) 1 (fun _ => 1 / 2) (1 / 2)) 0 0 ∧
      (1 / 2 : ℝ) / (1 / 2) = 1 ∧
      Filter.Tendsto (fun b : ℝ => 1 - (1 / 2) / b) (𝓝[>] (1 / 2)) (𝓝 0) := by
  have hmain := WantedExt.Biology.SimplicialContagionWanted.mean_field_equation
    (⊤ : AbstractSimplicialComplex (Fin 2)) 1
    le_rfl (by decide) (by decide) (fun _ => (1 / 2 : ℝ))
    (fun ω _ => ⟨by norm_num, by norm_num⟩)
    (1 / 2 : ℝ) ⟨by norm_num, by norm_num⟩ ρ hρ law hmixing hbalance
  have h3 := hmain.2.2 rfl
  have ha1 : (fun _ => (1 / 2 : ℝ)) 1 *
      WantedExt.Biology.SimplicialContagionWanted.averageDegree
        (⊤ : AbstractSimplicialComplex (Fin 2)) 1 = 1 / 2 := by
    rw [avg_degree_full_two]; simp
  simp only [ha1] at h3
  obtain ⟨-, -, -, -, h5, -, h7, h8⟩ := h3
  refine ⟨h5.congr_deriv (by norm_num), h7.mp (by norm_num), h8⟩

/-- The mean-field derivative at order two, with the `ω = 2` channel through 2-simplices. -/
private theorem meanfield_deriv_two (β : ℕ → ℝ) (hβ : ∀ ω ∈ Finset.Icc 1 2, β ω ∈ Icc 0 1)
    (μ : ℝ) (hμ : μ ∈ Ioc 0 1)
    (ρ : ℝ → ℝ) (hρ : ∀ t, 0 ≤ t → ρ t ∈ Icc 0 1)
    (law : ℝ → (Fin 3 → Bool) → ℝ)
    (hmixing : ∀ t, 0 ≤ t → ∀ x : Fin 3 → Bool,
      law t x = ∏ i : Fin 3, if x i then ρ t else 1 - ρ t)
    (hbalance : ∀ t, 0 ≤ t → HasDerivAt ρ
      (∑ x : Fin 3 → Bool, law t x *
        WantedExt.Biology.SimplicialContagionWanted.microscopicDrift
          (⊤ : AbstractSimplicialComplex (Fin 3)) 2 β μ x) t) :
    ∀ t, 0 ≤ t → HasDerivAt ρ
      (-μ * ρ t + 2 * β 1 * ρ t * (1 - ρ t) + β 2 * ρ t ^ 2 * (1 - ρ t)) t := by
  have hmain := WantedExt.Biology.SimplicialContagionWanted.mean_field_equation
    (⊤ : AbstractSimplicialComplex (Fin 3)) 2
    (by decide) (by decide) (by decide) β hβ μ hμ ρ hρ law hmixing hbalance
  intro t ht
  have h2 := hmain.2.1 t ht
  refine h2.congr_deriv ?_
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have hS : (∑ ω ∈ Finset.Icc 1 2, β ω *
      WantedExt.Biology.SimplicialContagionWanted.averageDegree
        (⊤ : AbstractSimplicialComplex (Fin 3)) ω * ρ t ^ ω * (1 - ρ t))
      = 2 * β 1 * ρ t * (1 - ρ t) + β 2 * ρ t ^ 2 * (1 - ρ t) := by
    rw [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), avg_degree_one_full_three,
      avg_degree_two_full_three]
    ring
  rw [hS]
  ring

end DomainsTest.Biology.SimplicialContagion
