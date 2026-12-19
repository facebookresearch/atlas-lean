/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.NIMFASpectralThresholdNimfaSpectralThreshold

/-!
# Tests for the NIMFA spectral epidemic threshold

The two-vertex complete graph `K₂` is connected and `1`-regular, so
`WantedExt.Biology.NIMFASpectralThresholdWanted.nimfa_spectral_threshold` applies: its
adjacency spectral radius is `1`, a positive eigenvalue dominating all eigenvalues in real
part, the NIMFA colonization matrix is irreducible, and the persistence number is `τ`.

The three-vertex complete graph `K₃` is connected and `2`-regular, so the theorem pins
non-boundary values: its adjacency spectral radius is `2`, a positive eigenvalue dominating
all eigenvalues in real part, and the persistence number is `2 * β / δ`.

The path graph `P₃` on three vertices is connected, so the theorem applies through its
general case: the persistence number is `τ * ρ` with `ρ` positive, an eigenvalue, and
dominating all eigenvalues in real part.
-/

namespace DomainsTest.Biology.NIMFASpectralThresholdNimfaSpectralThreshold

open Domains.Biology.NIMFASpectralThresholdNimfaSpectralThreshold
open WantedExt.Biology.NIMFASpectralThresholdWanted
open MathlibExt.Biology.Ecology

attribute [-instance] SimpleGraph.Top.adjDecidable

open Classical in
private theorem top_fin_two_connected : (⊤ : SimpleGraph (Fin 2)).Connected where
  preconnected u v := by
    by_cases huv : u = v
    · subst huv
      exact ⟨SimpleGraph.Walk.nil⟩
    · exact ⟨SimpleGraph.Walk.cons ((SimpleGraph.top_adj u v).mpr huv)
        SimpleGraph.Walk.nil⟩

private theorem card_fin_two : 2 ≤ Fintype.card (Fin 2) := by simp

open Classical in
private theorem regular_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).IsRegularOfDegree 1 := by
  intro v
  have hdeg : (⊤ : SimpleGraph (Fin 2)).degree v = Fintype.card (Fin 2) - 1 := by
    simp_rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter, SimpleGraph.top_adj,
      Finset.filter_ne]
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  rw [hdeg, Fintype.card_fin]

open Classical in
theorem k2_persistenceNumber (β δ : ℝ) (hβ : 0 < β) (hδ : 0 < δ) :
    LevinsNetwork.persistenceNumber (β • (⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ)
      (fun _ => δ) = β / δ := by
  have h := nimfa_spectral_threshold (⊤ : SimpleGraph (Fin 2)) top_fin_two_connected
    card_fin_two β δ hβ hδ
  have hPN : LevinsNetwork.persistenceNumber (β • (⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ)
      (fun _ => δ) = β / δ * (spectralRadius ℂ
        (((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ).map (algebraMap ℝ ℂ))).toReal :=
    h.2.2.1
  have hρ1 : (spectralRadius ℂ
      (((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ).map (algebraMap ℝ ℂ))).toReal =
      ((1 : ℕ) : ℝ) :=
    h.2.2.2 1 regular_top_fin_two
  rw [hPN, hρ1, Nat.cast_one, mul_one]

open Classical in
theorem k2_spectral_facts :
    (spectralRadius ℂ
      (((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ).map (algebraMap ℝ ℂ))).toReal = 1 ∧
    ((1 : ℝ) : ℂ) ∈ spectrum ℂ
      (((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ).map (algebraMap ℝ ℂ)) ∧
    ∀ μ ∈ spectrum ℂ
      (((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ).map (algebraMap ℝ ℂ)), μ.re ≤ 1 := by
  have h := nimfa_spectral_threshold (⊤ : SimpleGraph (Fin 2)) top_fin_two_connected
    card_fin_two 2 1 (by norm_num) (by norm_num)
  have hρ1 : (spectralRadius ℂ
      (((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ).map (algebraMap ℝ ℂ))).toReal =
      ((1 : ℕ) : ℝ) :=
    h.2.2.2 1 regular_top_fin_two
  have hmem : (((spectralRadius ℂ
      (((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ).map (algebraMap ℝ ℂ))).toReal : ℝ) : ℂ)
      ∈ spectrum ℂ (((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ).map (algebraMap ℝ ℂ)) :=
    h.1.2.1
  have hbound : ∀ μ ∈ spectrum ℂ
      (((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ).map (algebraMap ℝ ℂ)),
      μ.re ≤ (spectralRadius ℂ
        (((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ).map (algebraMap ℝ ℂ))).toReal :=
    h.1.2.2
  rw [hρ1] at hmem hbound
  refine ⟨?_, ?_, ?_⟩
  · simpa using hρ1
  · simpa using hmem
  · simpa using hbound

open Classical in
theorem k2_irreducible :
    ((2 : ℝ) • (⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ).IsIrreducible := by
  have h := nimfa_spectral_threshold (⊤ : SimpleGraph (Fin 2)) top_fin_two_connected
    card_fin_two 2 1 (by norm_num) (by norm_num)
  exact h.2.1

open Classical in
private theorem top_fin_three_connected : (⊤ : SimpleGraph (Fin 3)).Connected where
  preconnected u v := by
    by_cases huv : u = v
    · subst huv
      exact ⟨SimpleGraph.Walk.nil⟩
    · exact ⟨SimpleGraph.Walk.cons ((SimpleGraph.top_adj u v).mpr huv)
        SimpleGraph.Walk.nil⟩

private theorem card_fin_three : 2 ≤ Fintype.card (Fin 3) := by simp

open Classical in
private theorem regular_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 2 := by
  intro v
  have hdeg : (⊤ : SimpleGraph (Fin 3)).degree v = Fintype.card (Fin 3) - 1 := by
    simp_rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter, SimpleGraph.top_adj,
      Finset.filter_ne]
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  rw [hdeg, Fintype.card_fin]

open Classical in
theorem k3_persistenceNumber (β δ : ℝ) (hβ : 0 < β) (hδ : 0 < δ) :
    LevinsNetwork.persistenceNumber (β • (⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ)
      (fun _ => δ) = 2 * β / δ := by
  have h := nimfa_spectral_threshold (⊤ : SimpleGraph (Fin 3)) top_fin_three_connected
    card_fin_three β δ hβ hδ
  have hPN : LevinsNetwork.persistenceNumber (β • (⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ)
      (fun _ => δ) = β / δ * (spectralRadius ℂ
        (((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ).map (algebraMap ℝ ℂ))).toReal :=
    h.2.2.1
  have hρ2 : (spectralRadius ℂ
      (((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ).map (algebraMap ℝ ℂ))).toReal =
      ((2 : ℕ) : ℝ) :=
    h.2.2.2 2 regular_top_fin_three
  rw [hPN, hρ2]
  push_cast
  ring

open Classical in
theorem k3_spectral_facts :
    (spectralRadius ℂ
      (((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ).map (algebraMap ℝ ℂ))).toReal = 2 ∧
    ((2 : ℝ) : ℂ) ∈ spectrum ℂ
      (((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ).map (algebraMap ℝ ℂ)) ∧
    ∀ μ ∈ spectrum ℂ
      (((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ).map (algebraMap ℝ ℂ)), μ.re ≤ 2 := by
  have h := nimfa_spectral_threshold (⊤ : SimpleGraph (Fin 3)) top_fin_three_connected
    card_fin_three 2 1 (by norm_num) (by norm_num)
  have hρ2 : (spectralRadius ℂ
      (((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ).map (algebraMap ℝ ℂ))).toReal =
      ((2 : ℕ) : ℝ) :=
    h.2.2.2 2 regular_top_fin_three
  have hmem : (((spectralRadius ℂ
      (((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ).map (algebraMap ℝ ℂ))).toReal : ℝ) : ℂ)
      ∈ spectrum ℂ (((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ).map (algebraMap ℝ ℂ)) :=
    h.1.2.1
  have hbound : ∀ μ ∈ spectrum ℂ
      (((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ).map (algebraMap ℝ ℂ)),
      μ.re ≤ (spectralRadius ℂ
        (((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ).map (algebraMap ℝ ℂ))).toReal :=
    h.1.2.2
  rw [hρ2] at hmem hbound
  refine ⟨?_, ?_, ?_⟩
  · simpa using hρ2
  · simpa using hmem
  · simpa using hbound

/-- Adjacency of the path graph on three vertices: `0 — 1 — 2`. -/
private abbrev P3Adj (u v : Fin 3) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)

/-- The path graph on three vertices. -/
private def P3 : SimpleGraph (Fin 3) where
  Adj := P3Adj
  symm := by
    refine ⟨fun u v h => ?_⟩
    simp only [P3Adj] at h ⊢
    tauto
  loopless := by
    refine ⟨fun v h => ?_⟩
    simp only [P3Adj] at h
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> revert h <;> decide

open Classical in
private theorem p3_connected : P3.Connected where
  preconnected u v := by
    have a01 : P3Adj 0 1 := by decide
    have a10 : P3Adj 1 0 := by decide
    have a12 : P3Adj 1 2 := by decide
    have a21 : P3Adj 2 1 := by decide
    fin_cases u <;> fin_cases v <;>
      first
        | exact ⟨SimpleGraph.Walk.nil⟩
        | exact ⟨SimpleGraph.Walk.cons a01 SimpleGraph.Walk.nil⟩
        | exact ⟨SimpleGraph.Walk.cons a10 SimpleGraph.Walk.nil⟩
        | exact ⟨SimpleGraph.Walk.cons a12 SimpleGraph.Walk.nil⟩
        | exact ⟨SimpleGraph.Walk.cons a21 SimpleGraph.Walk.nil⟩
        | exact ⟨(SimpleGraph.Walk.cons a01 SimpleGraph.Walk.nil).append
            (SimpleGraph.Walk.cons a12 SimpleGraph.Walk.nil)⟩
        | exact ⟨(SimpleGraph.Walk.cons a21 SimpleGraph.Walk.nil).append
            (SimpleGraph.Walk.cons a10 SimpleGraph.Walk.nil)⟩

private theorem p3_card : 2 ≤ Fintype.card (Fin 3) := by simp

open Classical in
theorem p3_persistenceNumber (β δ : ℝ) (hβ : 0 < β) (hδ : 0 < δ) :
    LevinsNetwork.persistenceNumber (β • P3.adjMatrix ℝ)
      (fun _ => δ) = β / δ * (spectralRadius ℂ
        ((P3.adjMatrix ℝ).map (algebraMap ℝ ℂ))).toReal := by
  have h := nimfa_spectral_threshold P3 p3_connected
    p3_card β δ hβ hδ
  exact h.2.2.1

open Classical in
theorem p3_spectral_facts :
    0 < (spectralRadius ℂ ((P3.adjMatrix ℝ).map (algebraMap ℝ ℂ))).toReal ∧
    (((spectralRadius ℂ ((P3.adjMatrix ℝ).map (algebraMap ℝ ℂ))).toReal : ℝ) : ℂ)
      ∈ spectrum ℂ ((P3.adjMatrix ℝ).map (algebraMap ℝ ℂ)) ∧
    ∀ μ ∈ spectrum ℂ ((P3.adjMatrix ℝ).map (algebraMap ℝ ℂ)),
      μ.re ≤ (spectralRadius ℂ ((P3.adjMatrix ℝ).map (algebraMap ℝ ℂ))).toReal := by
  have h := nimfa_spectral_threshold P3 p3_connected
    p3_card 2 1 (by norm_num) (by norm_num)
  exact h.1

end DomainsTest.Biology.NIMFASpectralThresholdNimfaSpectralThreshold
