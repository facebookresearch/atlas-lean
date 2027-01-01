/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.GutmanMoharKirchhoffIndexSpectralFormula
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MathlibExtTest.Combinatorics.SimpleGraph.GutmanMoharTests

open Matrix _root_.SimpleGraph

/-!
# Tests for the Gutman–Mohar Kirchhoff index spectral theorem
-/

-- The 1-vertex connected graph has Kirchhoff index 0 and spectral sum 0.
example :
    let G : SimpleGraph (Fin 1) := ⊥
    let μ := (G.isHermitian_lapMatrix ℝ).eigenvalues
    (∀ i, 0 ≤ μ i) ∧ (Finset.univ.filter fun i : Fin 1 ↦ μ i = 0).card = 1 ∧
      resistanceKirchhoffIndex G =
        (1 : ℝ) * ∑ i : Fin 1, (if μ i = 0 then 0 else 1 / μ i) ∧
      resistanceKirchhoffIndex G = 0 := by
  have hG : (⊥ : SimpleGraph (Fin 1)).Connected :=
    ⟨fun x y ↦ by fin_cases x; fin_cases y; exact SimpleGraph.Reachable.refl _⟩
  have h := resistanceKirchhoffIndex_eq_mul_sum_inv_laplacian_eigenvalues 1
    (⊥ : SimpleGraph (Fin 1)) hG
  refine ⟨h.1, h.2.1, by simpa using h.2.2, by simp [resistanceKirchhoffIndex]⟩

-- `K_2` has Kirchhoff index `1`, hence nonzero eigenvalue reciprocal sum `1 / 2`.
example :
    let G : SimpleGraph (Fin 2) := ⊤
    let μ := (G.isHermitian_lapMatrix ℝ).eigenvalues
    resistanceKirchhoffIndex G = 1 ∧
      ∑ i : Fin 2, (if μ i = 0 then 0 else 1 / μ i) = 1 / 2 := by
  let G : SimpleGraph (Fin 2) := ⊤
  have hG : G.Connected :=
    ⟨fun x y ↦ by
      fin_cases x <;> fin_cases y
      · exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact SimpleGraph.Reachable.refl _⟩
  have hspec := resistanceKirchhoffIndex_eq_mul_sum_inv_laplacian_eigenvalues 2 G hG
  have hE : (Finset.univ : Finset (UnitResistorEdge G)) =
      {⟨(0, 1), by decide, by decide⟩} := by
    ext ⟨⟨a, b⟩, hab, hadj⟩
    fin_cases a <;> fin_cases b <;> simp at hab ⊢
  have hL : EndpointMapMultigraph.laplacian
      (fun e : UnitResistorEdge G ↦ e.1.1) (fun e : UnitResistorEdge G ↦ e.1.2)
      (fun _ ↦ (1 : ℝ)) *ᵥ ![(1 / 2 : ℝ), -(1 / 2)] =
      Pi.single (0 : Fin 2) 1 - Pi.single (1 : Fin 2) 1 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, EndpointMapMultigraph.laplacian, Matrix.mul_apply,
      Matrix.diagonal_apply, Matrix.transpose_apply, hE,
      EndpointMapMultigraph.orientedIncidence_apply]
    fin_cases i <;> simp <;> ring
  have hr := (EndpointMapMultigraph.effectiveResistance_eq_sub_of_laplacian_mulVec
    (fun e : UnitResistorEdge G ↦ e.1.1) (fun e : UnitResistorEdge G ↦ e.1.2)
    (fun _ ↦ zero_le_one) (by decide : (0 : Fin 2) ≠ 1) hL).1
  have hK : resistanceKirchhoffIndex G = 1 := by
    have hre : EndpointMapMultigraph.effectiveResistance
        (fun e : UnitResistorEdge G ↦ e.1.1) (fun e : UnitResistorEdge G ↦ e.1.2)
        (fun _ ↦ (1 : ℝ)) 0 1 = 1 := by
      rw [hr]
      norm_num
    simp only [resistanceKirchhoffIndex, Fin.sum_univ_two]
    norm_num [hre]
  refine ⟨hK, ?_⟩
  have hsum := hspec.2.2
  rw [hK] at hsum
  linarith

-- The non-regular path graph `0 - 1 - 2` has Kirchhoff index `4` and reciprocal sum `4 / 3`.
private def path3 : SimpleGraph (Fin 3) where
  Adj a b := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun a h ↦ by fin_cases a <;> simp at h⟩

private instance instPath3AdjDecidableRel : DecidableRel path3.Adj :=
  fun a b ↦ inferInstanceAs
    (Decidable
      ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)))

private theorem path3_connected : path3.Connected := by
  constructor
  intro x y
  fin_cases x <;> fin_cases y
  · exact SimpleGraph.Reachable.refl 0
  · exact SimpleGraph.Adj.reachable (by decide : path3.Adj 0 1)
  · exact (SimpleGraph.Adj.reachable (by decide : path3.Adj 0 1)).trans
      (SimpleGraph.Adj.reachable (by decide : path3.Adj 1 2))
  · exact SimpleGraph.Adj.reachable (by decide : path3.Adj 1 0)
  · exact SimpleGraph.Reachable.refl 1
  · exact SimpleGraph.Adj.reachable (by decide : path3.Adj 1 2)
  · exact (SimpleGraph.Adj.reachable (by decide : path3.Adj 2 1)).trans
      (SimpleGraph.Adj.reachable (by decide : path3.Adj 1 0))
  · exact SimpleGraph.Adj.reachable (by decide : path3.Adj 2 1)
  · exact SimpleGraph.Reachable.refl 2

example :
    let μ := (path3.isHermitian_lapMatrix ℝ).eigenvalues
    (∀ i : Fin 3, 0 ≤ μ i) ∧
      (Finset.univ.filter fun i : Fin 3 ↦ μ i = 0).card = 1 ∧
      resistanceKirchhoffIndex path3 = 4 ∧
      ∑ i : Fin 3, (if μ i = 0 then 0 else 1 / μ i) = 4 / 3 := by
  have hspec := resistanceKirchhoffIndex_eq_mul_sum_inv_laplacian_eigenvalues 3 path3
    path3_connected
  have hE : (Finset.univ : Finset (UnitResistorEdge path3)) =
      {⟨(0, 1), by decide, by decide⟩, ⟨(1, 2), by decide, by decide⟩} := by
    ext ⟨⟨a, b⟩, hab, hadj⟩
    fin_cases a <;> fin_cases b <;>
      first | exact absurd hab (by decide) | exact absurd hadj (by decide) | simp
  have hmul : ∀ v : Fin 3 → ℝ,
      EndpointMapMultigraph.laplacian
          (fun e : UnitResistorEdge path3 ↦ e.1.1) (fun e : UnitResistorEdge path3 ↦ e.1.2)
          (fun _ ↦ (1 : ℝ)) *ᵥ v =
        ![v 0 - v 1, -v 0 + 2 * v 1 - v 2, -v 1 + v 2] := by
    intro v
    ext i
    simp only [Matrix.mulVec, dotProduct, EndpointMapMultigraph.laplacian, Matrix.mul_apply,
      Matrix.diagonal_apply, Matrix.transpose_apply, hE,
      EndpointMapMultigraph.orientedIncidence_apply]
    fin_cases i <;>
      simp [Finset.sum_insert, Finset.sum_singleton, Fin.sum_univ_three] <;> ring
  have h01 : EndpointMapMultigraph.effectiveResistance
      (fun e : UnitResistorEdge path3 ↦ e.1.1) (fun e : UnitResistorEdge path3 ↦ e.1.2)
      (fun _ ↦ (1 : ℝ)) 0 1 = 1 := by
    have hsol : EndpointMapMultigraph.laplacian
        (fun e : UnitResistorEdge path3 ↦ e.1.1) (fun e : UnitResistorEdge path3 ↦ e.1.2)
        (fun _ ↦ (1 : ℝ)) *ᵥ ![1, 0, 0] = Pi.single 0 1 - Pi.single 1 1 := by
      rw [hmul]
      ext i
      fin_cases i <;> simp
    have hr := (EndpointMapMultigraph.effectiveResistance_eq_sub_of_laplacian_mulVec
      (fun e : UnitResistorEdge path3 ↦ e.1.1) (fun e : UnitResistorEdge path3 ↦ e.1.2)
      (fun _ ↦ zero_le_one) (by decide : (0 : Fin 3) ≠ 1) hsol).1
    rw [hr]
    norm_num
  have h12 : EndpointMapMultigraph.effectiveResistance
      (fun e : UnitResistorEdge path3 ↦ e.1.1) (fun e : UnitResistorEdge path3 ↦ e.1.2)
      (fun _ ↦ (1 : ℝ)) 1 2 = 1 := by
    have hsol : EndpointMapMultigraph.laplacian
        (fun e : UnitResistorEdge path3 ↦ e.1.1) (fun e : UnitResistorEdge path3 ↦ e.1.2)
        (fun _ ↦ (1 : ℝ)) *ᵥ ![0, 0, -1] = Pi.single 1 1 - Pi.single 2 1 := by
      rw [hmul]
      ext i
      fin_cases i <;> simp
    have hr := (EndpointMapMultigraph.effectiveResistance_eq_sub_of_laplacian_mulVec
      (fun e : UnitResistorEdge path3 ↦ e.1.1) (fun e : UnitResistorEdge path3 ↦ e.1.2)
      (fun _ ↦ zero_le_one) (by decide : (1 : Fin 3) ≠ 2) hsol).1
    rw [hr]
    norm_num
  have h02 : EndpointMapMultigraph.effectiveResistance
      (fun e : UnitResistorEdge path3 ↦ e.1.1) (fun e : UnitResistorEdge path3 ↦ e.1.2)
      (fun _ ↦ (1 : ℝ)) 0 2 = 2 := by
    have hsol : EndpointMapMultigraph.laplacian
        (fun e : UnitResistorEdge path3 ↦ e.1.1) (fun e : UnitResistorEdge path3 ↦ e.1.2)
        (fun _ ↦ (1 : ℝ)) *ᵥ ![1, 0, -1] = Pi.single 0 1 - Pi.single 2 1 := by
      rw [hmul]
      ext i
      fin_cases i <;> simp
    have hr := (EndpointMapMultigraph.effectiveResistance_eq_sub_of_laplacian_mulVec
      (fun e : UnitResistorEdge path3 ↦ e.1.1) (fun e : UnitResistorEdge path3 ↦ e.1.2)
      (fun _ ↦ zero_le_one) (by decide : (0 : Fin 3) ≠ 2) hsol).1
    rw [hr]
    norm_num
  have hK : resistanceKirchhoffIndex path3 = 4 := by
    simp only [resistanceKirchhoffIndex, Fin.sum_univ_three]
    norm_num [h01, h12, h02]
  refine ⟨hspec.1, hspec.2.1, hK, ?_⟩
  have hsum := hspec.2.2
  rw [hK] at hsum
  linarith

end MathlibExtTest.Combinatorics.SimpleGraph.GutmanMoharTests
