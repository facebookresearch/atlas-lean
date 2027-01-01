/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.ChemicalGraphTheory.SpectralRadiusAndKirchhoffIndex
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Matrix.Mul

/-!
# Spectral radius and Kirchhoff index of small graphs

The edgeless graph has largest adjacency eigenvalue $0$. The complete graph $K_3$ has three
unit-resistor edges. The one-vertex graph has Kirchhoff index $0$, and so has the edgeless graph
on two vertices: its two vertices lie in different components, where the effective resistance
is $0$ by convention.
-/

@[expose] public section

namespace Domains.Chemistry.ChemicalGraphTheory

open Matrix

/- The edgeless graph on $n$ vertices has every adjacency eigenvalue $0$. -/
example (n : ℕ) : largestAdjacencyEigenvalue (⊥ : SimpleGraph (Fin n)) = 0 := by
  have h := ((⊥ : SimpleGraph (Fin n)).isHermitian_adjMatrix ℝ).eigenvalues_eq_zero_iff.mpr
    SimpleGraph.adjMatrix_bot
  unfold largestAdjacencyEigenvalue
  rw [h]
  simp

/- The complete graph $K_3$ has three edges, listed once each. -/
example : Fintype.card (UnitResistorEdge (⊤ : SimpleGraph (Fin 3))) = 3 := by decide +kernel

/- The one-vertex graph has no pairs of distinct vertices. -/
example : resistanceKirchhoffIndex (⊥ : SimpleGraph (Fin 1)) = 0 := by
  simp [resistanceKirchhoffIndex, SimpleGraph.resistanceKirchhoffIndex]

/- The two vertices of the edgeless graph on two vertices have effective resistance $0$, so its
Kirchhoff index is $0$. -/
example : resistanceKirchhoffIndex (⊥ : SimpleGraph (Fin 2)) = 0 := by
  have hE : IsEmpty (UnitResistorEdge (⊥ : SimpleGraph (Fin 2))) := ⟨fun e ↦ e.2.2⟩
  have hL : EndpointMapMultigraph.laplacian
      (fun e : UnitResistorEdge (⊥ : SimpleGraph (Fin 2)) ↦ e.1.1)
      (fun e : UnitResistorEdge (⊥ : SimpleGraph (Fin 2)) ↦ e.1.2) (fun _ ↦ (1 : ℝ)) = 0 := by
    ext i j
    simp [EndpointMapMultigraph.laplacian, Matrix.mul_apply]
  have hC : EndpointMapMultigraph.effectiveConductance
      (fun e : UnitResistorEdge (⊥ : SimpleGraph (Fin 2)) ↦ e.1.1)
      (fun e : UnitResistorEdge (⊥ : SimpleGraph (Fin 2)) ↦ e.1.2) (fun _ ↦ (1 : ℝ)) 0 1 = 0 := by
    rw [EndpointMapMultigraph.effectiveConductance, hL]
    have hset : {q : ℝ | ∃ x : Fin 2 → ℝ, x 0 = 0 ∧ x 1 = 1 ∧
        q = x ⬝ᵥ ((0 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x)} = {0} := by
      ext q
      simp only [Matrix.zero_mulVec, dotProduct_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, -, -, rfl⟩
        rfl
      · rintro rfl
        exact ⟨![0, 1], rfl, rfl, rfl⟩
    rw [hset, csInf_singleton]
  simp [resistanceKirchhoffIndex, SimpleGraph.resistanceKirchhoffIndex, Fin.sum_univ_two,
    EndpointMapMultigraph.effectiveResistance, hC]

end Domains.Chemistry.ChemicalGraphTheory
