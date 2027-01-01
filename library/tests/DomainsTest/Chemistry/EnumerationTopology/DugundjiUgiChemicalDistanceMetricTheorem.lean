/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.EnumerationTopology.DugundjiUgiChemicalDistanceMetricTheorem
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# Dugundji–Ugi chemical distance theorem tests

Checks reaction-matrix closure, nonnegativity characterization, evenness and triangle inequality
of chemical distance, permutation invariance, and symmetry/triangle properties of minimal chemical
distance across atom-label-preserving renumberings.
-/

@[expose] public section

namespace DomainsTest.Chemistry.EnumerationTopology.DugundjiUgiChemicalDistanceMetricTheorem

open Domains.Chemistry.EnumerationTopology
open WantedExt.Chemistry.EnumerationTopology

private def twoRadicalAtoms : Matrix (Fin 2) (Fin 2) ℕ := !![1, 0; 0, 1]

private def singleBondPair : Matrix (Fin 2) (Fin 2) ℕ := !![0, 1; 1, 0]

private theorem twoRadicalAtoms_mem : twoRadicalAtoms ∈ beMatrices 2 2 := by
  refine ⟨Matrix.IsSymm.ext fun i j => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> rfl
  · simp [twoRadicalAtoms, Fin.sum_univ_two]

private theorem singleBondPair_mem : singleBondPair ∈ beMatrices 2 2 := by
  refine ⟨Matrix.IsSymm.ext fun i j => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> rfl
  · simp [singleBondPair, Fin.sum_univ_two]

example :
    let R := singleBondPair.map (fun x : ℕ => (x : ℤ)) -
      twoRadicalAtoms.map (fun x : ℕ => (x : ℤ))
    IsReactionMatrix R ∧ IsReactionMatrix (R + R) ∧ IsReactionMatrix (-R) ∧
      Even (chemDist twoRadicalAtoms singleBondPair) := by
  have h := dugundji_ugi_chemical_distance 2 2 Unit (fun _ => ())
  refine ⟨h.1 _ twoRadicalAtoms_mem _ singleBondPair_mem, ?_, ?_, ?_⟩
  · exact (h.2.2.2.1 _ _
      (h.1 _ twoRadicalAtoms_mem _ singleBondPair_mem)
      (h.1 _ twoRadicalAtoms_mem _ singleBondPair_mem)).1
  · exact (h.2.2.2.1 _ _
      (h.1 _ twoRadicalAtoms_mem _ singleBondPair_mem)
      (h.1 _ twoRadicalAtoms_mem _ singleBondPair_mem)).2
  · exact (h.2.2.2.2.1 _ twoRadicalAtoms_mem _ singleBondPair_mem _ twoRadicalAtoms_mem).2.2.2

example :
    let R := singleBondPair.map (fun x : ℕ => (x : ℤ)) -
      twoRadicalAtoms.map (fun x : ℕ => (x : ℤ))
    (∃ C ∈ beMatrices 2 2, C.map (fun x : ℕ => (x : ℤ)) =
      twoRadicalAtoms.map (fun x : ℕ => (x : ℤ)) + R) ∧
    ¬ (∃ C ∈ beMatrices 2 2, C.map (fun x : ℕ => (x : ℤ)) =
      twoRadicalAtoms.map (fun x : ℕ => (x : ℤ)) + (R + R)) := by
  have h := dugundji_ugi_chemical_distance 2 2 Unit (fun _ => ())
  have hR := h.1 _ twoRadicalAtoms_mem _ singleBondPair_mem
  have hRR := (h.2.2.2.1 _ _ hR hR).1
  refine ⟨(h.2.1 _ twoRadicalAtoms_mem _ hR).mpr fun i j => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> decide
  · rw [h.2.1 _ twoRadicalAtoms_mem _ hRR]
    intro hnn
    have h00 := hnn 0 0
    revert h00
    decide

private def triEl : Fin 3 → Fin 2 := ![0, 0, 1]

private def be3A : Matrix (Fin 3) (Fin 3) ℕ := !![0, 0, 1; 0, 0, 0; 1, 0, 0]

private def be3B : Matrix (Fin 3) (Fin 3) ℕ := !![0, 0, 0; 0, 0, 1; 0, 1, 0]

private def be3C : Matrix (Fin 3) (Fin 3) ℕ := !![0, 1, 0; 1, 0, 0; 0, 0, 0]

private theorem be3A_mem : be3A ∈ beMatrices 3 2 := by
  refine ⟨Matrix.IsSymm.ext fun i j => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> rfl
  · simp [be3A, Fin.sum_univ_three]

private theorem be3B_mem : be3B ∈ beMatrices 3 2 := by
  refine ⟨Matrix.IsSymm.ext fun i j => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> rfl
  · simp [be3B, Fin.sum_univ_three]

private theorem be3C_mem : be3C ∈ beMatrices 3 2 := by
  refine ⟨Matrix.IsSymm.ext fun i j => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> rfl
  · simp [be3C, Fin.sum_univ_three]

example :
    minChemDist triEl be3A be3B = 0 ∧
      minChemDist triEl be3A be3C ≤ minChemDist triEl be3A be3B + minChemDist triEl be3B be3C ∧
      minChemDist triEl be3A be3C ≠ 0 := by
  have h := dugundji_ugi_chemical_distance 3 2 (Fin 2) triEl
  have h4 := h.2.2.2.2.2.2 _ be3A_mem _ be3B_mem _ be3C_mem
  have hswap : triEl ∘ ⇑(Equiv.swap (0 : Fin 3) 1) = triEl := by
    ext i
    fin_cases i <;> rfl
  refine ⟨h4.2.2.1.mpr ⟨Equiv.swap 0 1, hswap, ?_⟩, h4.2.2.2.2, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro h0
    have h4AC := h.2.2.2.2.2.2 _ be3A_mem _ be3C_mem _ be3B_mem
    rcases h4AC.2.2.1.mp h0 with ⟨p, hp, hpeq⟩
    have hp2 : p 2 = 2 := by
      generalize hz : p 2 = z
      have h2 : triEl z = 1 := hz ▸ congrFun hp 2
      fin_cases z <;> simp [triEl] at h2 ⊢
    have hinv2 : p.symm 2 = 2 := p.symm_apply_eq.mpr hp2.symm
    have h02 := congrFun (congrFun hpeq 2) (p 0)
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hinv2,
      Equiv.symm_apply_apply] at h02
    have hrow : ∀ j : Fin 3, be3C 2 j = 0 := fun j => by fin_cases j <;> rfl
    rw [hrow (p 0)] at h02
    exact absurd h02 (by decide : be3A 2 0 ≠ 0)

end DomainsTest.Chemistry.EnumerationTopology.DugundjiUgiChemicalDistanceMetricTheorem
