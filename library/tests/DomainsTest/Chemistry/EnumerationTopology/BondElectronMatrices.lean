/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.EnumerationTopology.BondElectronMatrices
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# Bond–electron matrix tests

Two atoms with one free valence electron each form a bond–electron matrix with two valence
electrons, and so do two atoms joined by a single bond; their chemical distance is $4$. The zero
matrix is a reaction matrix, the difference of the two ensembles is one, and the minimal chemical
distance of an ensemble to itself is $0$.
-/

@[expose] public section

namespace DomainsTest.Chemistry.EnumerationTopology.BondElectronMatrices

open Domains.Chemistry.EnumerationTopology

/-- Two atoms with one free valence electron each. -/
private def twoRadicalAtoms : Matrix (Fin 2) (Fin 2) ℕ := !![1, 0; 0, 1]

/-- Two atoms joined by a single bond. -/
private def singleBondPair : Matrix (Fin 2) (Fin 2) ℕ := !![0, 1; 1, 0]

example : twoRadicalAtoms ∈ beMatrices 2 2 := by
  simp only [beMatrices, Set.mem_ofPred_eq]
  refine ⟨Matrix.IsSymm.ext fun i j => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> rfl
  · simp [twoRadicalAtoms, Fin.sum_univ_two]

example : singleBondPair ∈ beMatrices 2 2 := by
  simp only [beMatrices, Set.mem_ofPred_eq]
  refine ⟨Matrix.IsSymm.ext fun i j => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> rfl
  · simp [singleBondPair, Fin.sum_univ_two]

example : chemDist twoRadicalAtoms singleBondPair = 4 := by
  simp [chemDist, twoRadicalAtoms, singleBondPair, Fin.sum_univ_two]

example : IsReactionMatrix (0 : Matrix (Fin 2) (Fin 2) ℤ) :=
  ⟨Matrix.isSymm_zero, by simp⟩

example :
    IsReactionMatrix
      ((singleBondPair.map fun x : ℕ => (x : ℤ)) - twoRadicalAtoms.map fun x => (x : ℤ)) := by
  refine ⟨Matrix.IsSymm.ext fun i j => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> rfl
  · simp [singleBondPair, twoRadicalAtoms, Fin.sum_univ_two]

example : minChemDist (fun _ : Fin 2 => ()) twoRadicalAtoms twoRadicalAtoms = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  calc minChemDist (fun _ : Fin 2 => ()) twoRadicalAtoms twoRadicalAtoms
      ≤ chemDist (Matrix.reindex (Equiv.refl (Fin 2)) (Equiv.refl (Fin 2)) twoRadicalAtoms)
          twoRadicalAtoms :=
        ciInf_le (OrderBot.bddBelow _)
          (⟨Equiv.refl _, rfl⟩ :
            {p : Equiv.Perm (Fin 2) // (fun _ : Fin 2 => ()) ∘ ⇑p = fun _ => ()})
    _ = 0 := by
      rw [Matrix.reindex_refl_refl]
      simp [chemDist]

end DomainsTest.Chemistry.EnumerationTopology.BondElectronMatrices
