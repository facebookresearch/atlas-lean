/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.GroundEnergy
public import CSLibExt.Computability.Complexity.QMA.BlockEigenbasis

/-!
# Tests: variational facts about the ground energy
-/

@[expose] public section

open scoped Matrix ComplexOrder
namespace CslibTest.Complexity.Classes.QMA

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QMA

#print axioms groundEnergy_mul_sqNorm_le
#print axioms groundEnergy_le_re_star_dotProduct
#print axioms exists_sqNorm_eq_one_re_star_dotProduct_eq
#print axioms groundEnergy_eq_of_forall_le
#print axioms groundEnergy_submatrix_kronecker_one
#print axioms embedTerm_eq_submatrix_kronecker_one
#print axioms groundEnergy_hamiltonian_eq_of_support
#print axioms hamiltonian_posSemidef
#print axioms re_star_dotProduct_hamiltonian_mulVec_le
#print axioms groundEnergy_hamiltonian_le_length

/-- The identity on one qubit has ground energy `1`, by the variational characterization. -/
example (h : (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ).IsHermitian) :
    groundEnergy (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) h = 1 := by
  refine groundEnergy_eq_of_forall_le h (fun ψ => ?_) ?_
  · rw [one_mul, Matrix.one_mulVec, sqNorm_eq_re_star_dotProduct]
  · obtain ⟨ψ, hψ, -⟩ := exists_sqNorm_eq_one_re_star_dotProduct_eq h
    exact ⟨ψ, hψ, by rw [Matrix.one_mulVec, ← sqNorm_eq_re_star_dotProduct, hψ]⟩

/-- Ground energies of valid instances lie between `0` and the number of terms. -/
example {n : ℕ} {terms : List LocalTerm} (h : ∀ t ∈ terms, localTermValid n t) :
    0 ≤ groundEnergy (hamiltonian n terms) (hamiltonian_posSemidef h).isHermitian ∧
      groundEnergy (hamiltonian n terms) (hamiltonian_posSemidef h).isHermitian ≤
        terms.length :=
  ⟨groundEnergy_nonneg (hamiltonian_posSemidef h), groundEnergy_hamiltonian_le_length h _⟩

end CslibTest.Complexity.Classes.QMA
