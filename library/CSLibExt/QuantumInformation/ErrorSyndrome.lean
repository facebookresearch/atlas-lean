/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.PauliGroup
public import CSLibExt.TheoryOfComputation.StabilizerGroup

/-!
# Error syndrome of a stabilizer code

The syndrome pairs the error's binary vector with each generator's binary vector.
The Pauli commutation law gives both the bit interpretation and the eigenvalue
on a corrupted code vector.
-/

@[expose] public section

namespace WantedExt.QuantumInformation.ErrorSyndromeWanted

open Cslib.CodingTheory
open Cslib.StabilizerGroupWanted
open scoped Matrix

-- Keep the named hypotheses of the stabilizer-code interface.
set_option linter.unusedVariables false in
/-- **Error syndrome of a stabilizer code.** Let `S` be a stabilizer group on `n` qubits,
with `k ≤ n` and an ordered family `M` of `n - k` generators in `S` whose binary vectors
are linearly independent over `ZMod 2`. For `E : PauliGroup n`, its error syndrome is the
vector `f : Fin (n - k) → ZMod 2` defined by `f j = 0` exactly when the matrices of `E`
and `M j` commute, and `f j = 1` exactly when they anticommute:
`E.toMatrix * (M j).toMatrix = -((M j).toMatrix * E.toMatrix)`.
Each coordinate equals the symplectic product
`f j = PauliGroup.symplecticForm n E.vec (M j).vec`. For every code vector
`ψ : (Fin n → ZMod 2) → ℂ` fixed by all generators, the corrupted vector satisfies
`(M j).toMatrix *ᵥ (E.toMatrix *ᵥ ψ) = ((-1 : ℂ) ^ (f j).val) • (E.toMatrix *ᵥ ψ)`.
Generator indices start at zero; their order
determines the coordinates of `f`.

The hypotheses `hk`, `hS`, `hmem`, `hind` and `hgen` specify the code and its generators;
the coordinate identities themselves hold for any ordered family of Pauli operators.

Source: [D. Gottesman, *An introduction to quantum error correction and fault-tolerant
quantum computation* (§2.3)][gottesman2010introduction].

Source: [D. Gottesman, *Stabilizer codes and quantum error correction*
(§3.2, (3.9))][gottesman1997stabilizer].

Source: [J. Preskill, *Lecture Notes for Physics 229: Quantum Information and Computation*
(Chapter 7, §7.9.1, (7.123) and §7.9.2, (7.135))][preskill1998correction]. -/
@[nolint unusedArguments]
noncomputable def errorSyndrome {n k : ℕ} (hk : k ≤ n)
    (S : Subgroup (PauliGroup n)) (hS : IsStabilizerGroup S)
    (M : Fin (n - k) → PauliGroup n) (hmem : ∀ j, M j ∈ S)
    (hind : LinearIndependent (ZMod 2) fun j => (M j).vec)
    (hgen : S = Subgroup.closure (Set.range M)) (E : PauliGroup n) :
    {f : Fin (n - k) → ZMod 2 // ∀ j,
      (f j = 0 ↔ Commute E.toMatrix (M j).toMatrix) ∧
      (f j = 1 ↔ E.toMatrix * (M j).toMatrix = -((M j).toMatrix * E.toMatrix)) ∧
      f j = PauliGroup.symplecticForm n E.vec (M j).vec ∧
      ∀ ψ : (Fin n → ZMod 2) → ℂ, (∀ i, (M i).toMatrix *ᵥ ψ = ψ) →
        (M j).toMatrix *ᵥ (E.toMatrix *ᵥ ψ) =
          ((-1 : ℂ) ^ (f j).val) • (E.toMatrix *ᵥ ψ)} := by
  refine ⟨fun j => PauliGroup.symplecticForm n E.vec (M j).vec, fun j => ?_⟩
  have hcomm := PauliGroup.commute_toMatrix_iff E (M j)
  refine ⟨hcomm.symm, ⟨?_, ?_⟩, rfl, ?_⟩
  · intro h
    dsimp only at h
    rw [PauliGroup.toMatrix_mul_toMatrix E (M j), h, CSS.sign_one, neg_one_smul]
  · intro h
    have bits : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    refine (bits _).resolve_left fun hzero => ?_
    have hneg := h.symm.trans (hcomm.mpr hzero).eq
    rw [← PauliGroup.toMatrix_mul] at hneg
    have hu : IsUnit (M j * E).toMatrix :=
      Unitary.isUnit_coe (U := ⟨_, (M j * E).toMatrix_mem_unitaryGroup⟩)
    apply hu.ne_zero
    ext a b
    exact neg_eq_self.mp (congrArg (fun A => A a b) hneg)
  · intro ψ hψ
    have hsymm : PauliGroup.symplecticForm n (M j).vec E.vec =
        PauliGroup.symplecticForm n E.vec (M j).vec := by
      rw [PauliGroup.symplecticForm_apply, PauliGroup.symplecticForm_apply, add_comm]
    rw [Matrix.mulVec_mulVec, PauliGroup.toMatrix_mul_toMatrix, hsymm, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec, hψ j]
    rfl

end WantedExt.QuantumInformation.ErrorSyndromeWanted
