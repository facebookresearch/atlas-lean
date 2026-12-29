/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.PauliGroup
public import CSLibExt.TheoryOfComputation.StabilizerGroup
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# The normalizer of a stabilizer group is its centralizer

For a stabilizer group `S` — an abelian subgroup of the `n`-qubit Pauli group with
`-I ∉ S` — a Pauli element normalizes `S` exactly when it commutes with every element
of `S`. Hence the normalizer `N(S)` equals the centralizer of `S`, and contains `S`
as a normal subgroup.

## Sources

* D. Gottesman, *Stabilizer codes and quantum error correction*, PhD thesis,
  California Institute of Technology (1997), arXiv:quant-ph/9705052, Section 3.2,
  equation (3.6)
* D. Gottesman, *An introduction to quantum error correction and
  fault-tolerant quantum computation*, Proceedings of Symposia in Applied Mathematics 68
  (2010), arXiv:0904.2557, Section 2.3, the paragraph before Theorem 5
* J. Preskill, *Lecture Notes for Physics 229: Quantum Information and Computation*,
  Chapter 7 "Quantum Error Correction", Section 7.9.2 (the normalizer (or centralizer)
  group `N(S)`)
-/

@[expose] public section

open scoped Matrix

namespace Cslib.StabilizerNormalizerWanted

open Cslib.CodingTheory
open Cslib.StabilizerGroupWanted

/-- Twice any element of `ZMod 4` is `0` or `2`. -/
private theorem conj_double_eq : ∀ y : ZMod 4, 2 * y = 0 ∨ 2 * y = 2 := by
  decide

/-- Conjugation fixes the binary coordinates and shifts the phase by twice a
`ZMod 2` value, so `A * M * A⁻¹` is `M` or `⟨2, 0, 0⟩ * M`. -/
private theorem conj_cases {n : ℕ} (A M : PauliGroup n) :
    A * M * A⁻¹ = M ∨ A * M * A⁻¹ = ⟨2, 0, 0⟩ * M := by
  have h2x : A.x + A.x = 0 := by
    funext i
    simp only [Pi.add_apply, Pi.zero_apply]
    exact CharTwo.add_self_eq_zero _
  have h2z : A.z + A.z = 0 := by
    funext i
    simp only [Pi.add_apply, Pi.zero_apply]
    exact CharTwo.add_self_eq_zero _
  have hx : (A * M * A⁻¹).x = M.x := by
    have hunfold : (A * M * A⁻¹).x = (A.x + M.x) + A.x := rfl
    rw [hunfold]
    calc (A.x + M.x) + A.x = M.x + (A.x + A.x) := by abel
      _ = M.x := by rw [h2x, add_zero]
  have hz : (A * M * A⁻¹).z = M.z := by
    have hunfold : (A * M * A⁻¹).z = (A.z + M.z) + A.z := rfl
    rw [hunfold]
    calc (A.z + M.z) + A.z = M.z + (A.z + A.z) := by abel
      _ = M.z := by rw [h2z, add_zero]
  have hex : ∃ Y : ZMod 4, (A * M * A⁻¹).phase = M.phase + 2 * Y :=
    ⟨((A.z ⬝ᵥ M.x).val : ZMod 4) + ((A.x ⬝ᵥ A.z).val : ZMod 4)
      + (((A.z + M.z) ⬝ᵥ A.x).val : ZMod 4), by
      have hunfold : (A * M * A⁻¹).phase
          = (A.phase + M.phase + 2 * ((A.z ⬝ᵥ M.x).val : ZMod 4))
            + (-A.phase + 2 * ((A.x ⬝ᵥ A.z).val : ZMod 4))
            + 2 * (((A.z + M.z) ⬝ᵥ A.x).val : ZMod 4) := rfl
      rw [hunfold]
      ring⟩
  obtain ⟨Y, hphase⟩ := hex
  have hneg : ((⟨2, 0, 0⟩ : PauliGroup n) * M).phase = 2 + M.phase := by
    have hunfold : ((⟨2, 0, 0⟩ : PauliGroup n) * M).phase
        = 2 + M.phase + 2 * (((0 : Fin n → ZMod 2) ⬝ᵥ M.x).val : ZMod 4) := rfl
    rw [hunfold, zero_dotProduct, ZMod.val_zero, Nat.cast_zero, mul_zero, add_zero]
  rcases conj_double_eq Y with h0 | h2
  · left
    refine PauliGroup.ext ?_ hx hz
    rw [hphase, h0, add_zero]
  · right
    refine PauliGroup.ext ?_ ?_ ?_
    · rw [hphase, h2, hneg]
      exact add_comm _ _
    · rw [hx]
      exact (zero_add _).symm
    · rw [hz]
      exact (zero_add _).symm

/-- **The normalizer of a stabilizer group is its centralizer.** Let `S` be a stabilizer
group: an abelian subgroup of the `n`-qubit Pauli group `PauliGroup n` with `-I ∉ S`
(`IsStabilizerGroup`). Then an element `A` lies in the normalizer of `S`
(`Subgroup.normalizer`, i.e. `A S A⁻¹ = S`) exactly when it commutes with every element
of `S`; hence the normalizer equals the centralizer (`Subgroup.centralizer`) of `S`,
and `S` sits inside it as a normal subgroup.

Sources: D. Gottesman, *Stabilizer codes and quantum error correction*, PhD thesis,
California Institute of Technology (1997), arXiv:quant-ph/9705052, Section 3.2,
equation (3.6); D. Gottesman, *An introduction to quantum error correction and
fault-tolerant quantum computation*, Proceedings of Symposia in Applied Mathematics 68
(2010), arXiv:0904.2557, Section 2.3, the paragraph before Theorem 5; J. Preskill,
*Lecture Notes for Physics 229: Quantum Information and Computation*, Chapter 7
"Quantum Error Correction", Section 7.9.2 (the normalizer (or centralizer) group `N(S)`).
-/
public theorem stabilizer_normalizer_eq_centralizer {n : ℕ} (S : Subgroup (PauliGroup n))
    (hS : IsStabilizerGroup S) :
    (∀ A : PauliGroup n, A ∈ Subgroup.normalizer (S : Set (PauliGroup n)) ↔
        ∀ M ∈ S, Commute A M)
      ∧ Subgroup.normalizer (S : Set (PauliGroup n)) =
        Subgroup.centralizer (S : Set (PauliGroup n))
      ∧ S ≤ Subgroup.normalizer (S : Set (PauliGroup n))
      ∧ (S.subgroupOf (Subgroup.normalizer (S : Set (PauliGroup n)))).Normal := by
  have hEq : Subgroup.normalizer (S : Set (PauliGroup n)) =
      Subgroup.centralizer (S : Set (PauliGroup n)) := by
    refine le_antisymm ?_ (Subgroup.centralizer_le_normalizer _)
    intro A hA
    rw [Subgroup.mem_centralizer_iff]
    intro M hM
    rcases conj_cases A M with h | h
    · exact (mul_inv_eq_iff_eq_mul.mp h).symm
    · have hconj := (Subgroup.mem_normalizer_iff.mp hA M).mp hM
      rw [h, S.mul_mem_cancel_right hM] at hconj
      exact (hS.2 hconj).elim
  refine ⟨?_, hEq, Subgroup.le_normalizer, Subgroup.normal_in_normalizer⟩
  intro A
  rw [hEq, Subgroup.mem_centralizer_iff]
  exact forall₂_congr fun _ _ => eq_comm

end Cslib.StabilizerNormalizerWanted
