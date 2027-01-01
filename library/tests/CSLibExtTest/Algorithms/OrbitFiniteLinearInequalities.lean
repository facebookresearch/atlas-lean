/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.OrbitFiniteLinearInequalities

/-!
# Tests for orbit-finite systems of linear inequalities

The zero vector is a finitary integer solution of every orbit-finite system with nonpositive
targets. The system with rows and unknowns the atoms, the identity matrix and target one is
orbit-finite and solved by the constant vector one, but has no finitary real solution when there
are infinitely many atoms. FinIneqSolv accepts the encoding of a finite representation exactly
when the representation is well formed and its system has a finitary solution, and it rejects
the bitstrings that decode to no representation, such as the empty one.
-/

namespace CSLibExtTest.Algorithms.OrbitFiniteLinearInequalities

open Cslib.Nominal Cslib.Nominal.OrbitFiniteSystems
open scoped Pointwise

section Zero

variable {𝔸 X Y : Type*} [MulAction (Equiv.Perm 𝔸) X] [MulAction (Equiv.Perm 𝔸) Y]

-- The zero vector is a finitary integer solution of every orbit-finite system whose targets are
-- nonpositive.
theorem hasFinitarySolution_int_of_target_nonpos (S : LinearSystem X Y)
    (hS : S.IsOrbitFinite 𝔸) (ht : ∀ b ∈ S.rows, S.target b ≤ 0) :
    HasFinitarySolution 𝔸 .int S := by
  obtain ⟨-, ⟨T, hT, -⟩, -, -⟩ := LinearSystem.isOrbitFinite_iff.1 hS
  have hvec : IsVector 𝔸 S.cols (0 : Y → ℝ) :=
    isVector_iff.2 (isFinitelySupportedOn_iff.2 ⟨T, hT, fun _ _ _ _ => rfl⟩)
  refine hasFinitarySolution_int_iff.2 ⟨0, ?_, isIntegerSolution_iff.2
    ⟨isSolution_iff.2 ⟨hvec, fun b hb => ⟨?_, ?_⟩⟩, isIntegerVector_iff.2 ⟨hvec, ?_⟩⟩⟩
  · simp [isFinitary_iff]
  · simp [innerDefined_iff]
  · simpa [innerProduct_eq] using ht b hb
  · exact fun _ _ => ⟨0, by simp⟩

end Zero

section Identity

variable {𝔸 : Type*}

-- Every finite set of atoms supports the whole carrier.
theorem supports_univ {Z : Type*} [MulAction (Equiv.Perm 𝔸) Z] (T : Finset 𝔸) :
    MulAction.Supports (Equiv.Perm 𝔸) (T : Set 𝔸) (Set.univ : Set Z) :=
  fun _ _ => Set.smul_set_univ

-- The atoms form an orbit-finite set when there is an atom.
theorem orbitFinite_univ [Nonempty 𝔸] : OrbitFinite (Equiv.Perm 𝔸) 𝔸 (Set.univ : Set 𝔸) := by
  classical
  obtain ⟨a⟩ := ‹Nonempty 𝔸›
  refine ⟨∅, supports_univ ∅, {a}, Set.finite_singleton a, Set.subset_univ _,
    fun x _ => ⟨a, rfl, MulAction.mem_orbit_iff.2 ⟨⟨Equiv.swap a x, ?_⟩, ?_⟩⟩⟩
  · simp
  · simp [Subgroup.smul_def, Equiv.Perm.smul_def]

variable [DecidableEq 𝔸]

-- The system with rows and unknowns the atoms, the identity matrix and target one.
def identitySystem (𝔸 : Type*) [DecidableEq 𝔸] : LinearSystem 𝔸 𝔸 where
  rows := Set.univ
  cols := Set.univ
  matrix b c := if b = c then 1 else 0
  target _ := 1

-- The identity system is orbit-finite when there is an atom.
theorem identitySystem_isOrbitFinite [Nonempty 𝔸] : (identitySystem 𝔸).IsOrbitFinite 𝔸 := by
  refine LinearSystem.isOrbitFinite_iff.2 ⟨orbitFinite_univ, orbitFinite_univ,
    isFinitelySupportedOn_iff.2 ⟨∅, ?_, fun π _ p _ => ?_⟩,
    isFinitelySupportedOn_iff.2 ⟨∅, supports_univ ∅, fun _ _ _ _ => rfl⟩⟩
  · simpa [identitySystem, Set.univ_prod_univ] using supports_univ (Z := 𝔸 × 𝔸) ∅
  · simp [identitySystem, Equiv.Perm.smul_def]

-- In each row, the inner product with a vector `x` picks out the entry of `x` in that row.
theorem identitySystem_innerProduct (x : 𝔸 → ℝ) (b : 𝔸) :
    innerProduct (identitySystem 𝔸).cols (fun c => ((identitySystem 𝔸).matrix b c : ℝ)) x =
      x b := by
  rw [innerProduct_eq]
  change ∑ᶠ c ∈ (Set.univ : Set 𝔸), ((if b = c then 1 else 0 : ℤ) : ℝ) * x c = x b
  rw [finsum_mem_univ, finsum_eq_single _ b fun c hc => by simp [Ne.symm hc]]
  simp

-- The constant vector one solves the identity system.
theorem identitySystem_isSolution_one : IsSolution 𝔸 (identitySystem 𝔸) fun _ => 1 := by
  refine isSolution_iff.2 ⟨isVector_iff.2 (isFinitelySupportedOn_iff.2
    ⟨∅, supports_univ ∅, fun _ _ _ _ => rfl⟩), fun b _ => ⟨?_, ?_⟩⟩
  · rw [innerDefined_iff]
    refine (Set.finite_singleton b).subset fun c hc => ?_
    by_contra h
    exact hc.2 (by simp [identitySystem, Ne.symm (Set.mem_singleton_iff.not.1 h)])
  · rw [identitySystem_innerProduct]
    simp [identitySystem]

-- With infinitely many atoms the identity system has no finitary real solution.
theorem identitySystem_not_hasFinitarySolution [Infinite 𝔸] :
    ¬ HasFinitarySolution 𝔸 .real (identitySystem 𝔸) := by
  intro h
  obtain ⟨x, hfin, hsol⟩ := hasFinitarySolution_real_iff.1 h
  have hx (b : 𝔸) : 1 ≤ x b := by
    have hb := ((isSolution_iff.1 hsol).2 b (Set.mem_univ b)).2
    rw [identitySystem_innerProduct] at hb
    simpa [identitySystem] using hb
  refine Set.infinite_univ (α := 𝔸) ((isFinitary_iff.1 hfin).subset fun b _ => ?_)
  exact ⟨Set.mem_univ b, (lt_of_lt_of_le one_pos (hx b)).ne'⟩

end Identity

section Representation

-- FinIneqSolv reads an encoded finite representation back: it accepts the encoding exactly when
-- the representation is well formed and its system has a finitary solution.
theorem finIneqSolv_bitEncode (F : SolutionDomain) (c : SystemCode) :
    finIneqSolv F (MetaMathlibExt.BitstringEncoding.bitEncode c) = true ↔
      SystemCode.WellFormed c ∧ HasFinitarySolution ℕ F (SystemCode.toSystem c) := by
  rw [finIneqSolv_apply, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode]
  simp only [decide_eq_true_iff]

-- FinIneqSolv rejects every bitstring that decodes to no finite representation.
theorem finIneqSolv_of_bitDecode_eq_none (F : SolutionDomain) {w : List Bool}
    (h : MetaMathlibExt.BitstringEncoding.bitDecode (α := SystemCode) w = none) :
    finIneqSolv F w = false := by
  rw [finIneqSolv_apply, h]

-- The empty bitstring decodes to no finite representation, so it is rejected.
example (F : SolutionDomain) : finIneqSolv F [] = false :=
  finIneqSolv_of_bitDecode_eq_none F rfl

end Representation

end CSLibExtTest.Algorithms.OrbitFiniteLinearInequalities
