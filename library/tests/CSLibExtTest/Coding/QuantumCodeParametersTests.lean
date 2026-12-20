/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.QuantumCodeParameters
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests for exact quantum code parameters

On one qubit the full space has dimension two. Its projector is the identity, so the only
weight-zero error compresses to the identity. The weight-one bit flip exchanges the two basis
states, so its compression has a nonzero off-diagonal entry and is not a scalar multiple of the
projector. On two qubits, both `X ⊗ I` and `X ⊗ X` compress to nonscalar operators on the full
space. The first rules out distance two although the second is a weight-two witness.
-/

namespace Cslib.CodingTheory.QuantumCode.Tests

open scoped Matrix
open Cslib.CodingTheory.CSS Matrix

local notation "Bits" => (Fin 1 → ZMod 2)
local notation "Operator" => Matrix Bits Bits ℂ
local notation "Full" => (⊤ : Submodule ℂ (Bits → ℂ))

private theorem full_dim : Module.finrank ℂ Full = 2 := by
  simp [Module.finrank_fintype_fun_eq_card]

private theorem range_one : LinearMap.range (Matrix.toLin' (1 : Operator)) = Full := by simp

-- The label of X is nonzero on the only qubit.
private theorem weight_X : pauliWeight (1 : Bits) 0 = 1 := by
  rw [pauliWeight_eq_hammingNorm]
  decide

-- In column zero a nonzero bit flip sends the basis vector at zero to the one at `a`.
private theorem flip_not_scalar {n : ℕ} (a : Fin n → ZMod 2) (ha : a ≠ 0) (c : ℂ) :
    (1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) * pauli a 0 * 1 ≠ c • 1 := by
  intro h
  have hentry := congrArg (fun M : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ => M a 0) h
  have hX : pauli a 0 a 0 = 1 := by
    change Matrix.col (pauli a 0) 0 a = 1
    rw [← Matrix.mulVec_single_one, pauli_mulVec_apply]
    simp [add_self_eq_zero, sign_zero]
  simp [hX, ha] at hentry

-- Both labels must vanish at weight zero, so this error fixes each basis vector.
private theorem full_detects_weight_zero {n : ℕ} (a b : Fin n → ZMod 2)
    (hw : pauliWeight a b < 1) :
    ∃ c : ℂ, (1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) * pauli a b * 1 = c • 1 := by
  rw [pauliWeight_eq_hammingNorm, hammingNorm_lt_one, funext_iff] at hw
  have ha : a = 0 := funext fun i => congrArg Prod.fst (hw i)
  have hb : b = 0 := funext fun i => congrArg Prod.snd (hw i)
  subst a b
  refine ⟨1, ?_⟩
  simp only [one_mul, mul_one, one_smul]
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [Matrix.one_mulVec]
  funext i
  simp [pauli_mulVec_apply, sign_zero]

example : IsNKDQuantumCode 1 1 1 Full := by
  apply (isNKDQuantumCode_iff (k := 1) (d := 1) conjTranspose_one (one_mul _)
    range_one).mpr
  exact ⟨le_rfl, le_rfl, le_rfl, full_dim, full_detects_weight_zero,
    1, 0, weight_X, flip_not_scalar 1 (by decide)⟩

example : ¬ IsNKDQuantumCode 1 1 0 Full := by
  intro h
  have hpos := ((isNKDQuantumCode_iff conjTranspose_one (one_mul _) range_one).mp h).2.2.1
  omega

local notation "Bits₂" => (Fin 2 → ZMod 2)
local notation "Operator₂" => Matrix Bits₂ Bits₂ ℂ
local notation "Full₂" => (⊤ : Submodule ℂ (Bits₂ → ℂ))

private theorem XI_weight_and_compression :
    pauliWeight (![1, 0] : Bits₂) 0 = 1 ∧
      ∀ c : ℂ, (1 : Operator₂) * pauli ![1, 0] 0 * 1 ≠ c • 1 := by
  constructor
  · rw [pauliWeight_eq_hammingNorm]
    decide
  · exact flip_not_scalar ![1, 0] (by decide)

example : pauliWeight (1 : Bits₂) 0 = 2 ∧
    ∀ c : ℂ, (1 : Operator₂) * pauli 1 0 * 1 ≠ c • 1 := by
  constructor
  · rw [pauliWeight_eq_hammingNorm]
    decide
  · exact flip_not_scalar 1 (by decide)

example : ¬ IsNKDQuantumCode 2 2 2 Full₂ := by
  have hR : LinearMap.range (Matrix.toLin' (1 : Operator₂)) = Full₂ := by simp
  intro h
  obtain ⟨_, _, _, _, hlo, _⟩ := (isNKDQuantumCode_iff conjTranspose_one (one_mul _) hR).mp h
  obtain ⟨c, hc⟩ := hlo ![1, 0] 0 (by rw [XI_weight_and_compression.1]; decide)
  exact XI_weight_and_compression.2 c hc

example : ¬ IsNKDQuantumCode 1 2 1 Full := by
  intro h
  have hdim := ((isNKDQuantumCode_iff conjTranspose_one (one_mul _) range_one).mp h).2.2.2.1
  rw [full_dim] at hdim
  norm_num at hdim

-- A one-state code is not assigned a distance by the [[n, k, d]] convention used here.
example (d : ℕ) :
    ¬ IsNKDQuantumCode 1 0 d
      (LinearMap.range (Matrix.toLin' (Matrix.single (0 : Bits) (0 : Bits) (1 : ℂ)))) := by
  let P : Operator := Matrix.single 0 0 1
  have hP : Pᴴ = P := by simp [P]
  have hPP : P * P = P := by simp [P, Matrix.single_mul_single_same]
  intro h
  have hk := ((isNKDQuantumCode_iff hP hPP rfl).mp h).2.1
  omega

-- Client: an arbitrary use of the exact-distance API need not supply a projector.
example : ∃ d ≤ 1, IsNKDQuantumCode 1 1 d Full :=
  exists_isNKDQuantumCode Full le_rfl full_dim

end Cslib.CodingTheory.QuantumCode.Tests
