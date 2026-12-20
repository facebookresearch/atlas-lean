/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Data.ZMod.Defs
public import CSLibExt.Complexity.Algebraic.MatrixMultiplicationExponent

/-!
# TENSOR RANK over a prime field

The input lists the slices of a tensor and gives the rank bound in binary. The prime
is fixed, not part of the input. These definitions are shared by the membership and
hardness statements.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.TensorRankPrimeField

open Cslib.Complexity.Algebraic.MatrixMultiplicationExponent (HasTrilinearRankAtMost)

/-- An instance: the tensor, as a list of `n₁` slices of `n₂` rows of `n₃` entries, and the
bound `r`. -/
abbrev TensorRankPrimeFieldInstance := List (List (List ℕ)) × ℕ

/-- The first dimension `n₁`: the number of slices. -/
def dim₁ (i : TensorRankPrimeFieldInstance) : ℕ := i.1.length

/-- The second dimension `n₂`: the number of rows of the first slice. -/
def dim₂ (i : TensorRankPrimeFieldInstance) : ℕ := (i.1.headD []).length

/-- The third dimension `n₃`: the length of the first row of the first slice. -/
def dim₃ (i : TensorRankPrimeFieldInstance) : ℕ := ((i.1.headD []).headD []).length

/-- The entry `T[a][b][c]`, as a natural number. -/
def entry (i : TensorRankPrimeFieldInstance) (a b c : ℕ) : ℕ :=
  ((i.1.getD a []).getD b []).getD c 0

/-- Well-formedness of an instance for the prime `p`: every slice has `n₂` rows, every row has
`n₃` entries, and every entry is below `p`. -/
def WellFormed (p : ℕ) (i : TensorRankPrimeFieldInstance) : Prop :=
  ∀ s ∈ i.1, s.length = dim₂ i ∧ ∀ row ∈ s, row.length = dim₃ i ∧ ∀ x ∈ row, x < p

/-- The tensor of the instance as a coefficient function over `ZMod p`. -/
def tensor (p : ℕ) (i : TensorRankPrimeFieldInstance) :
    Fin (dim₁ i) → Fin (dim₂ i) → Fin (dim₃ i) → ZMod p :=
  fun a b c => ((entry i a b c : ℕ) : ZMod p)

/-- The tensor has rank at most `r` over `ZMod p`: it is the sum of at most `r` rank-one
tensors `u ⊗ v ⊗ w`. -/
def TensorRankPrimeFieldFeasible (p : ℕ) (i : TensorRankPrimeFieldInstance) : Prop :=
  HasTrilinearRankAtMost (tensor p i) i.2

open Classical in
/-- TENSOR RANK over `ZMod p` as a decision problem over bitstrings. -/
noncomputable def tensorRankPrimeFieldDec (p : ℕ) :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := TensorRankPrimeFieldInstance) x with
  | some i => decide (WellFormed p i ∧ TensorRankPrimeFieldFeasible p i)
  | none => false

-- Unfolding rules for the two proofs that use the definitions.
theorem dim₁_eq (i : TensorRankPrimeFieldInstance) : dim₁ i = i.1.length := by
  exact Eq.refl _

theorem dim₂_eq (i : TensorRankPrimeFieldInstance) : dim₂ i = (i.1.headD []).length := by
  exact Eq.refl _

theorem dim₃_eq (i : TensorRankPrimeFieldInstance) :
    dim₃ i = ((i.1.headD []).headD []).length := by
  exact Eq.refl _

theorem entry_eq (i : TensorRankPrimeFieldInstance) (a b c : ℕ) :
    entry i a b c = ((i.1.getD a []).getD b []).getD c 0 := by
  exact Eq.refl _

theorem wellFormed_iff (p : ℕ) (i : TensorRankPrimeFieldInstance) :
    WellFormed p i ↔ ∀ s ∈ i.1, s.length = dim₂ i ∧
      ∀ row ∈ s, row.length = dim₃ i ∧ ∀ x ∈ row, x < p := Iff.rfl

theorem tensor_apply (p : ℕ) (i : TensorRankPrimeFieldInstance) (a b c) :
    tensor p i a b c = (entry i a b c : ZMod p) := by
  exact Eq.refl _

theorem feasible_iff (p : ℕ) (i : TensorRankPrimeFieldInstance) :
    TensorRankPrimeFieldFeasible p i ↔ HasTrilinearRankAtMost (tensor p i) i.2 := Iff.rfl

open MetaMathlibExt.BitstringEncoding in
theorem dec_iff (p : ℕ) (x : List Bool) : tensorRankPrimeFieldDec p x = true ↔
    ∃ i, bitDecode x = some i ∧ WellFormed p i ∧ TensorRankPrimeFieldFeasible p i := by
  classical
  cases h : bitDecode (α := TensorRankPrimeFieldInstance) x <;> simp [tensorRankPrimeFieldDec, h]

end MetaMathlibExt.Complexity.NPComplete.TensorRankPrimeField
