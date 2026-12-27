/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.LambekCalculusDerivabilityDefs

/-!
# Tests for LAMBEK CALCULUS DERIVABILITY definitions
-/

namespace CSLibExtTest.Complexity.NPComplete.LambekCalculusDerivabilityDefs

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.LambekCalculusDerivability

-- Postfix parsing: primitive, product, right division (`B A 1 = B / A`), left division (`A B 2`).
example : parse [3] [] = some (.prim 0) := rfl
example : parse [3, 4, 0] [] = some (.mul (.prim 0) (.prim 1)) := rfl
example : parse [3, 4, 1] [] = some (.over (.prim 0) (.prim 1)) := rfl
example : parse [3, 4, 2] [] = some (.under (.prim 0) (.prim 1)) := rfl

-- Degenerate and malformed postfix inputs fail to parse.
example : parse [] [] = none := rfl
example : parse [0] [] = none := rfl
example : parse [3, 0] [] = none := rfl
example : parse [3, 4] [] = none := rfl

-- Well-formedness rejects malformed token lists.
example : ¬ WellFormed (([[]], [3]) : LambekCalculusDerivabilityInstance) := by
  simp [WellFormed, parse]

example : ¬ WellFormed (([[3, 4]], [3]) : LambekCalculusDerivabilityInstance) := by
  simp [WellFormed, parse]

/-- Every derivable sequent in `L` has a nonempty antecedent. -/
private theorem derivable_nonempty {Γ : List LType} {A : LType} (h : Derivable Γ A) : Γ ≠ [] := by
  induction h with
  | ax _ => simp
  | cut _ _ ih₁ _ =>
    intro hnil
    simp only [List.append_eq_nil_iff] at hnil
    exact ih₁ hnil.1.2
  | rightOver hne _ _ => exact hne
  | leftOver _ _ _ _ => simp
  | rightUnder hne _ _ => exact hne
  | leftUnder _ _ _ _ => simp
  | rightMul _ _ ih₁ _ => exact List.append_ne_nil_of_left_ne_nil ih₁ _
  | leftMul _ _ => simp

/-- Signed count of primitive type `p`, invariant across every rule of `L`. -/
private def primBalance (p : ℕ) : LType → ℤ
  | .prim k => if k = p then 1 else 0
  | .mul A B => primBalance p A + primBalance p B
  | .over B A => primBalance p B - primBalance p A
  | .under A B => primBalance p B - primBalance p A

private theorem derivable_balance (p : ℕ) {Γ : List LType} {A : LType} (h : Derivable Γ A) :
    (Γ.map (primBalance p)).sum = primBalance p A := by
  induction h with
  | ax _ => simp
  | cut _ _ ih₁ ih₂ =>
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at ih₂ ⊢
    omega
  | rightOver _ _ ih =>
    simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at ih
    simp only [primBalance]
    omega
  | leftOver _ _ ih₁ ih₂ =>
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, primBalance] at ih₂ ⊢
    omega
  | rightUnder _ _ ih =>
    simp only [List.map_cons, List.sum_cons] at ih
    simp only [primBalance]
    omega
  | leftUnder _ _ ih₁ ih₂ =>
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, primBalance] at ih₂ ⊢
    omega
  | rightMul _ _ ih₁ ih₂ =>
    simp only [List.map_append, List.sum_append, primBalance]
    omega
  | leftMul _ ih =>
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, primBalance] at ih ⊢
    omega

-- Yes-instance: `(p₀ / p₁), (p₁ / p₂) → (p₀ / p₂)` (function composition).
private abbrev compInst : LambekCalculusDerivabilityInstance :=
  ([[3, 4, 1], [4, 5, 1]], [3, 5, 1])

example : lambekCalculusDerivabilityDec (bitEncode compInst) = true := by
  classical
  simp only [lambekCalculusDerivabilityDec, bitDecode_bitEncode, decide_eq_true_eq]
  have hd : Derivable [.over (.prim 0) (.prim 1), .over (.prim 1) (.prim 2)]
      (.over (.prim 0) (.prim 2)) := by
    apply Derivable.rightOver (by simp)
    have h1 : Derivable [.over (.prim 1) (.prim 2), .prim 2] (.prim 1) :=
      Derivable.leftOver (Γ := []) (Δ := []) (Derivable.ax (.prim 2)) (Derivable.ax (.prim 1))
    exact Derivable.leftOver (Γ := []) (Δ := []) h1 (Derivable.ax (.prim 0))
  refine ⟨by simp [WellFormed, parse], _, _, ?_, rfl, hd⟩
  rfl

-- Yes-instance: `p₀, (p₀ \ p₁) → p₁` via left division.
example : lambekCalculusDerivabilityDec (bitEncode (([[3], [3, 4, 2]], [4]) :
    LambekCalculusDerivabilityInstance)) = true := by
  classical
  simp only [lambekCalculusDerivabilityDec, bitDecode_bitEncode, decide_eq_true_eq]
  have hd : Derivable [.prim 0, .under (.prim 0) (.prim 1)] (.prim 1) :=
    Derivable.leftUnder (Γ := []) (Δ := []) (Derivable.ax (.prim 0)) (Derivable.ax (.prim 1))
  exact ⟨by simp [WellFormed, parse], _, _, rfl, rfl, hd⟩

-- No-instance: empty antecedent `→ p₀ / p₀` is well formed, yet underivable in `L`.
private abbrev emptyAntInst : LambekCalculusDerivabilityInstance := ([], [3, 3, 1])

example : WellFormed emptyAntInst ∧
    lambekCalculusDerivabilityDec (bitEncode emptyAntInst) = false := by
  classical
  refine ⟨by simp [WellFormed, parse], ?_⟩
  simp only [lambekCalculusDerivabilityDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, Γ, A, hΓ, -, hd⟩
  cases Γ with
  | nil => exact derivable_nonempty hd rfl
  | cons _ _ => simp at hΓ

-- No-instance: `p₀ → p₁` fails primitive balance.
private abbrev mismatchInst : LambekCalculusDerivabilityInstance := ([[3]], [4])

example : WellFormed mismatchInst ∧
    lambekCalculusDerivabilityDec (bitEncode mismatchInst) = false := by
  classical
  refine ⟨by simp [WellFormed, parse], ?_⟩
  simp only [lambekCalculusDerivabilityDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, Γ, A, hΓ, hA, hd⟩
  have hΓ' : Γ = [.prim 0] := by simpa [mismatchInst, parse] using hΓ.symm
  have hA' : A = .prim 1 := by simpa [mismatchInst, parse] using hA.symm
  subst hΓ' hA'
  have hb := derivable_balance 0 hd
  simp [primBalance] at hb

-- Undecodable bitstrings are rejected.
example : lambekCalculusDerivabilityDec [] = false := by
  have hx : bitDecode (α := LambekCalculusDerivabilityInstance) [] = none := rfl
  simp [lambekCalculusDerivabilityDec, hx]

example : lambekCalculusDerivabilityDec [true] = false := by
  have hx : bitDecode (α := LambekCalculusDerivabilityInstance) [true] = none := rfl
  simp [lambekCalculusDerivabilityDec, hx]

end CSLibExtTest.Complexity.NPComplete.LambekCalculusDerivabilityDefs
