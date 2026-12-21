/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SatisfiabilityOfQuadraticEquationsOverGFqDefs
import Mathlib.Tactic.NormNum.Prime

namespace MetaMathlibExt.Complexity.NPComplete.SatisfiabilityOfQuadraticEquationsOverGFq

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The encoding of an instance, with the instance type fixed for elaboration. -/
private abbrev enc (i : QuadraticEquationsInstance) : List Bool := bitEncode i

private theorem accepts_encoding (i : QuadraticEquationsInstance) :
    quadraticEquationsDec (bitEncode i) = true ↔
      WellFormed i ∧ QuadraticEquationsFeasible i := by
  simp [quadraticEquationsDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : QuadraticEquationsInstance)
    (h : ¬ WellFormed i) : quadraticEquationsDec (bitEncode i) = false := by
  simp [quadraticEquationsDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : quadraticEquationsDec [true] = false := by
  have h : bitDecode (α := QuadraticEquationsInstance) [true] = none := rfl
  simp [quadraticEquationsDec, h]

/-- Over `GF[2]`, the single equation `1 · x₀ = 0` is solved by `x₀ = 0` (`K = 1`). -/
example : quadraticEquationsDec (enc (2, 1, [[(1, [0])]], 1)) = true := by
  refine (accepts_encoding _).2 ⟨⟨by norm_num, by decide, by simp, by decide⟩, {0}, by decide,
    fun _ => 0, ?_⟩
  intro k hk
  simp only [Finset.mem_singleton] at hk
  subst hk
  simp [poly, term, var]

/-- A term is a coefficient times a product of variables: `2 · x₀` is `0` over `GF[2]`. -/
example : poly 2 1 [(2, [0])] = 0 := by
  have h : (2 : ZMod 2) = 0 := rfl
  simp [poly, term, h]

/-- A modulus `q = 4` is not prime, so the instance is rejected. -/
example : quadraticEquationsDec (enc (4, 1, [[(1, [0])]], 1)) = false :=
  rejects_malformed _ fun h => absurd h.1 (by norm_num)

end MetaMathlibExt.Complexity.NPComplete.SatisfiabilityOfQuadraticEquationsOverGFq
