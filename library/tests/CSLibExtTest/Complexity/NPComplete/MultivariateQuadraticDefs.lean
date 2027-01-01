/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultivariateQuadraticDefs

namespace MetaMathlibExt.Complexity.NPComplete.MultivariateQuadraticOverFiniteField

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

variable (F : Type) [Field F] [Fintype F]

private theorem accepts_encoding (i : MQInstance) :
    mqDec F (bitEncode i) = true ↔ WellFormed F i ∧ MQFeasible F i := by
  simp [mqDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : MQInstance) (h : ¬ WellFormed F i) :
    mqDec F (bitEncode i) = false := by
  simp [mqDec, bitDecode_bitEncode, h]

/-- An instance with no variables is malformed, as main's MQ problem needs `n > 0`. -/
example : mqDec F (bitEncode ((0, [[]], [0]) : MQInstance)) = false :=
  rejects_malformed F _ (by simp [WellFormed])

/-- A term with three variables is malformed. -/
example : ¬ WellFormed F (3, [[(0, [0, 1, 2])]], [0]) := by
  simp [WellFormed]

/-- The single equation `c = c`, for the constant `c` with index `0`, is solvable. -/
example : MQFeasible F (1, [[(0, [])]], [0]) := by
  refine ⟨Nat.one_pos, Nat.one_pos, ⟨fun k => poly F 1 ([[(0, [])]].get k), fun k => ?_⟩,
    fun _ => rfl, ?_⟩
  · simp [poly, term]
  · refine ((MultivariateQuadratic.multivariateQuadratic F 1 1 _ _).2.1 _ _).2 ⟨0, ?_⟩
    funext k
    simp [MultivariateQuadratic.evaluate, poly, term]

end MetaMathlibExt.Complexity.NPComplete.MultivariateQuadraticOverFiniteField
