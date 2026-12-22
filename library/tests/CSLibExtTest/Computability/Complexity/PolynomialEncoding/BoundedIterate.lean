/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolynomialEncoding.Fold

/-! Tests for bounded iteration from a polynomial-time start. -/

open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding

private theorem length_encode_iterate_tail : ∀ (i : ℕ) (s : List Bool),
    (bitEncode ((List.tail)^[i] s)).length ≤ (bitEncode s).length
  | 0, _ => le_rfl
  | i + 1, s => by
    rw [Function.iterate_succ_apply]
    refine (length_encode_iterate_tail i s.tail).trans ?_
    cases s with
    | nil => exact le_rfl
    | cons b s =>
      simp only [List.tail_cons, encode_bits_cons, List.length_cons]
      omega

-- Iterating the tail map from the input itself: the values only get shorter.
example : IsPolyTime fun s : List Bool => (List.tail)^[(bitEncode s).length + 1] s :=
  isPolyTime_iterate_start isPolyTime_bits_id isPolyTime_list_tail Polynomial.X
    (fun s i _ => by
      rw [Polynomial.eval_X]
      exact length_encode_iterate_tail i s)
