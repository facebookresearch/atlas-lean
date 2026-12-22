/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolynomialEncoding.FunProp

/-! Tests for `fun_prop` on polynomial time. -/

open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding

-- Selection, the Boolean connectives and the list constructors.
example : IsPolyTime fun p : (Bool × Bool) × List Bool =>
    (cond p.1.2 p.1.1 (p.2.headD false), p.2.tail ++ [p.1.1], !p.1.2 && p.2.isEmpty) := by
  fun_prop

-- A flat map whose body reads the whole input.
example : IsPolyTime fun p : List Bool × List (List Bool) => p.2.flatMap fun l => l ++ p.1 := by
  fun_prop

-- A filter and a map.
example : IsPolyTime fun p : Bool × List Bool => (p.2.filter fun b => b == p.1).map (! ·) := by
  fun_prop

-- Unrolling a fixed list of indices.
example : IsPolyTime fun l : List Bool => [0, 1, 2].flatMap fun (_ : ℕ) => l :=
  isPolyTime_flatMap_const _ (fun _ _ => isPolyTime_fun_id)

-- Iterating `tail` as many times as the length removes the whole list.
example : IsPolyTime fun l : List Bool => (fun r : List Bool => r.tail)^[l.length] l :=
  isPolyTime_iterate_measure_const (isPolyTime_fun_tail isPolyTime_fun_id) List.length 0
    (fun l h => by simp [List.eq_nil_of_length_eq_zero h])
    (fun l h => by cases l <;> simp_all)
    (fun l => (length_le_encode_list l).trans (le_refl _))
    (fun l => by
      cases l with
      | nil => simp
      | cons b l => simp [encode_cons, length_delimit])

example : (fun r : List Bool => r.tail)^[2] [true, false] = [] := rfl
