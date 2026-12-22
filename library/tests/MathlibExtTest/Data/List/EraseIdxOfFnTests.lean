/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Data.List.EraseIdxOfFn
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Deletion positions in finite integer tuples

These boundary cases delete the unique entry, either end of a two-entry
tuple, and each pair of distinct original positions in a three-entry tuple.
The remaining integer identifies the two deleted positions.
-/

set_option autoImplicit false

namespace EraseIdxOfFnTests

private def one : Fin 1 → ℤ := fun _ => 7
private def two : Fin 2 → ℤ := ![3, 7]
private def three : Fin 3 → ℤ := ![2, 3, 5]

example : (List.ofFn one).eraseIdx 0 = [] := by
  have h : (List.ofFn one).eraseIdx 0 =
      List.ofFn ((0 : Fin 1).removeNth one) := by
    simpa only [Fin.val_zero] using
      List.eraseIdx_ofFn one (0 : Fin 1)
  exact h.trans (by rfl)

example : (List.ofFn two).eraseIdx 0 = [7] := by
  have h : (List.ofFn two).eraseIdx 0 =
      List.ofFn ((0 : Fin 2).removeNth two) := by
    simpa only [Fin.val_zero] using
      List.eraseIdx_ofFn two (0 : Fin 2)
  exact h.trans (by rfl)

example : (List.ofFn two).eraseIdx 1 = [3] := by
  have h : (List.ofFn two).eraseIdx 1 =
      List.ofFn ((1 : Fin 2).removeNth two) := by
    simpa only [Fin.val_one] using
      List.eraseIdx_ofFn two (1 : Fin 2)
  exact h.trans (by rfl)

example : ((List.ofFn two).eraseIdx 1).eraseIdx 0 = [] := by
  have h : ((List.ofFn two).eraseIdx 1).eraseIdx 0 =
      List.ofFn ((0 : Fin 1).removeNth ((0 : Fin 1).castSucc.removeNth two)) := by
    simpa only [Fin.val_succ, Fin.val_zero] using
      List.eraseIdx_eraseIdx_ofFn two (0 : Fin 1) 0 le_rfl
  exact h.trans (by rfl)

example : ((List.ofFn three).eraseIdx 1).eraseIdx 0 = [5] := by
  have h : ((List.ofFn three).eraseIdx 1).eraseIdx 0 =
      List.ofFn ((0 : Fin 2).removeNth ((0 : Fin 2).castSucc.removeNth three)) := by
    simpa only [Fin.val_succ, Fin.val_zero] using
      List.eraseIdx_eraseIdx_ofFn three (0 : Fin 2) 0 le_rfl
  exact h.trans (by rfl)

example : ((List.ofFn three).eraseIdx 2).eraseIdx 0 = [3] := by
  have h : ((List.ofFn three).eraseIdx 2).eraseIdx 0 =
      List.ofFn ((1 : Fin 2).removeNth ((0 : Fin 2).castSucc.removeNth three)) := by
    simpa only [Fin.val_succ, Fin.val_zero, Fin.val_one] using
      List.eraseIdx_eraseIdx_ofFn three (0 : Fin 2) 1 (by decide)
  exact h.trans (by rfl)

example : ((List.ofFn three).eraseIdx 2).eraseIdx 1 = [2] := by
  have h : ((List.ofFn three).eraseIdx 2).eraseIdx 1 =
      List.ofFn ((1 : Fin 2).removeNth ((1 : Fin 2).castSucc.removeNth three)) := by
    simpa only [Fin.val_succ, Fin.val_one] using
      List.eraseIdx_eraseIdx_ofFn three (1 : Fin 2) 1 le_rfl
  exact h.trans (by rfl)

end EraseIdxOfFnTests
