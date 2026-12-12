/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.DecomposableLookupTables
import Mathlib.Algebra.Field.Rat

/-!
# Tests for decomposable lookup tables

* The multilinear extension of the zero table is `0`.
* A `c`-decomposable family has `0 < c`.
* No table family is `0`-decomposable.
-/

namespace Cslib.Complexity.DecomposableLookupTables

example {m : ℕ} (x : Fin m → ℚ) : tableMultilinearExt (fun _ => (0 : ℚ)) x = 0 := by
  simp [tableMultilinearExt]

example (c k : ℕ) (T : ∀ m : ℕ, (Fin c → Fin m → Bool) → ℚ) (h : (cDecomposable ℚ c k).1 T) :
    0 < c :=
  (((cDecomposable ℚ c k).2 T).1 h).1

example (k : ℕ) (T : ∀ m : ℕ, (Fin 0 → Fin m → Bool) → ℚ) : ¬ (cDecomposable ℚ 0 k).1 T :=
  fun h => lt_irrefl 0 (((cDecomposable ℚ 0 k).2 T).1 h).1

end Cslib.Complexity.DecomposableLookupTables
