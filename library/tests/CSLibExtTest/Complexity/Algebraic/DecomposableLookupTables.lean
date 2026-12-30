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
* A decomposable table has `0 < c`, and no table is `0`-decomposable.
* The zero table is decomposable with no subtables, for any cost constants.
* A family is `c`-decomposable exactly when one pair of cost constants makes every table of the
  family decomposable.
-/

namespace Cslib.Complexity.DecomposableLookupTables

example {m : ℕ} (x : Fin m → ℚ) : tableMultilinearExt (fun _ => (0 : ℚ)) x = 0 := by
  simp [tableMultilinearExt]

example (c k : ℕ) (T : ∀ m : ℕ, (Fin c → Fin m → Bool) → ℚ) (h : (cDecomposable ℚ c k).1 T) :
    0 < c :=
  (((cDecomposable ℚ c k).2 T).1 h).1

example (k : ℕ) (T : ∀ m : ℕ, (Fin 0 → Fin m → Bool) → ℚ) : ¬ (cDecomposable ℚ 0 k).1 T :=
  fun h => lt_irrefl 0 (((cDecomposable ℚ 0 k).2 T).1 h).1

example (c k C D m : ℕ) (T : (Fin c → Fin m → Bool) → ℚ) (h : IsDecomposableTable ℚ c k C D T) :
    0 < c :=
  h.1

example (k C D m : ℕ) (T : (Fin 0 → Fin m → Bool) → ℚ) : ¬ IsDecomposableTable ℚ 0 k C D T :=
  fun h => lt_irrefl 0 h.1

example (C D m : ℕ) : IsDecomposableTable ℚ 1 0 C D (fun _ : Fin 1 → Fin m → Bool => (0 : ℚ)) :=
  ⟨Nat.one_pos, Fin.elim0, Fin.elim0, 0, Fin.elim0, fun j => j.elim0, fun j => j.elim0,
    fun j => j.elim0, by simp, fun _ => by simp⟩

example (F : Type*) [Field F] (c k : ℕ) (T : ∀ m : ℕ, (Fin c → Fin m → Bool) → F) :
    (cDecomposable F c k).1 T ↔ ∃ C D : ℕ, ∀ m : ℕ, IsDecomposableTable F c k C D (T m) := by
  rw [(cDecomposable F c k).2 T]
  constructor
  · rintro ⟨hc, S, E, g, chunk, C, D, hE, hsize, hdeg, htot, hT⟩
    exact ⟨C, D, fun m =>
      ⟨hc, S m, E m, g m, chunk m, hE m, hsize m, hdeg m, htot m, hT m⟩⟩
  · rintro ⟨C, D, h⟩
    choose hc S E g chunk hE hsize hdeg htot hT using h
    exact ⟨hc 0, S, E, g, chunk, C, D, hE, hsize, hdeg, htot, hT⟩

end Cslib.Complexity.DecomposableLookupTables
