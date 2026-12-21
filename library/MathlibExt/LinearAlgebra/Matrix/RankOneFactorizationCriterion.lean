/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Tactic.FieldSimp

/-!
# A rank-one factorization criterion for nowhere-zero arrays

An `m × n` array with no zero entries over a field factors as `A i j = x i * y j` if and only if any two
of its rows are proportional.

## Main declarations

* `exists_mul_eq_iff_forall_rows_proportional`
-/

@[expose] public section

/-- A nowhere-zero array `A : Fin m → Fin n → F` (`m, n > 0`) is `A i j = x i * y j` for some `x`, `y` iff
every two rows are proportional. -/
theorem exists_mul_eq_iff_forall_rows_proportional {F : Type*} [Field F] {m n : ℕ} (hm : 0 < m)
    (hn : 0 < n)
    (A : Fin m → Fin n → F) (hA : ∀ i j, A i j ≠ 0) :
    (∃ (x : Fin m → F) (y : Fin n → F), ∀ i j, A i j = x i * y j) ↔
    (∀ i₁ i₂ : Fin m, ∃ c : F, ∀ j : Fin n, A i₁ j = c * A i₂ j) := by
  constructor
  · rintro ⟨x, y, hxy⟩ i₁ i₂
    have hxi₂ : x i₂ ≠ 0 := by
      intro heq
      exact hA i₂ ⟨0, hn⟩ (by simp [hxy i₂ ⟨0, hn⟩, heq])
    exact ⟨x i₁ / x i₂, fun j => by
      rw [hxy i₁ j, hxy i₂ j]; field_simp⟩
  · intro h
    choose c hc using fun i => h i ⟨0, hm⟩
    exact ⟨c, A ⟨0, hm⟩, fun i j => hc i j⟩
