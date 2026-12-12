/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.QuadraticForm.CartanDieudonne
import Mathlib.Tactic.LinearCombination

/-! # Tests for `MathlibExt.LinearAlgebra.QuadraticForm.CartanDieudonne` -/

namespace MathlibExtTest.CartanDieudonne

open WantedExt.LinearAlgebra.CartanDieudonneWanted

-- Every isometry of a nondegenerate quadratic space has determinant `1` or `-1`.
example {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Invertible (2 : K)] (Q : QuadraticForm K V)
    (hQ : (QuadraticMap.associated (R := K) Q).SeparatingLeft) (φ : Q.IsometryEquiv Q) :
    LinearMap.det φ.toLinearEquiv.toLinearMap = 1 ∨
      LinearMap.det φ.toLinearEquiv.toLinearMap = -1 := by
  obtain ⟨h1, h2, -, -⟩ := cartan_dieudonne Q hQ
  obtain ⟨k, -, hk⟩ := h1 φ
  rw [h2 φ k hk]
  rcases Nat.even_or_odd k with he | ho
  · exact Or.inl he.neg_one_pow
  · exact Or.inr ho.neg_one_pow

-- In dimension two, an isometry of determinant `-1` is a single reflection.
example {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Invertible (2 : K)] (Q : QuadraticForm K V)
    (hQ : (QuadraticMap.associated (R := K) Q).SeparatingLeft) (hV : Module.finrank K V = 2)
    (φ : Q.IsometryEquiv Q) (hφ : LinearMap.det φ.toLinearEquiv.toLinearMap = -1) :
    IsReflectionProduct Q φ.toLinearEquiv 1 := by
  obtain ⟨h1, h2, -, -⟩ := cartan_dieudonne Q hQ
  obtain ⟨k, hk2, hk⟩ := h1 φ
  have hdet := h2 φ k hk
  rw [hφ] at hdet
  have h2ne : (2 : K) ≠ 0 := Invertible.ne_zero 2
  rcases Nat.even_or_odd k with he | ho
  · rw [he.neg_one_pow] at hdet
    exact absurd (by linear_combination -hdet : (2 : K) = 0) h2ne
  · obtain ⟨r, rfl⟩ := ho
    have : r = 0 := by omega
    subst this
    simpa using hk

-- In dimension three, an isometry of determinant `1` is a product of at most two reflections.
example {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Invertible (2 : K)] (Q : QuadraticForm K V)
    (hQ : (QuadraticMap.associated (R := K) Q).SeparatingLeft) (hV : Module.finrank K V = 3)
    (φ : Q.IsometryEquiv Q) (hφ : LinearMap.det φ.toLinearEquiv.toLinearMap = 1) :
    ∃ k ≤ 2, IsReflectionProduct Q φ.toLinearEquiv k := by
  obtain ⟨-, -, h3, -⟩ := cartan_dieudonne Q hQ
  obtain ⟨k, -, hk2, hk⟩ := (h3 φ).mp hφ
  exact ⟨k, by rw [hV] at hk2; omega, hk⟩

-- `-id` is never a product of fewer than `dim V` reflections.
example {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Invertible (2 : K)] (Q : QuadraticForm K V)
    (hQ : (QuadraticMap.associated (R := K) Q).SeparatingLeft) :
    ∃ ψ : Q.IsometryEquiv Q, ψ.toLinearEquiv.toLinearMap = -LinearMap.id ∧
      ∀ k < Module.finrank K V, ¬IsReflectionProduct Q ψ.toLinearEquiv k := by
  obtain ⟨-, -, -, ψ, hψ, hmin, -⟩ := cartan_dieudonne Q hQ
  exact ⟨ψ, hψ, fun k hk h => absurd (hmin k h) (by omega)⟩

-- A concrete nondegenerate space: the line `ℚ` with `Q x = x²`. Each of its isometries is a
-- product of at most one reflection.
example [Invertible (2 : ℚ)]
    (φ : (QuadraticMap.sq : QuadraticForm ℚ ℚ).IsometryEquiv QuadraticMap.sq) :
    ∃ k ≤ 1, IsReflectionProduct (QuadraticMap.sq : QuadraticForm ℚ ℚ) φ.toLinearEquiv k := by
  have hQ :
      (QuadraticMap.associated (R := ℚ) (QuadraticMap.sq : QuadraticForm ℚ ℚ)).SeparatingLeft := by
    intro x hx
    simpa using hx 1
  obtain ⟨h1, -, -, -⟩ := cartan_dieudonne _ hQ
  simpa using h1 φ

end MathlibExtTest.CartanDieudonne
