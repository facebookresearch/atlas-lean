/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.GhouilaHouri
import MathlibExt.LinearAlgebra.Matrix.Determinant.TotallyUnimodularSigning

/-!
# Tests for `MathlibExt.LinearAlgebra.Matrix.GhouilaHouri`

Positive nonzero test on a $3 \times 3$ totally unimodular matrix
(`A = !![1, -1, 0; 0, 1, -1; 1, 0, -1]`) proving `A.IsTotallyUnimodular` via
`Matrix.isTotallyUnimodular_of_signing` and deriving row and column equicolorings on
`Finset.univ`, plus a negative boundary test on the $2 \times 2$ Hadamard matrix
`!![1, 1; 1, -1]` (entries in `{-1, 1}`, determinant `-2`, failing both `IsTotallyUnimodular`
and row equicoloring).
-/

open Matrix

namespace MathlibExtTest.LinearAlgebra.Matrix.GhouilaHouri

example :
    let A : Matrix (Fin 3) (Fin 3) ℤ := !![1, -1, 0; 0, 1, -1; 1, 0, -1]
    A.IsTotallyUnimodular ∧
      (∃ s : ↥(Finset.univ : Finset (Fin 3)) → ℤ,
        (∀ i, s i ∈ ({-1, 1} : Set ℤ)) ∧
          ∀ j : Fin 3,
            (∑ i : (Finset.univ : Finset (Fin 3)), s i * A i.1 j) ∈ ({-1, 0, 1} : Set ℤ)) ∧
      (∃ t : ↥(Finset.univ : Finset (Fin 3)) → ℤ,
        (∀ j, t j ∈ ({-1, 1} : Set ℤ)) ∧
          ∀ i : Fin 3,
            (∑ j : (Finset.univ : Finset (Fin 3)), A i j.1 * t j) ∈ ({-1, 0, 1} : Set ℤ)) := by
  intro A
  have htu : A.IsTotallyUnimodular := by
    refine Matrix.isTotallyUnimodular_of_signing (s := ![(1 : ℤ), 1, -1]) ?_ ?_ ?_ ?_
    · intro i; fin_cases i <;> simp
    · intro i j
      fin_cases i <;> fin_cases j <;>
        first | exact ⟨SignType.pos, by decide⟩ | exact ⟨SignType.neg, by decide⟩
              | exact ⟨SignType.zero, by decide⟩
    · intro j i₁ i₂ i₃ h₁ h₂ h₃
      fin_cases j <;> fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃ <;> simp_all [A]
    · intro j i₁ i₂ hne h₁ h₂
      fin_cases j <;> fin_cases i₁ <;> fin_cases i₂ <;> simp_all [A]
  have hiff := isTotallyUnimodular_iff_equicoloring 3 3 A
  exact ⟨htu, hiff.1.mp htu Finset.univ, hiff.2.mp htu Finset.univ⟩

/-- Negative boundary test: the $2 \times 2$ Hadamard matrix `H = !![1, 1; 1, -1]`
has all entries in `{-1, 1}` yet `det H = -2 ∉ {-1, 0, 1}`, so `¬ H.IsTotallyUnimodular` and
`Finset.univ` fails row equicoloring. -/
example :
    let H : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, -1]
    ¬ H.IsTotallyUnimodular ∧
      ¬ ∃ s : ↥(Finset.univ : Finset (Fin 2)) → ℤ,
        (∀ i, s i ∈ ({-1, 1} : Set ℤ)) ∧
          ∀ j : Fin 2, (∑ i, s i * H i j) ∈ ({-1, 0, 1} : Set ℤ) := by
  intro H
  have hnot_eq : ¬ ∃ s : ↥(Finset.univ : Finset (Fin 2)) → ℤ,
      (∀ i, s i ∈ ({-1, 1} : Set ℤ)) ∧
        ∀ j : Fin 2, (∑ i, s i * H i j) ∈ ({-1, 0, 1} : Set ℤ) := by
    rintro ⟨s, hs1, hs2⟩
    have h0 := hs1 ⟨0, Finset.mem_univ 0⟩
    have h1 := hs1 ⟨1, Finset.mem_univ 1⟩
    have hc0 := hs2 0
    have hc1 := hs2 1
    have huniv : (Finset.univ : Finset ↥(Finset.univ : Finset (Fin 2))) =
        {⟨0, Finset.mem_univ 0⟩, ⟨1, Finset.mem_univ 1⟩} := by decide
    have hne : (⟨0, Finset.mem_univ 0⟩ : ↥(Finset.univ : Finset (Fin 2))) ≠
        ⟨1, Finset.mem_univ 1⟩ := by decide
    rw [huniv, Finset.sum_pair hne] at hc0 hc1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, H, Matrix.of_apply] at h0 h1 hc0 hc1
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> simp_all
  have hnot_tu : ¬ H.IsTotallyUnimodular := fun htu =>
    hnot_eq ((isTotallyUnimodular_iff_equicoloring 2 2 H).1.mp htu Finset.univ)
  exact ⟨hnot_tu, hnot_eq⟩

end MathlibExtTest.LinearAlgebra.Matrix.GhouilaHouri
