/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.GeneratedSemigroup

/-!
# Scalar reachability for matrix semigroups

At a fixed dimension, the input consists of a finite list of square integer matrices, two
vectors, and a scalar. A yes instance admits a nonempty ordered product `N` of the listed
matrices for which the row `v`, matrix `N`, and column `u` give the prescribed scalar.
The matrices and both vectors vary with the input. The ambient identity is not adjoined.

## References

* Vesa Halava, Tero Harju and Mika Hirvensalo, *Undecidability bounds for integer matrices
  using Claus instances*, International Journal of Foundations of Computer Science 18(5),
  2007, pp. 931–948, [doi:10.1142/S0129054107005066](https://doi.org/10.1142/S0129054107005066),
  §1, Problem 5 in the [authors' copy](https://users.utu.fi/harju/articles/HHH_ClausInst.pdf).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Decidability.MatrixScalarReachability

variable {n : ℕ}

/-- **Scalar reachability.** Some nonempty product `N` of the generators satisfies
`v N uᵀ = a`, treating `v` as the row and `u` as the column. -/
def Reachable (generators : List (Matrix (Fin n) (Fin n) ℤ))
    (v u : Fin n → ℤ) (a : ℤ) : Prop :=
  ∃ N ∈ Matrix.generatedSemigroup generators.get, dotProduct (Matrix.vecMul v N) u = a

/-- The contraction can also be computed by applying the matrix to the column first. -/
theorem reachable_iff_mulVec (generators : List (Matrix (Fin n) (Fin n) ℤ))
    (v u : Fin n → ℤ) (a : ℤ) :
    Reachable generators v u a ↔
      ∃ N ∈ Matrix.generatedSemigroup generators.get, dotProduct v (Matrix.mulVec N u) = a := by
  simp only [Reachable, Matrix.dotProduct_mulVec]

/-- A witness consists of a first factor and a possibly empty tail of generator indices.
The fold multiplies the factors in their listed order. -/
theorem reachable_iff_exists_fold (generators : List (Matrix (Fin n) (Fin n) ℤ))
    (v u : Fin n → ℤ) (a : ℤ) :
    Reachable generators v u a ↔ ∃ (i : Fin generators.length)
      (is : List (Fin generators.length)),
      dotProduct (Matrix.vecMul v (is.foldl (fun P j ↦ P * generators.get j)
        (generators.get i))) u = a := by
  constructor
  · rintro ⟨N, hN, h⟩
    obtain ⟨i, is, rfl⟩ := (Matrix.mem_generatedSemigroup_iff generators.get).1 hN
    exact ⟨i, is, h⟩
  · rintro ⟨i, is, h⟩
    exact ⟨_, (Matrix.mem_generatedSemigroup_iff generators.get).2 ⟨i, is, rfl⟩, h⟩

/-- A single listed matrix is an admissible product. -/
theorem reachable_of_mem {generators : List (Matrix (Fin n) (Fin n) ℤ)}
    {N : Matrix (Fin n) (Fin n) ℤ} (hN : N ∈ generators) (v u : Fin n → ℤ) :
    Reachable generators v u (dotProduct (Matrix.vecMul v N) u) := by
  obtain ⟨i, rfl⟩ := List.get_of_mem hN
  exact (reachable_iff_exists_fold generators v u _).2 ⟨i, [], rfl⟩

/-- The empty family cannot reach any scalar, even zero. -/
@[simp] theorem not_reachable_nil (v u : Fin n → ℤ) (a : ℤ) : ¬Reachable [] v u a := by
  intro h
  obtain ⟨i, _, _⟩ := (reachable_iff_exists_fold [] v u a).1 h
  exact Fin.elim0 i

/-- If the row vector vanishes, the scalar `a` is reached exactly when there is at least one
listed generator and `a = 0`. -/
theorem reachable_zero_left_iff (generators : List (Matrix (Fin n) (Fin n) ℤ))
    (u : Fin n → ℤ) (a : ℤ) : Reachable generators 0 u a ↔ generators ≠ [] ∧ a = 0 := by
  constructor
  · rintro ⟨N, hN, h⟩
    exact ⟨fun he ↦ (not_reachable_nil 0 u a) (he ▸ ⟨N, hN, h⟩), by simpa using h.symm⟩
  · rintro ⟨hne, rfl⟩
    cases generators with
    | nil => exact (hne rfl).elim
    | cons N tail =>
      simpa using reachable_of_mem (generators := N :: tail) (N := N) (by simp) 0 u

end Cslib.Decidability.MatrixScalarReachability
