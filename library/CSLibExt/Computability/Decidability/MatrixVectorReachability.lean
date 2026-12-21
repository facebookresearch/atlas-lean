/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.GeneratedSemigroup

/-!
# Vector reachability for integer matrix semigroups

At a fixed dimension, the input is a list of square integer matrices and two row
vectors. The question is whether a nonempty product from the list sends the initial
vector to the target by right multiplication. Vector mortality is the case where
the target vector is zero.

## References

* Vesa Halava, Tero Harju and Mika Hirvensalo, *Undecidability bounds for integer matrices
  using Claus instances*, International Journal of Foundations of Computer Science 18(5),
  2007, pp. 931–948, [doi:10.1142/S0129054107005066](https://doi.org/10.1142/S0129054107005066),
  §1, Problem 4, and §5 in the
  [authors' copy](https://users.utu.fi/harju/articles/HHH_ClausInst.pdf).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Decidability.MatrixVectorReachability

variable {d : ℕ}

/-- A row vector reaches a target when right multiplication by an element of the
specified matrix semigroup sends it to that target. The identity is not adjoined. -/
def reachable (generators : List (Matrix (Fin d) (Fin d) ℤ)) (u v : Fin d → ℤ) : Prop :=
  ∃ M ∈ Matrix.generatedSemigroup generators.get, Matrix.vecMul u M = v

/-- A row vector is mortal if some nonempty product of the generators sends it to zero. -/
def mortal (generators : List (Matrix (Fin d) (Fin d) ℤ)) (u : Fin d → ℤ) : Prop :=
  reachable generators u 0

private theorem vecMul_foldl (A : List (Matrix (Fin d) (Fin d) ℤ)) (u : Fin d → ℤ)
    (is : List (Fin A.length)) (M : Matrix (Fin d) (Fin d) ℤ) :
    Matrix.vecMul u (is.foldl (fun P j ↦ P * A.get j) M) =
      is.foldl (fun v j ↦ Matrix.vecMul v (A.get j)) (Matrix.vecMul u M) := by
  induction is generalizing M with
  | nil => rfl
  | cons j js ih => rw [List.foldl_cons, List.foldl_cons, ih, Matrix.vecMul_vecMul]

/-- To reach a target, apply one generator to the initial row vector and then apply
zero or more further generators in order. The intermediate values are row vectors. -/
theorem reachable_iff_exists_fold (A : List (Matrix (Fin d) (Fin d) ℤ)) (u v : Fin d → ℤ) :
    reachable A u v ↔ ∃ (i : Fin A.length) (is : List (Fin A.length)),
      is.foldl (fun w j ↦ Matrix.vecMul w (A.get j)) (Matrix.vecMul u (A.get i)) = v := by
  constructor
  · rintro ⟨M, hM, hv⟩
    obtain ⟨i, is, rfl⟩ := (Matrix.mem_generatedSemigroup_iff A.get).1 hM
    exact ⟨i, is, (vecMul_foldl A u is (A.get i)).symm.trans hv⟩
  · rintro ⟨i, is, hv⟩
    refine ⟨_, (Matrix.mem_generatedSemigroup_iff A.get).2 ⟨i, is, rfl⟩, ?_⟩
    exact (vecMul_foldl A u is (A.get i)).trans hv

/-- Applying a single listed matrix gives a reachability witness. -/
theorem reachable_of_mem {A : List (Matrix (Fin d) (Fin d) ℤ)} {M : Matrix (Fin d) (Fin d) ℤ}
    (h : M ∈ A) (u : Fin d → ℤ) : reachable A u (Matrix.vecMul u M) := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp h
  exact (reachable_iff_exists_fold A _ _).2 ⟨i, [], rfl⟩

/-- Successive reachability witnesses compose by multiplying their matrices in traversal order. -/
theorem reachable_trans {A : List (Matrix (Fin d) (Fin d) ℤ)} {u v w : Fin d → ℤ}
    (huv : reachable A u v) (hvw : reachable A v w) : reachable A u w := by
  obtain ⟨M, hM, hv⟩ := huv
  obtain ⟨N, hN, hw⟩ := hvw
  exact ⟨M * N, mul_mem hM hN, by rw [← Matrix.vecMul_vecMul, hv, hw]⟩

/-- With no generators, there is no first factor, even for reaching the initial vector. -/
@[simp] theorem not_reachable_nil (u v : Fin d → ℤ) : ¬reachable [] u v := by
  intro h
  obtain ⟨i, _, _⟩ := (reachable_iff_exists_fold [] u v).1 h
  exact Fin.elim0 i

end Cslib.Decidability.MatrixVectorReachability
