/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.LinearAlgebra.StdBasis

/-! # Finite dual frames

Every finite projective module has a finite family of elements and linear functionals
whose rank-one operators sum to the identity. The family need not be a basis.
-/

public section

/-- In a finite projective module, a finite dual frame reconstructs every element. -/
theorem Module.Finite.exists_dualFrame (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] :
    ∃ (n : ℕ) (e : Fin n → M) (φ : Fin n → Module.Dual R M), ∀ x, ∑ i, φ i x • e i = x := by
  obtain ⟨n, q, s, _, _, h⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  let b := Pi.basisFun R (Fin n)
  refine ⟨n, fun i => q (b i), fun i => (b.coord i).comp s, fun x => ?_⟩
  calc
    _ = q (∑ i, b.repr (s x) i • b i) := by simp [b, map_sum]
    _ = q (s x) := by rw [b.sum_repr]
    _ = x := DFunLike.congr_fun h x
