/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# A basis of rank-one idempotents in the endomorphism space

The usual off-diagonal matrix unit $E_{ij}$ is not idempotent. Replacing it by $E_{ii}+E_{ij}$
while retaining the diagonal units gives a basis made entirely of projections onto lines.

## Main results

* `Module.End.exists_basis_rank_one_idempotents`: in dimension $n$, the endomorphism space has
  a basis of $n^2$ rank-one idempotents.
-/

public section

open Submodule

namespace Module.End

/-- **A basis of rank-one idempotent endomorphisms.** If $V$ has finite dimension $n$ over a
field, its endomorphism space has a basis indexed by pairs of indices from $1$ to $n$ in which
each basis element is idempotent and has one-dimensional range. For $n=0$ the basis is empty.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
[§5D, Exercise 17, p. 173](https://linear.axler.net/LADR4e.pdf#page=187), for a basis of
diagonalizable endomorphisms over the real or complex numbers. The rank-one idempotent basis
over an arbitrary field is derived here. -/
theorem exists_basis_rank_one_idempotents (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] :
    ∃ P : Basis (Fin (finrank K V) × Fin (finrank K V)) K (End K V),
      ∀ ij, IsIdempotentElem (P ij) ∧ finrank K (LinearMap.range (P ij)) = 1 := by
  classical
  let I := Fin (finrank K V)
  let b := finBasis K V
  let f (i j : I) := if i = j then b.coord i else b.coord i + b.coord j
  let P (ij : I × I) : End K V := (f ij.1 ij.2).smulRight (b ij.1)
  have hfix (i j : I) : f i j (b i) = 1 := by
    by_cases h : i = j <;> simp [f, h, Basis.coord_apply]
  have hunit (i j : I) : b.end (i, j) = (b.coord j).smulRight (b i) := by
    apply b.ext
    intro k
    by_cases h : j = k <;> simp [Basis.end_apply_apply, Basis.coord_apply, h]
  have hspan : ⊤ ≤ span K (Set.range P) := by
    rw [← b.end.span_eq]
    apply span_le.mpr
    rintro _ ⟨⟨i, j⟩, rfl⟩
    have hii : P (i, i) ∈ span K (Set.range P) := subset_span ⟨_, rfl⟩
    have hij : P (i, j) ∈ span K (Set.range P) := subset_span ⟨_, rfl⟩
    rw [hunit]
    by_cases h : i = j
    · subst j; simpa [P, f] using hii
    · have he : (b.coord j).smulRight (b i) = P (i, j) - P (i, i) := by
        ext x
        simp [P, f, h, add_smul]
      rw [he]
      exact (span K (Set.range P)).sub_mem hij hii
  let B := basisOfTopLeSpanOfCardEqFinrank P hspan (finrank_eq_card_basis b.end).symm
  refine ⟨B, fun ⟨i, j⟩ ↦ ?_⟩
  change IsIdempotentElem (B (i, j)) ∧ finrank K (B (i, j)).range = 1
  rw [show ⇑B = P from coe_basisOfTopLeSpanOfCardEqFinrank ..]
  constructor
  · change P (i, j) * P (i, j) = P (i, j)
    ext x
    simp [P, mul_apply_eq_comp, hfix]
  · have hf : f i j ≠ 0 := by
      intro h
      simpa [h] using hfix i j
    exact (LinearMap.range_smulRight_apply hf (b i)) ▸ finrank_span_singleton (b.ne_zero i)

end Module.End
