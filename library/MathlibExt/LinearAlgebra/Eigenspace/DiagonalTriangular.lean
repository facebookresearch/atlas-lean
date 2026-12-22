/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.Order.Sigma
import MathlibExt.LinearAlgebra.Triangularization

/-!
# Diagonal and upper-triangular matrices in one basis

A commuting operator preserves each eigenspace of a diagonalizable operator. Triangularizing the
restrictions separately keeps the first operator diagonal when the bases are put together.

## Main results

* `Commute.exists_basis_isDiag_and_isUpperTriangular`: a common basis with the diagonal form
  retained for the diagonalizable member of a commuting pair.
-/

public section

open Module Module.End
open MathlibExt.LinearAlgebra.TriangularizationWanted

namespace Commute

/-- **One diagonal and one upper-triangular matrix in the same basis.** Let $S$ and $T$ commute
on a finite-dimensional vector space over an algebraically closed field. If some basis makes the
matrix of $S$ diagonal, then there is an ordered basis in which $S$ has a diagonal matrix and
$T$ has an upper-triangular matrix.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
[§5E, Exercise 7, p. 180](https://linear.axler.net/LADR4e.pdf#page=194), for a complex space
with a diagonalizing basis for $S$. The extension to other algebraically closed fields is
derived here. -/
theorem exists_basis_isDiag_and_isUpperTriangular {K V : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {S T : End K V} (h : Commute S T)
    (hS : ∃ b : Basis (Fin (finrank K V)) K V, (LinearMap.toMatrix b b S).IsDiag) :
    ∃ b : Basis (Fin (finrank K V)) K V,
      (LinearMap.toMatrix b b S).IsDiag ∧ (LinearMap.toMatrix b b T).IsUpperTriangular := by
  classical
  -- Only the order within each eigenspace matters; any ordering of the scalars will do.
  let : LinearOrder K := linearOrderOfSTO WellOrderingRel
  obtain ⟨b₀, hb₀⟩ := hS
  have htop : ⨆ a : K, S.eigenspace a = ⊤ := by
    have hdiag := Matrix.iSup_eigenspace_toLin_diagonal_eq_top (LinearMap.toMatrix b₀ b₀ S).diag b₀
    rwa [hb₀.diagonal_diag, Matrix.toLin_toMatrix] at hdiag
  have hint := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    S.eigenspaces_iSupIndep htop
  let E (a : K) := S.eigenspace a
  let ι (a : K) := Fin (finrank K (E a))
  have hE (a : K) : ∀ x ∈ E a, T x ∈ E a := fun _ hx ↦ mapsTo_genEigenspace_of_comm h a 1 hx
  let t (a : K) := T.restrict (hE a)
  have htri (a : K) : ∃ b : Basis (ι a) K (E a), (LinearMap.toMatrix b b (t a)).IsUpperTriangular :=
    exists_basis_upperTriangular_toMatrix (t a) (IsAlgClosed.splits _) (by simp [ι])
  choose b hb using htri
  let I := Σₗ a : K, ι a
  let B : Basis I K V := hint.collectedBasis b
  let : Fintype I := Fintype.ofEquiv _ (B.indexEquiv (finBasis K V)).symm
  let e := Fintype.orderIsoFinOfCardEq I (finrank_eq_card_basis B).symm
  let C := B.reindex e.symm.toEquiv
  refine ⟨C, ?_, ?_⟩
  · intro i j hij
    have hj : C j ∈ S.eigenspace (e j).1 := by
      rw [show C = B.reindex e.symm.toEquiv from rfl, Basis.reindex_apply]
      exact hint.collectedBasis_mem b (e j)
    simp [LinearMap.toMatrix_apply, mem_eigenspace_iff.mp hj, Basis.repr_self, hij]
  · intro i j hji
    have hij : e j < e i := e.strictMono hji
    simp only [C, LinearMap.toMatrix_apply, Basis.reindex_apply, Basis.repr_reindex_apply]
    change B.repr (T (B (e j))) (e i) = 0
    generalize e j = u, e i = v at hij ⊢
    rcases u with ⟨a, j⟩
    rcases v with ⟨a', i⟩
    have hx := hE a _ (hint.collectedBasis_mem b ⟨a, j⟩)
    rcases hij with ⟨_, _, haa'⟩ | ⟨_, _, hlt⟩
    · exact hint.collectedBasis_repr_of_mem_ne b haa'.ne hx
    · rename_i i'
      refine (hint.collectedBasis_repr_of_mem b (a := i') hx).trans ?_
      simpa only [LinearMap.toMatrix_apply, t, LinearMap.restrict_apply, hint.collectedBasis_coe]
        using hb a hlt

end Commute
