/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions
import MathlibExt.LinearAlgebra.Eigenspace.CommonEigenvector

/-!
# Simultaneous triangularization of commuting operators

A common eigenvector spans a line invariant under the whole family. The induced operators on
its quotient still commute. We lift a triangularizing basis of the quotient, putting a basis of
the invariant line first.
-/

@[expose] public section

namespace Module.End

variable {K V : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- **A common triangularizing basis for a commuting family.** For a family $(T_i)_{i\in I}$
acting on a finite-dimensional vector space $V$ over an algebraically closed field $K$, suppose
$T_i T_j = T_j T_i$ for all $i,j$. There is one ordered basis of $V$ in which every $T_i$ has
zero entries below the diagonal. There is no finiteness restriction on $I$.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed.,
[§5E, Exercise 9(b), p. 180](https://linear.axler.net/LADR4e.pdf#page=194), for a commuting set
on a nonzero finite-dimensional complex space. The general field and the zero-dimensional case
are derived here. -/
theorem exists_basis_forall_isUpperTriangular_of_commute {ι : Type*} (T : ι → End K V)
    (hT : ∀ i j, Commute (T i) (T j)) :
    ∃ b : Basis (Fin (finrank K V)) K V, ∀ i, (LinearMap.toMatrix b b (T i)).IsUpperTriangular := by
  classical
  generalize hn : finrank K V = n
  induction n generalizing V with
  | zero => exact ⟨finBasisOfFinrankEq K V hn, fun _ i ↦ Fin.elim0 i⟩
  | succ n ih =>
    have hpos : 0 < finrank K V := hn ▸ Nat.zero_lt_succ n
    have : Nontrivial V := finrank_pos_iff.mp hpos
    obtain ⟨χ, v, hv, heig⟩ := exists_common_eigenvector_of_commute T hT
    let L : Submodule K V := K ∙ v
    have hL (i) : L ≤ L.comap (T i) := by
      change K ∙ v ≤ L.comap (T i)
      rw [Submodule.span_singleton_le_iff_mem]
      change T i v ∈ K ∙ v
      rw [heig]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
    let Q (i) := L.mapQ L (T i) (hL i)
    have hQ (i j) : Commute (Q i) (Q j) := by
      apply L.quot_hom_ext
      intro x
      exact congrArg L.mkQ (LinearMap.congr_fun (hT i j).eq x)
    have hdim : finrank K L = 1 := finrank_span_singleton hv
    obtain ⟨b, hb⟩ := ih Q hQ (by have := L.finrank_quotient_add_finrank; omega)
    let a := finBasisOfFinrankEq K L hdim
    let e : (Fin 1 ⊕ Fin n) ≃ Fin (n + 1) := finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))
    refine ⟨(a.sumQuot b).reindex e, fun k i j hji ↦ ?_⟩
    obtain ⟨i | i, rfl⟩ := e.surjective i <;> obtain ⟨j | j, rfl⟩ := e.surjective j
    · change j.val < i.val at hji
      omega
    · change 1 + j.val < i.val at hji
      omega
    · simp only [LinearMap.toMatrix_apply, Basis.reindex_apply, Basis.repr_reindex_apply,
        Equiv.symm_apply_apply, Basis.sumQuot_inl]
      exact a.sumQuot_repr_inr_of_mem b _ (hL k (a j).property) i
    · change 1 + j.val < 1 + i.val at hji
      have h : j < i := by omega
      simp only [LinearMap.toMatrix_apply, Basis.reindex_apply, Basis.repr_reindex_apply,
        Equiv.symm_apply_apply, Basis.sumQuot_repr_inr]
      change b.repr (Q k (Submodule.Quotient.mk ((a.sumQuot b) (.inr j)))) i = 0
      rw [Basis.sumQuot_inr]
      simpa only [LinearMap.toMatrix_apply] using hb k h

/-- **A common triangularizing basis for two commuting operators.** If $S$ and $T$ commute on
a finite-dimensional vector space over an algebraically closed field, one ordered basis makes
both matrices upper triangular.

Source: Axler, [*Linear Algebra Done Right*](https://linear.axler.net/LADR4e.pdf), 4th ed.,
§5E, 5.80, p. 178, states the result over the complex numbers, including dimension zero, although
its proof starts in dimension one. The extension to other algebraically closed fields is derived
here. -/
theorem _root_.Commute.exists_basis_isUpperTriangular {S T : End K V} (h : Commute S T) :
    ∃ b : Basis (Fin (finrank K V)) K V,
      (LinearMap.toMatrix b b S).IsUpperTriangular ∧
      (LinearMap.toMatrix b b T).IsUpperTriangular := by
  let F : Bool → End K V := fun i ↦ if i then T else S
  have hc (i j : Bool) : Commute (F i) (F j) := by
    cases i <;> cases j <;> first | exact Commute.refl _ | exact h | exact h.symm
  obtain ⟨b, hb⟩ := exists_basis_forall_isUpperTriangular_of_commute F hc
  exact ⟨b, hb false, hb true⟩

end Module.End
