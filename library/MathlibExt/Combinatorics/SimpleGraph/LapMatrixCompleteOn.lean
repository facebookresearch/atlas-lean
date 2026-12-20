/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Tactic.Module

/-!
# Laplacians of complete graphs on vertex subsets

For a finite set `S` of vertices, `SimpleGraph.completeOn S` is the complete graph on `S`, the
other vertices being isolated. Its Laplacian is `L(K_S) = |S| I_S - J_S`, where `I_S` is the
diagonal matrix with `1` at the vertices of `S` and `J_S` is the matrix with `1` at the pairs of
vertices of `S` (`SimpleGraph.lapMatrix_completeOn_apply`). These Laplacians multiply like
scalars on nested sets and annihilate each other on disjoint sets: `L(K_S) L(K_T) = L(K_T) L(K_S)
= |T| L(K_S)` when `S ⊆ T` (`SimpleGraph.lapMatrix_completeOn_mul_of_subset`), and
`L(K_S) L(K_T) = 0` when `S` and `T` are disjoint
(`SimpleGraph.lapMatrix_completeOn_mul_of_disjoint`).

A square matrix whose rows sum to zero is determined by its off-diagonal entries
(`Matrix.eq_of_offDiag_of_mulVec_one`); this identifies sums of graph Laplacians from their
off-diagonal entries.
-/

@[expose] public section

open Finset Matrix

namespace Matrix

variable {V R : Type*} [Fintype V] [Ring R]

/-- **A matrix with zero row sums is determined by its off-diagonal entries.** Let $A$ and $B$ be
square matrices with entries in a ring, every row of each summing to $0$. If their off-diagonal
entries agree, $A_{xy} = B_{xy}$ for all $x \ne y$, then $A = B$.

Source: derived here. -/
theorem eq_of_offDiag_of_mulVec_one {A B : Matrix V V R} (hA : A *ᵥ 1 = 0) (hB : B *ᵥ 1 = 0)
    (h : ∀ x y, x ≠ y → A x y = B x y) : A = B := by
  classical
  ext x y
  by_cases hxy : x = y
  · subst hxy
    have hA' := congrFun hA x
    have hB' := congrFun hB x
    simp only [mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply] at hA' hB'
    rw [← Finset.add_sum_erase _ _ (mem_univ x)] at hA' hB'
    have hs : ∑ y ∈ univ.erase x, A x y = ∑ y ∈ univ.erase x, B x y :=
      Finset.sum_congr rfl fun y hy => h x y (Finset.ne_of_mem_erase hy).symm
    rw [hs] at hA'
    exact add_right_cancel (hA'.trans hB'.symm)
  · exact h x y hxy

end Matrix

namespace SimpleGraph

variable {V : Type*}

/-- **The complete graph on a set of vertices.** For a finite set $S$ of vertices of $V$, the
complete graph on $S$ is the graph on $V$ in which two distinct vertices are adjacent exactly when
both lie in $S$; the vertices outside $S$ are isolated.

Source: introduced here. -/
def completeOn (S : Finset V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ x ∈ S ∧ y ∈ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

@[simp]
theorem completeOn_adj {S : Finset V} {x y : V} :
    (completeOn S).Adj x y ↔ x ≠ y ∧ x ∈ S ∧ y ∈ S :=
  Iff.rfl

variable [DecidableEq V]

instance (S : Finset V) : DecidableRel (completeOn S).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ x ∈ S ∧ y ∈ S))

variable [Fintype V] {R : Type*} [CommRing R]

-- The indicator vector of `S`.
private def ind (S : Finset V) : V → R := fun x => if x ∈ S then 1 else 0

omit [Fintype V] in
private theorem ind_mul_ind_of_subset {S T : Finset V} (h : S ⊆ T) :
    ind (R := R) S * ind T = ind S := by
  funext x
  by_cases hx : x ∈ S
  · simp [ind, hx, h hx]
  · simp [ind, hx]

omit [Fintype V] in
private theorem ind_mul_ind_of_disjoint {S T : Finset V} (h : Disjoint S T) :
    ind (R := R) S * ind T = 0 := by
  funext x
  by_cases hx : x ∈ S
  · simp [ind, hx, Finset.disjoint_left.1 h hx]
  · simp [ind, hx]

private theorem ind_dotProduct_ind (S T : Finset V) :
    ind (R := R) S ⬝ᵥ ind T = ((S ∩ T).card : R) := by
  have h : ∀ z, ind (R := R) S z * ind T z = if z ∈ S ∩ T then 1 else 0 := fun z => by
    by_cases hz : z ∈ S <;> by_cases hz' : z ∈ T <;> simp [ind, hz, hz']
  simp only [dotProduct, h]
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

private theorem diagonal_mul_vecMulVec' (d u v : V → R) :
    diagonal d * vecMulVec u v = vecMulVec (d * u) v := by
  rw [mul_vecMulVec]
  congr 1
  funext x
  simp [mulVec_diagonal]

private theorem vecMulVec_mul_diagonal' (u v d : V → R) :
    vecMulVec u v * diagonal d = vecMulVec u (v * d) := by
  rw [vecMulVec_mul]
  congr 1
  funext x
  simp [vecMul_diagonal]

-- `L(K_S) = |S| I_S - J_S`.
private theorem lapMatrix_completeOn_eq (S : Finset V) :
    (completeOn S).lapMatrix R = (S.card : R) • diagonal (ind S) - vecMulVec (ind S) (ind S) := by
  refine eq_of_offDiag_of_mulVec_one (lapMatrix_mulVec_one_eq_zero R (completeOn S)) ?_
    fun x y hxy => ?_
  · have h1 : ind (R := R) S ⬝ᵥ (1 : V → R) = (S.card : R) := by
      rw [dotProduct_one]
      simp [ind]
    ext x
    simp only [sub_mulVec, smul_mulVec, vecMulVec_mulVec, h1, Pi.zero_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    simp [mulVec_diagonal, ind]
  · by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;>
      simp [lapMatrix, degMatrix, adjMatrix_apply, vecMulVec_apply, ind, hx, hy, hxy]

-- The entries of the Laplacian of the complete graph on `S`.
theorem lapMatrix_completeOn_apply (S : Finset V) (x y : V) :
    (completeOn S).lapMatrix R x y =
      (if x = y ∧ x ∈ S then (S.card : R) else 0) - if x ∈ S ∧ y ∈ S then 1 else 0 := by
  rw [lapMatrix_completeOn_eq]
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> by_cases hxy : x = y <;>
    simp [vecMulVec_apply, ind, hx, hy, hxy]

/-- **Products of Laplacians of nested complete graphs.** For finite sets of vertices
$S \subseteq T$, the Laplacians of the complete graphs on $S$ and on $T$ satisfy
$L(K_S) L(K_T) = L(K_T) L(K_S) = |T| L(K_S)$.

Source: derived here. -/
theorem lapMatrix_completeOn_mul_of_subset {S T : Finset V} (h : S ⊆ T) :
    (completeOn S).lapMatrix R * (completeOn T).lapMatrix R =
        (T.card : R) • (completeOn S).lapMatrix R ∧
      (completeOn T).lapMatrix R * (completeOn S).lapMatrix R =
        (T.card : R) • (completeOn S).lapMatrix R := by
  have hST : S ∩ T = S := Finset.inter_eq_left.2 h
  have hdiag : diagonal (ind (R := R) S) * diagonal (ind T) = diagonal (ind S) := by
    rw [diagonal_mul_diagonal']
    exact congrArg diagonal (ind_mul_ind_of_subset h)
  have h1 : (completeOn S).lapMatrix R * (completeOn T).lapMatrix R =
      (T.card : R) • (completeOn S).lapMatrix R := by
    simp only [lapMatrix_completeOn_eq, sub_mul, mul_sub, vecMulVec_mul_vecMulVec,
      smul_mul_assoc, mul_smul_comm, diagonal_mul_vecMulVec', vecMulVec_mul_diagonal', hdiag,
      ind_dotProduct_ind, hST, ind_mul_ind_of_subset h, vecMulVec_smul]
    module
  refine ⟨h1, ?_⟩
  have h2 := congrArg transpose h1
  rwa [transpose_mul, (isSymm_lapMatrix R (completeOn S)).eq,
    (isSymm_lapMatrix R (completeOn T)).eq, transpose_smul,
    (isSymm_lapMatrix R (completeOn S)).eq] at h2

/-- **Products of Laplacians of disjoint complete graphs vanish.** For disjoint finite sets of
vertices $S$ and $T$, the Laplacians of the complete graphs on $S$ and on $T$ satisfy
$L(K_S) L(K_T) = 0$.

Source: derived here. -/
theorem lapMatrix_completeOn_mul_of_disjoint {S T : Finset V} (h : Disjoint S T) :
    (completeOn S).lapMatrix R * (completeOn T).lapMatrix R = 0 := by
  have hST : S ∩ T = ∅ := Finset.disjoint_iff_inter_eq_empty.1 h
  have hdiag : diagonal (ind (R := R) S) * diagonal (ind T) = 0 := by
    rw [diagonal_mul_diagonal']
    exact (congrArg diagonal (ind_mul_ind_of_disjoint h)).trans diagonal_zero
  simp only [lapMatrix_completeOn_eq, sub_mul, mul_sub, vecMulVec_mul_vecMulVec, smul_mul_assoc,
    mul_smul_comm, diagonal_mul_vecMulVec', vecMulVec_mul_diagonal', hdiag, ind_dotProduct_ind,
    hST, ind_mul_ind_of_disjoint h, Finset.card_empty, Nat.cast_zero, zero_smul]
  ext x y
  simp

end SimpleGraph
