/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.MatrixTree
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Counting spanning trees in complete multipartite graphs

Adding a rank-one matrix to a Laplacian recovers its tree cofactor multiplied by the sums of
both update vectors. For a complete multipartite graph, adding the all-ones matrix leaves a
block on each part, a scalar matrix plus a matrix of ones.
-/

namespace SimpleGraph

open Matrix Finset
open MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]

private lemma rankOne_cofactor (L : Matrix V V R) (r : V) (u v : V → R)
    (rows : ∀ i, ∑ j, L i j = 0) (cols : ∀ j, ∑ i, L i j = 0) :
    (L + vecMulVec u v).det = (∑ i, u i) * (∑ j, v j) *
      (L.submatrix (Subtype.val : {i // i ≠ r} → V) Subtype.val).det := by
  classical
  let A := L + vecMulVec u v
  let B := L.updateRow r v
  let C := B.updateCol r (fun i => ∑ j, B i j)
  -- Sum the rows into row r; its common factor is the sum of the entries of u.
  have row : ∑ i, A i = (∑ i, u i) • v := by
    funext j
    change (∑ i, fun t : V => A i t) j = _
    rw [Finset.sum_apply]; simp [A, vecMulVec_apply, sum_add_distrib, cols, sum_mul]
  have detA := Matrix.det_updateRow_sum A r (fun _ => (1 : R))
  simp only [one_smul, row, det_updateRow_smul] at detA
  -- Adding multiples of the new root row to the other rows has determinant one.
  let f := Function.update u r 0
  let e : V → R := Pi.single r (1 : R)
  have shear : (1 + vecMulVec f e : Matrix V V R).det = 1 := by
    rw [vecMulVec_eq (ι := Unit), det_one_add_replicateCol_mul_replicateRow]
    simp [e, f, dotProduct, Pi.single_apply, ite_mul]
  have elim : (1 + vecMulVec f e) * B = A.updateRow r v := by
    rw [Matrix.add_mul, Matrix.one_mul, vecMulVec_mul]
    have re : e ᵥ* B = v := by simp [e, single_vecMul, B, Matrix.row]
    rw [re]; ext i j; by_cases h : i = r <;> simp [A, B, h, f, vecMulVec_apply]
  have detB : (A.updateRow r v).det = B.det := by rw [← elim, det_mul, shear, one_mul]
  -- Summing the columns into column r leaves only its corner entry, the sum of v.
  have detC : C.det = B.det := by simpa [C] using Matrix.det_updateCol_sum B r (fun _ => (1 : R))
  have form := C.twoBlockTriangular_det (· = r) (by
    rintro i hi _ rfl; simp [C, B, hi, rows])
  let : Subsingleton {i : V // i = r} := ⟨fun x y => Subtype.ext (x.2.trans y.2.symm)⟩
  conv at form =>
    rhs; lhs
    equals C r r =>
      exact @det_eq_elem_of_subsingleton _ _ (Subtype.fintype (fun x : V => x = r)) R _ _
        (C.toBlock (· = r) (· = r)) ⟨r, rfl⟩
  have corner : C r r = ∑ j, v j := by simp [C, B]
  have minor : C.toBlock (fun i => i ≠ r) (fun i => i ≠ r) =
      L.submatrix (Subtype.val : {i // i ≠ r} → V) Subtype.val := by
    ext i j; change C i j = L i j; simp [C, B, i.2, j.2]
  change C.det = C r r * _ at form
  rw [minor, corner] at form
  change A.det = _; rw [← detA, detB, ← detC, form, mul_assoc]

/-- **Spanning trees from a rank-one Laplacian update.** For a finite nonempty simple graph
with Laplacian $L$ and vertex vectors $u,v$ over a commutative ring, the determinant of $L+uv^T$ is
$(\sum_i u_i)(\sum_j v_j)$ times the number of spanning trees. No connectivity or sign
assumption is needed.

Source: S. Klee and M. T. Stamps, *Linear Algebraic Techniques for Spanning Tree Enumeration*,
[Lemma 1, p. 4](https://arxiv.org/pdf/1903.04973v2#page=4), for real vectors. The identity over
an arbitrary commutative ring is proved here. -/
public theorem det_lapMatrix_add_vecMulVec [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V → R) : (G.lapMatrix R + vecMulVec u v).det =
      (∑ i, u i) * (∑ j, v j) * (numSpanningTrees G : R) := by
  obtain ⟨r⟩ := ‹Nonempty V›
  have rows (i : V) : ∑ j, G.lapMatrix R i j = 0 := by
    simpa [mulVec, dotProduct] using congrFun (G.lapMatrix_mulVec_one_eq_zero R) i
  have cols (j : V) : ∑ i, G.lapMatrix R i j = 0 := by
    simpa only [(G.isSymm_lapMatrix R).apply] using rows j
  have mapL : (G.lapMatrix ℤ).map (Int.castRingHom R) = G.lapMatrix R := by
    ext i j; simp only [Matrix.map_apply, lapMatrix, Matrix.sub_apply, map_sub, degMatrix,
      diagonal_apply, adjMatrix_apply]; split_ifs <;> simp
  have cofactor := congrArg (Int.castRingHom R) (kirchhoff_matrix_tree_lapMatrix G r)
  rw [RingHom.map_det_submatrix, mapL] at cofactor
  rw [rankOne_cofactor _ r _ _ rows cols, cofactor]; simp

private lemma det_scalar_add_ones (U : Type*) [Fintype U] [DecidableEq U] [Nonempty U] (a : ℤ) :
    (Matrix.scalar U a + Matrix.of (fun _ _ => (1 : ℤ))).det =
      (a + Fintype.card U) * a ^ (Fintype.card U - 1) := by
  let B := vecMulVec (fun _ : U => (-1 : ℤ)) (fun _ : U => (1 : ℤ))
  have eq : Matrix.scalar U a + Matrix.of (fun _ _ => (1 : ℤ)) = Matrix.scalar U a - B := by
    ext i j; simp [B, vecMulVec_apply]
  rw [eq, ← eval_charpoly]; dsimp only [B]; rw [charpoly_vecMulVec]
  have e : Fintype.card U = Fintype.card U - 1 + 1 := by have := Fintype.card_pos (α := U); omega
  simp only [Int.reduceNeg, zsmul_eq_mul, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_intCast, Int.cast_eq]
  have dot : (fun _ : U => (-1 : ℤ)) ⬝ᵥ (fun _ => 1) = -(Fintype.card U : ℤ) := by
    simp [dotProduct]
  rw [dot]; nth_rw 1 [e]; rw [pow_succ]; ring

omit [DecidableEq V] in
open Classical in
private lemma trees_of_parts {k : ℕ} (b : V → Fin k) (hb : Function.Surjective b) (hk : 0 < k) :
    let G := (⊤ : SimpleGraph (Fin k)).comap b
    let n := Fintype.card V
    let m (i) := Fintype.card {v // b v = i}
    numSpanningTrees G = n ^ (k - 2) * ∏ i, (n - m i) ^ (m i - 1) := by
  classical
  let G := (⊤ : SimpleGraph (Fin k)).comap b
  let n := Fintype.card V
  let m (i) := Fintype.card {v // b v = i}
  change numSpanningTrees G = n ^ (k - 2) * ∏ i, (n - m i) ^ (m i - 1)
  have mi (i) : m i ≤ n := Fintype.card_subtype_le _
  have deg (v : V) : G.degree v = n - m (b v) := by
    rw [← card_neighborSet_eq_degree]
    exact (Fintype.card_congr (Equiv.subtypeEquivRight (fun x => by
      change (b v ≠ b x) ↔ ¬b x = b v; exact ne_comm))).trans (Fintype.card_subtype_compl _)
  let A := G.lapMatrix ℤ + vecMulVec (1 : V → ℤ) 1
  have entry (x y : V) : A x y =
      (if x = y then ((n - m (b x) : ℕ) : ℤ) else 0) + if b x = b y then 1 else 0 := by
    by_cases h : b x = b y <;>
      simp [A, lapMatrix, degMatrix, Matrix.diagonal_apply, adjMatrix_apply, G, comap_adj,
        top_adj, h, deg]
  have blocks : A.BlockTriangular b := by
    intro x y h; rw [entry, ite_eq_right (by rintro rfl; exact lt_irrefl _ h),
      ite_eq_right (ne_of_gt h), zero_add]
  have factor (i : Fin k) : (A.toSquareBlock b i).det =
      (n : ℤ) * ((n - m i : ℕ) : ℤ) ^ (m i - 1) := by
    let U := {v // b v = i}
    obtain ⟨v, hv⟩ := hb i
    have : Nonempty U := ⟨⟨v, hv⟩⟩
    have eq : A.toSquareBlock b i = Matrix.scalar U ((n - m i : ℕ) : ℤ) +
        Matrix.of (fun _ _ => (1 : ℤ)) := by
      ext x y; change A x y = Matrix.diagonal (fun _ : U => ((n - m i : ℕ) : ℤ)) x y + 1
      rw [entry]; simp only [x.2, y.2, ite_true, diagonal_apply]
      by_cases eq : x = y
      · subst y; simp
      · simp [eq, Subtype.val_injective.ne eq]
    rw [eq, det_scalar_add_ones]; change (_ + (m i : ℤ)) * _ = _
    rw [Nat.cast_sub (mi i), sub_add_cancel]
  obtain ⟨v, _⟩ := hb ⟨0, by omega⟩
  have : Nonempty V := ⟨v⟩
  have t := det_lapMatrix_add_vecMulVec G (1 : V → ℤ) 1
  change A.det = _ at t
  rw [blocks.det_fintype, prod_congr rfl (fun i _ => factor i), prod_mul_distrib] at t
  simp only [prod_const, card_univ, Fintype.card_fin, Pi.one_apply, sum_const, nsmul_eq_mul,
    mul_one] at t
  change (n : ℤ) ^ k * _ = (n : ℤ) * n * (numSpanningTrees G : ℤ) at t
  have npos : 0 < n := Fintype.card_pos
  have natEq : n ^ k * (∏ i, (n - m i) ^ (m i - 1)) = n * n * numSpanningTrees G := by
    exact_mod_cast t
  by_cases hk' : 2 ≤ k
  · have poweq : n ^ k = (n * n) * n ^ (k - 2) := by
      rw [← pow_two, ← pow_add]; congr 1; omega
    rw [poweq, Nat.mul_assoc] at natEq
    exact (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos npos npos) natEq).symm
  · obtain rfl : k = 1 := by omega
    have all (i : Fin 1) : m i = n :=
      Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ => Subsingleton.elim _ i)
    simp only [Fintype.prod_unique, all, Nat.sub_self, pow_one, Nat.reduceSub, pow_zero,
      one_mul] at natEq ⊢
    by_cases single : n = 1
    · simpa [single] using natEq.symm
    · have nz : n - 1 ≠ 0 := by omega
      simp only [zero_pow nz, mul_zero] at natEq ⊢
      exact (Nat.mul_eq_zero.mp natEq.symm).resolve_left (Nat.mul_pos npos npos).ne'

/-- **Spanning trees in a complete multipartite graph.** If the $k\ge1$ nonempty parts of a
complete multipartite graph have sizes $n_1,\ldots,n_k$ and $n=\sum_i n_i$, then the number of
spanning trees is $n^{k-2}\prod_{i=1}^k (n-n_i)^{n_i-1}$ for $k\ge2$. With a single part,
the count is one for a single vertex and zero otherwise. The vertices are labelled.

Source: S. Klee and M. T. Stamps, *Linear Algebraic Techniques for Spanning Tree Enumeration*,
[Proposition 3, p. 7](https://arxiv.org/pdf/1903.04973v2#page=7), citing proofs by Austin,
Lewis, and Onodera. The single-part case is not stated in the source and is proved here. -/
public theorem numSpanningTrees_completeMultipartiteGraph {k : ℕ} (hk : 0 < k)
    (U : Fin k → Type*) [∀ i, Fintype (U i)] [∀ i, Nonempty (U i)] :
    let n := ∑ i, Fintype.card (U i)
    numSpanningTrees (completeMultipartiteGraph U) =
      n ^ (k - 2) * ∏ i, (n - Fintype.card (U i)) ^ (Fintype.card (U i) - 1) := by
  classical
  have surj : Function.Surjective (Sigma.fst : (Σ i, U i) → Fin k) :=
    fun i => ⟨⟨i, Classical.choice inferInstance⟩, rfl⟩
  have fiber (i) : Fintype.card {x : Sigma U // x.1 = i} = Fintype.card (U i) := by
    apply Fintype.card_congr
    exact { toFun := fun x => x.2 ▸ x.1.2
            invFun := fun y => ⟨⟨i, y⟩, rfl⟩
            left_inv := by rintro ⟨⟨j, y⟩, rfl⟩; rfl
            right_inv := fun _ => rfl }
  simpa only [fiber, Fintype.card_sigma] using trees_of_parts Sigma.fst surj hk

open Classical in
/-- **Spanning trees in a complete bipartite graph.** The complete bipartite graph on two
nonempty labelled vertex sets of sizes $m$ and $n$ has $m^{n-1}n^{m-1}$ spanning trees.

Source: S. Klee and M. T. Stamps, *Linear Algebraic Techniques for Spanning Tree Enumeration*,
[Proposition 2, p. 6](https://arxiv.org/pdf/1903.04973v2#page=6), citing proofs by Hartsfield
and Werth and by Scoins. -/
public theorem numSpanningTrees_completeBipartiteGraph (U W : Type*)
    [Fintype U] [Fintype W] [Nonempty U] [Nonempty W] :
    numSpanningTrees (completeBipartiteGraph U W) =
      Fintype.card U ^ (Fintype.card W - 1) * Fintype.card W ^ (Fintype.card U - 1) := by
  classical
  let b : U ⊕ W → Fin 2 := Sum.elim (fun _ => 0) (fun _ => 1)
  have G : (⊤ : SimpleGraph (Fin 2)).comap b = completeBipartiteGraph U W := by
    ext x y; cases x <;> cases y <;> simp [b, comap_adj, completeBipartiteGraph]
  have left : Fintype.card {z // b z = 0} = Fintype.card U := by
    rw [Fintype.card_subtype, card_filter, Fintype.sum_sum_type]; simp [b]
  have right : Fintype.card {z // b z = 1} = Fintype.card W := by
    rw [Fintype.card_subtype, card_filter, Fintype.sum_sum_type]; simp [b]
  have surj : Function.Surjective b := by
    intro i; fin_cases i
    · exact ⟨.inl (Classical.choice inferInstance), rfl⟩
    · exact ⟨.inr (Classical.choice inferInstance), rfl⟩
  simpa only [G, Nat.reduceSub, pow_zero, one_mul, Fin.prod_univ_two, left, right,
    Fintype.card_sum, Nat.add_sub_cancel_left, Nat.add_sub_cancel_right,
    mul_comm] using trees_of_parts b surj (by decide)

end SimpleGraph
