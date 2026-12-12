/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases

/-!
# Reconstruction from a vertex subset's walk matrix

The spans of successive Krylov prefixes grow by one dimension until they stabilize. Thus
at rank at least $n-1$ the two adjacency matrices agree on a space of codimension at most
one. Their difference is symmetric and has zero diagonal. Any nonzero off-diagonal entry
would give a nonsingular two-by-two principal minor, contradicting the rank bound.
-/

open Matrix SimpleGraph Submodule

namespace SimpleGraph

/-- **Walk matrix counting walks from each vertex to a prescribed vertex set.**

Let $S$ be a subset of the vertices of a labeled simple graph with adjacency matrix $A$.
The columns, indexed from zero, are $A^j\mathbf{1}_S$ for $0\le j<n$. Row $i$ of column $j$
counts walks of length $j$ that start at $i$ and end in $S$.

Source: F. Liu and J. Siemons, *Unlocking the walk matrix of a graph*, Journal of Algebraic
Combinatorics 55 (2022), no. 3, 663–690, [DOI](https://doi.org/10.1007/s10801-021-01065-3),
read in [arXiv:1911.00062v3, p. 1](https://arxiv.org/pdf/1911.00062v3). -/
@[expose] public noncomputable def subsetWalkMatrix {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S : Finset (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ (((G.adjMatrix ℝ) ^ j.val) *ᵥ (fun v ↦ if v ∈ S then 1 else 0)) i

namespace WalkReconstruction

private noncomputable def kry {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (x : Fin n → K) (l : ℕ) : Matrix (Fin n) (Fin l) K := fun i j ↦ ((A ^ j.val) *ᵥ x) i
private noncomputable def mask {n : ℕ} (S : Finset (Fin n)) : Fin n → ℝ :=
  fun i ↦ if i ∈ S then 1 else 0

section

variable {K : Type*} [Field K] {n : ℕ}

private lemma le_prefix_rank_of_le_succ_rank (A : Matrix (Fin n) (Fin n) K) (x : Fin n → K)
    (l : ℕ) (h : l ≤ (kry A x (l + 1)).rank) : l ≤ (kry A x l).rank := by
  let v (j : ℕ) := (A ^ j) *ᵥ x
  let V (m : ℕ) := span K (Set.range fun i : Fin m ↦ v i.val)
  have incl (m : ℕ) : V m ≤ V (m + 1) := by
    apply span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨i.castSucc, rfl⟩
  -- After the initial vector, the columns are the images of the preceding prefix under A.
  have step (m : ℕ) : V (m + 1) = K ∙ v 0 ⊔ (V m).map A.mulVecLin := by
    dsimp only [V]
    rw [Fin.range_fin_succ (fun i : Fin (m + 1) ↦ v i.val), span_insert, map_span,
      ← Set.range_comp]
    have htail : Fin.tail (fun i : Fin (m + 1) ↦ v i.val) =
        A.mulVecLin ∘ (fun i : Fin m ↦ v i.val) := by
      funext i
      change (A ^ (i.val + 1)) *ᵥ x = A *ᵥ ((A ^ i.val) *ᵥ x)
      rw [pow_succ', Matrix.mulVec_mulVec]
    simp only [htail, Fin.val_zero]
  -- Equality of two consecutive spans propagates; until then dimension grows at each step.
  have grow (m : ℕ) : m ≤ Module.finrank K (V m) ∨ V m = V (m + 1) := by
    induction m with
    | zero => exact Or.inl (Nat.zero_le _)
    | succ m ih =>
      by_cases he : V m = V (m + 1)
      · exact Or.inr <| (step m).trans <| (congrArg (fun W : Submodule K (Fin n → K) ↦
          K ∙ v 0 ⊔ W.map A.mulVecLin) he).trans (step (m + 1)).symm
      · have hlt := finrank_lt_finrank_of_lt (lt_of_le_of_ne (incl m) he)
        exact Or.inl (Nat.succ_le_of_lt ((ih.resolve_right he).trans_lt hlt))
  rw [rank_eq_finrank_span_cols] at h ⊢
  change l ≤ Module.finrank K (V (l + 1)) at h
  change l ≤ Module.finrank K (V l)
  rcases grow l with hl | he
  · exact hl
  · rwa [he]

/- If the full Krylov matrix has rank at least `n - 1`, its first `n - 1` columns
already have rank `n - 1`. -/
private theorem prefix_rank (A : Matrix (Fin n) (Fin n) K) (x : Fin n → K)
    (h : n - 1 ≤ (kry A x n).rank) : n - 1 ≤ (kry A x (n - 1)).rank := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ m => exact le_prefix_rank_of_le_succ_rank A x m h

end

section

variable {K : Type*} [Field K] {n : ℕ} {A B : Matrix (Fin n) (Fin n) K} {x y : Fin n → K}

/- Each matrix sends a shared Krylov column to the same next column. -/
private theorem difference_mul_kry_eq_zero (h : kry A x n = kry B y n) :
    (A - B) * kry A x (n - 1) = 0 := by
  have col_eq (k : ℕ) (hk : k < n) : (A ^ k) *ᵥ x = (B ^ k) *ᵥ y :=
    congrArg (fun M : Matrix (Fin n) (Fin n) K ↦ M.col ⟨k, hk⟩) h
  rw [Matrix.sub_mul, sub_eq_zero]
  ext i j
  have hj : j.val + 1 < n := by have := j.isLt; omega
  change (A *ᵥ ((A ^ j.val) *ᵥ x)) i = (B *ᵥ ((A ^ j.val) *ᵥ x)) i
  calc
    _ = (B *ᵥ ((B ^ j.val) *ᵥ y)) i := by
      rw [mulVec_mulVec, mulVec_mulVec, ← pow_succ', ← pow_succ', col_eq _ hj]
    _ = _ := by rw [col_eq j.val (by omega)]

/- If the first `n - 1` shared Krylov columns have full column rank, the two matrices
have difference of rank at most one. -/
private theorem difference_rank_le_one (h : kry A x n = kry B y n)
    (hp : n - 1 ≤ (kry A x (n - 1)).rank) : (A - B).rank ≤ 1 := by
  have hs := Matrix.rank_mul_ge (A - B) (kry A x (n - 1))
  rw [difference_mul_kry_eq_zero h, Matrix.rank_zero, zero_add, Fintype.card_fin] at hs
  omega

end

section

variable {n : ℕ} {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {S T : Finset (Fin n)}

/- At any vertex there is a zeroth walk column, and it records the mask at that vertex. -/
private theorem mask_eq_of_walks_eq (h : subsetWalkMatrix G S = subsetWalkMatrix H T) :
    mask S = mask T := by
  funext i
  let j : Fin n := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
  simpa [subsetWalkMatrix, mask, j] using congrArg (fun W : Matrix (Fin n) (Fin n) ℝ ↦ W i j) h

/- A walk matrix determines its marked vertices, even on an empty vertex type. -/
private theorem set_eq_of_walks_eq (h : subsetWalkMatrix G S = subsetWalkMatrix H T) : S = T := by
  ext i
  calc i ∈ S ↔ mask S i = 1 := by simp [mask]
       _ ↔ mask T i = 1 := by rw [mask_eq_of_walks_eq h]
       _ ↔ i ∈ T := by simp [mask]

/- A nonzero entry of a hollow symmetric matrix gives a nonsingular principal `2 × 2` minor. -/
private theorem eq_zero_of_isSymm_of_diag_zero_of_rank_le_one {R V : Type*}
    [CommRing R] [IsDomain R] [Fintype V] {D : Matrix V V R}
    (hs : D.IsSymm) (hd : ∀ i, D i i = 0) (hr : D.rank ≤ 1) : D = 0 := by
  ext i j
  change D i j = 0
  by_contra hij
  let f : Fin 2 → V := ![i, j]
  have hdet : (D.submatrix f f).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    change D i i * D j j - D i j * D j i ≠ 0
    rw [hd i, hd j, hs.apply i j]
    simpa using mul_ne_zero hij hij
  have hle := (D.rank_submatrix_le f f).trans hr
  rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin] at hle
  omega

/- Distinct simple graphs cannot have adjacency matrices differing by rank at most one. -/
private theorem graph_eq_of_adjMatrix_sub_rank_le_one
    (hr : (G.adjMatrix ℝ - H.adjMatrix ℝ).rank ≤ 1) : G = H := by
  have hmat : G.adjMatrix ℝ = H.adjMatrix ℝ := sub_eq_zero.mp <|
    eq_zero_of_isSymm_of_diag_zero_of_rank_le_one (G.isSymm_adjMatrix.sub H.isSymm_adjMatrix)
      (fun i ↦ by simp) hr
  ext i j
  calc G.Adj i j ↔ G.adjMatrix ℝ i j = 1 := by simp
       _ ↔ H.adjMatrix ℝ i j = 1 := by rw [hmat]
       _ ↔ H.Adj i j := by simp

end

/-- **A vertex subset’s walk matrix of rank at least $n-1$ determines the labeled graph.**

Let $G,H$ be simple graphs on the same $n$ labels and let $S,T$ be vertex subsets.
If their subset walk matrices agree entry by entry and this common real matrix has rank
at least $n-1$, then $G=H$ as labeled graphs and $S=T$. Rows are not reordered.

Source: F. Liu and J. Siemons, *Unlocking the walk matrix of a graph*, Journal of Algebraic
Combinatorics 55 (2022), no. 3, 663–690, [DOI](https://doi.org/10.1007/s10801-021-01065-3),
read in [arXiv:1911.00062v3, Theorem 1.2, p. 3](https://arxiv.org/pdf/1911.00062v3#page=3),
for adjacency recovery. Joint recovery of the marked subsets and the empty cases are proved here. -/
public theorem eq_of_subsetWalkMatrix_eq {n : ℕ} {G H : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {S T : Finset (Fin n)}
    (hw : G.subsetWalkMatrix S = H.subsetWalkMatrix T) (hr : n - 1 ≤ (G.subsetWalkMatrix S).rank) :
    G = H ∧ S = T := by
  have hw' : kry (G.adjMatrix ℝ) (mask S) n = kry (H.adjMatrix ℝ) (mask T) n := hw
  have hp := prefix_rank (G.adjMatrix ℝ) (mask S) hr
  exact ⟨graph_eq_of_adjMatrix_sub_rank_le_one (difference_rank_le_one hw' hp),
    set_eq_of_walks_eq hw⟩

/- The four-vertex path with its endpoint labels exchanged. -/
private abbrev p4Relabeled : SimpleGraph (Fin 4) :=
  (pathGraph 4).comap (Equiv.swap (0 : Fin 4) 3).toEmbedding

/- The two labelings disagree about the edge between `0` and `1`. -/
private theorem p4_ne_relabeled : pathGraph 4 ≠ p4Relabeled := by
  intro eq
  have edge : (pathGraph 4).Adj 0 1 := pathGraph_adj.mpr (Or.inl rfl)
  rw [eq] at edge
  change (pathGraph 4).Adj 3 1 at edge
  rcases pathGraph_adj.mp edge with h | h <;> norm_num at h

/- Relabeling by the endpoint transposition gives a graph isomorphism. -/
private def p4RelabelIso : p4Relabeled ≃g pathGraph 4 :=
  SimpleGraph.Iso.comap (Equiv.swap (0 : Fin 4) 3) (pathGraph 4)

/- The common walk counts, with vertices indexing rows and lengths indexing columns. -/
private def p4WalkMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 1, 2, 3; 1, 2, 3, 5; 1, 2, 3, 5; 1, 1, 2, 3]

private theorem p4_kry_of_step (A : Matrix (Fin 4) (Fin 4) ℝ)
    (step : ∀ a b : ℝ, A *ᵥ ![a, b, b, a] = ![b, a + b, a + b, b]) :
    kry A (mask Finset.univ) 4 = p4WalkMatrix := by
  have ones : mask (Finset.univ : Finset (Fin 4)) = ![1, 1, 1, 1] := by
    funext i
    fin_cases i <;> simp [mask]
  ext i j
  change ((A ^ j.val) *ᵥ mask Finset.univ) i = p4WalkMatrix i j
  rw [ones]
  fin_cases j <;> fin_cases i <;>
    norm_num [p4WalkMatrix, pow_succ, ← mulVec_mulVec, step]

/- Walk counts for the standard path labeling. -/
private theorem p4_walks_eq [DecidableRel (pathGraph 4).Adj] :
    subsetWalkMatrix (pathGraph 4) Finset.univ = p4WalkMatrix := by
  apply p4_kry_of_step
  intro a b
  funext i
  fin_cases i <;>
    norm_num [mulVec, dotProduct, Fin.sum_univ_four, pathGraph_adj, add_comm]

/- Walk counts after exchanging the two endpoint labels. -/
private theorem p4_relabeled_walks_eq [DecidableRel p4Relabeled.Adj] :
    subsetWalkMatrix p4Relabeled Finset.univ = p4WalkMatrix := by
  apply p4_kry_of_step
  intro a b
  funext i
  fin_cases i <;>
    norm_num [mulVec, dotProduct, Fin.sum_univ_four, p4Relabeled, Equiv.swap_apply_def,
      pathGraph_adj, add_comm]

/- Only two rows are distinct, and their first two entries form a minor of determinant one. -/
private theorem p4_walkMatrix_rank : p4WalkMatrix.rank = 2 := by
  apply le_antisymm
  · let B : Matrix (Fin 2) (Fin 4) ℝ := !![1, 1, 2, 3; 1, 2, 3, 5]
    let r : Fin 4 → Fin 2 := ![0, 1, 1, 0]
    have h : p4WalkMatrix = B.submatrix r id := by
      ext i j
      fin_cases i <;> rfl
    rw [h]
    exact (B.rank_submatrix_le r id).trans B.rank_le_height
  · let e : Fin 2 → Fin 4 := ![0, 1]
    have hd : (p4WalkMatrix.submatrix e e).det ≠ 0 := by
      norm_num [det_fin_two, p4WalkMatrix, e, submatrix]
    simpa [rank_of_det_ne_zero hd] using p4WalkMatrix.rank_submatrix_le e e

/-- **Two labelings of the four-vertex path have the same walk matrix of rank two.**

Swap the endpoint labels $0$ and $3$ of the path $0$–$1$–$2$–$3$ while fixing its two other
labels. The resulting path has different labeled edges, but exactly the same walk matrix for
the set of all four vertices. Its rank is $2=4-2$. Thus rank $n-2$ is not sufficient to
recover labeled edges; the example does not assert that the graphs are nonisomorphic.

Source: F. Liu and J. Siemons, *Unlocking the walk matrix of a graph*, Journal of Algebraic
Combinatorics 55 (2022), no. 3, 663–690, [DOI](https://doi.org/10.1007/s10801-021-01065-3),
read in [arXiv:1911.00062v3, p. 3](https://arxiv.org/pdf/1911.00062v3#page=3). The authors
state after Theorem 1.2 that corank two can fail to determine the adjacency matrix. The
specified pair of path labelings and its common rank are proved here. -/
public theorem endpoint_swap_collision :
    let P := pathGraph 4
    let H := P.comap (Equiv.swap (0 : Fin 4) 3).toEmbedding
    P ≠ H ∧ Nonempty (H ≃g P) ∧ P.subsetWalkMatrix Finset.univ = H.subsetWalkMatrix Finset.univ ∧
      (P.subsetWalkMatrix Finset.univ).rank = 2 := by
  exact ⟨p4_ne_relabeled, ⟨p4RelabelIso⟩, p4_walks_eq.trans p4_relabeled_walks_eq.symm,
    (congrArg Matrix.rank p4_walks_eq).trans p4_walkMatrix_rank⟩

end WalkReconstruction

end SimpleGraph
