/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Adjacency differences for equal walk matrices of corank two

A rank-deficient Krylov list is spanned by the iterates before its last column. Consequently
the difference of the adjacency matrices annihilates the common walk space. When the latter
has codimension two, its annihilator leaves room for at most two independent columns of the
difference. A nonzero off-diagonal entry supplies both of them. Vanishing three-by-three
minors then determine the entire difference from those two columns.
-/

open Matrix Finset

namespace SimpleGraph

/- **All-ones walk matrix of a labelled finite graph.**

If $A$ is the adjacency matrix and $e$ the vector of ones, column $k$ is $A^ke$ for
$0\le k<n$. The row indices are the given vertex labels, not isomorphism classes.

Source: C. Zhu and Q. Yue, *A Characterization of Walk-Matrix Equivalence at Corank Two via
Reciprocal WQH Switching*, [arXiv:2609.36895v2, pp. 1–2](https://arxiv.org/pdf/2609.36895v2).
-/
namespace CorankTwoWalk

private abbrev Vec (n : ℕ) := Fin n → ℝ
private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
private noncomputable def wvec {n : ℕ} (A : Mat n) (k : ℕ) : Vec n :=
  (A ^ k) *ᵥ (fun _ ↦ 1)
private noncomputable def K {n : ℕ} (A : Mat n) : Mat n := fun i j ↦ wvec A j.val i
private def Signed (x : ℝ) : Prop := x = 0 ∨ x = 1 ∨ x = -1

/- If the last iterate is outside the preceding span, the whole prefix is independent. -/
private theorem independent_prefix_of_last_notMem_span {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] (v : ℕ → V) (f : V →ₗ[F] V)
    (hf : ∀ i, f (v i) = v (i + 1)) (k : ℕ)
    (hk : v k ∉ Submodule.span F (Set.range (fun i : Fin k ↦ v i.val))) :
    LinearIndependent F (fun i : Fin (k + 1) ↦ v i.val) := by
  induction k with
  | zero => exact linearIndependent_finSucc'.2 ⟨linearIndependent_empty_type, hk⟩
  | succ k ih =>
    apply linearIndependent_finSucc'.2
    refine ⟨ih ?_, hk⟩
    intro h
    apply hk
    rw [← hf k]
    -- Applying `f` shifts each generator into the next prefix.
    let S := Submodule.span F (Set.range (fun i : Fin (k + 1) ↦ v i.val))
    have hle : Submodule.span F (Set.range (fun i : Fin k ↦ v i.val)) ≤ S.comap f := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change f (v i.val) ∈ S
      rw [hf]
      exact Submodule.subset_span ⟨i.succ, rfl⟩
    exact hle h

/- In a rank-deficient Krylov matrix the first `n - 1` columns span every column. -/
private theorem col_in_prefix {n : ℕ} (A : Mat n) (hr : (K A).rank < n) (j : Fin n) :
    wvec A j.val ∈ Submodule.span ℝ (Set.range (fun i : Fin (n - 1) ↦ wvec A i.val)) := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ k =>
    change wvec A j.val ∈ Submodule.span ℝ (Set.range (fun i : Fin k ↦ wvec A i.val))
    by_cases hj : j.val < k
    · exact Submodule.subset_span ⟨⟨j.val, hj⟩, rfl⟩
    have hjk : j.val = k := by omega
    rw [hjk]
    by_contra h
    have hi := independent_prefix_of_last_notMem_span (wvec A) A.mulVecLin
      (fun i ↦ by simp only [Matrix.mulVecLin_apply, wvec, Matrix.mulVec_mulVec, pow_succ']) k h
    have hcol : LinearIndependent ℝ (K A).transpose.row := hi
    have hfull : (K A).rank = k + 1 := by simpa using hcol.rank_matrix
    omega

/- If two walk matrices agree and their prefix spans all columns, the difference of the
underlying matrices annihilates the common walk matrix. -/
private theorem annihilate_walk {n : ℕ} (A B : Mat n) (hW : K A = K B)
    (hp : ∀ j : Fin n, wvec A j.val ∈
      Submodule.span ℝ (Set.range (fun i : Fin (n - 1) ↦ wvec A i.val))) :
    (A - B) * K A = 0 := by
  have common (k : ℕ) (hk : k < n) : wvec A k = wvec B k := by
    funext i
    exact congrArg (fun M : Mat n ↦ M i ⟨k, hk⟩) hW
  have step (M : Mat n) (k : ℕ) : M *ᵥ wvec M k = wvec M (k + 1) := by
    rw [wvec, wvec, mulVec_mulVec, pow_succ']
  have hspan : Submodule.span ℝ (Set.range (fun i : Fin (n - 1) ↦ wvec A i.val)) ≤
      LinearMap.ker (A - B).mulVecLin := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change (A - B) *ᵥ wvec A i.val = 0
    rw [sub_mulVec, sub_eq_zero, step, common (i.val + 1) (by omega),
      common i.val (by omega), step]
  ext i j
  have hj : (A - B) *ᵥ wvec A j.val = 0 := hspan (hp j)
  exact congrFun hj i

section

variable {n : ℕ}

private theorem range_le_ker_of_mul_eq_zero {A B : Mat n} (h : A * B = 0) :
    LinearMap.range B.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
  apply LinearMap.range_le_ker_iff.mpr
  rw [← Matrix.mulVecLin_mul, h, Matrix.mulVecLin_zero]

private theorem rank_add_kernel_dim (A : Mat n) :
    A.rank + Module.finrank ℝ (LinearMap.ker A.mulVecLin) = n := by
  simpa only [Matrix.rank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
    A.mulVecLin.finrank_range_add_finrank_ker

/- The image of a symmetric annihilator lies in the left kernel of the walk matrix. -/
private theorem range_le_walk_kernel (D W : Mat n) (hD : D.IsSymm) (hmul : D * W = 0) :
    LinearMap.range D.mulVecLin ≤ LinearMap.ker Wᵀ.mulVecLin := by
  apply range_le_ker_of_mul_eq_zero
  simpa only [Matrix.transpose_mul, hD.eq, Matrix.transpose_zero] using
    congrArg Matrix.transpose hmul

/- The left kernel has dimension two when the walk matrix has corank two. -/
private theorem kernel_dim (W : Mat n) (hr : W.rank + 2 = n) :
    Module.finrank ℝ (LinearMap.ker Wᵀ.mulVecLin) = 2 := by
  have h := rank_add_kernel_dim Wᵀ
  rw [Matrix.rank_transpose] at h
  omega

/- A symmetric annihilator of a walk matrix of corank two has rank at most two. -/
private theorem difference_rank_le (D W : Mat n) (hD : D.IsSymm) (hmul : D * W = 0)
    (hr : W.rank + 2 = n) : D.rank ≤ 2 := by
  calc
    D.rank ≤ Module.finrank ℝ (LinearMap.ker Wᵀ.mulVecLin) :=
      Submodule.finrank_mono (range_le_walk_kernel D W hD hmul)
    _ = 2 := kernel_dim W hr

/- If the difference has rank at least two, its image fills the left kernel. -/
private theorem range_eq_walk_kernel (D W : Mat n) (hD : D.IsSymm) (hmul : D * W = 0)
    (hr : W.rank + 2 = n) (h₂ : 2 ≤ D.rank) :
    LinearMap.range D.mulVecLin = LinearMap.ker Wᵀ.mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_le (range_le_walk_kernel D W hD hmul)
  rwa [kernel_dim W hr]

/- The columns of the walk matrix span the kernel of an annihilator of rank at least two. -/
private theorem kernel_eq_walk_range (D W : Mat n) (hmul : D * W = 0) (hr : W.rank + 2 = n)
    (h₂ : 2 ≤ D.rank) : LinearMap.ker D.mulVecLin = LinearMap.range W.mulVecLin := by
  symm
  apply Submodule.eq_of_le_of_finrank_le (range_le_ker_of_mul_eq_zero hmul)
  change Module.finrank ℝ (LinearMap.ker D.mulVecLin) ≤ W.rank
  have h := rank_add_kernel_dim D
  omega

end

/- A nonzero entry gives a nonsingular two-by-two principal submatrix. -/
private theorem two_le_rank {n : ℕ} (D : Mat n) (hsym : D.IsSymm) (h0 : ∀ i, D i i = 0)
    (r s : Fin n) (e : D r s ≠ 0) : 2 ≤ D.rank := by
  let P := D.submatrix ![r, s] ![r, s]
  have hp : P.det ≠ 0 := by
    rw [det_fin_two]
    change D r r * D s s - D r s * D s r ≠ 0
    simp [h0, hsym.apply r s, e]
  calc
    2 = P.rank := (rank_of_det_ne_zero hp).symm
    _ ≤ D.rank := rank_submatrix_le D _ _

/- At rank at most two, a nonzero pivot determines every entry from its two rows and columns. -/
private theorem pivot_identity {n : ℕ} (D : Mat n) (hsym : D.IsSymm) (h0 : ∀ i, D i i = 0)
    (hr : D.rank ≤ 2) (r s : Fin n) (e : D r s ≠ 0) (i j : Fin n) :
    D r s * D i j = D i r * D s j + D i s * D r j := by
  let M := D.submatrix ![r, s, i] ![r, s, j]
  have hdet : M.det = 0 := by
    by_contra h
    have hle : M.rank ≤ 2 := (rank_submatrix_le D _ _).trans hr
    rw [rank_of_det_ne_zero h, Fintype.card_fin] at hle
    omega
  rw [det_fin_three] at hdet
  dsimp only [M, submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hdet
  simp [h0, hsym.apply r s] at hdet
  apply mul_left_cancel₀ e
  linear_combination -hdet

/- The scaled pivot column and its partner are independent: at row `r` only the first
is nonzero, and the second has a nonzero entry at row `s`. -/
private theorem signed_pivot_linearIndependent {n : ℕ} (D : Mat n) (hsym : D.IsSymm)
    (hz : ∀ i, D i i = 0) (r s : Fin n) (hp : D r s ≠ 0) :
    LinearIndependent ℝ ![D r s • D.col s, D.col r] := by
  apply linearIndependent_fin2.mpr
  change D.col r ≠ 0 ∧ ∀ a : ℝ, a • D.col r ≠ D r s • D.col s
  constructor
  · intro hv
    exact hp ((hsym.apply r s).symm.trans (congrFun hv s))
  · intro a ha
    have hr := congrFun ha r
    change a * D r r = D r s * D r s at hr
    rw [hz r, mul_zero] at hr
    exact (mul_ne_zero hp hp) hr.symm

/- A signed matrix satisfying the pivot identity splits into the two outer products of
its explicit pivot vectors, which are nonzero, signed, and disjointly supported. -/
private theorem signed_pivot {n : ℕ} (D : Mat n) (hsym : D.IsSymm) (hz : ∀ i, D i i = 0)
    (hsg : ∀ i j, Signed (D i j)) (r s : Fin n) (hp : D r s ≠ 0)
    (h : ∀ i j, D r s * D i j = D i r * D s j + D i s * D r j) :
    let u := D r s • D.col s
    let v := D.col r
    u ≠ 0 ∧ v ≠ 0 ∧ Disjoint (Function.support u) (Function.support v) ∧
      (∀ i, Signed (u i) ∧ Signed (v i)) ∧
      D = Matrix.vecMulVec u v + Matrix.vecMulVec v u := by
  have hli := signed_pivot_linearIndependent D hsym hz r s hp
  have hsign : D r s = 1 ∨ D r s = -1 := (hsg r s).resolve_left hp
  have hsq : D r s * D r s = 1 := by
    rcases hsign with ep | ep <;> norm_num [ep]
  refine ⟨hli.ne_zero 0, hli.ne_zero 1, Set.disjoint_left.mpr ?_, ?_, ?_⟩
  · intro i hu hv
    change D r s * D i s ≠ 0 at hu
    change D i r ≠ 0 at hv
    have hi := h i i
    rw [hz i, mul_zero, hsym.apply i s, hsym.apply i r, mul_comm (D i s) (D i r)] at hi
    have hzero : D i r * D i s = 0 := by linarith only [hi]
    exact hu (by rw [((mul_eq_zero.mp hzero).resolve_left hv), mul_zero])
  · intro i
    refine ⟨?_, hsg i r⟩
    change Signed (D r s * D i s)
    rcases hsign with ep | ep <;> rcases hsg i s with ei | ei | ei <;> norm_num [Signed, ep, ei]
  · ext i j
    change D i j = D r s * D i s * D j r + D i r * (D r s * D j s)
    calc
      D i j = D r s * (D r s * D i j) := by rw [← mul_assoc, hsq, one_mul]
      _ = _ := by rw [h i j, hsym.apply j s, hsym.apply j r]; ring

/- Two nonzero vectors with disjoint supports form a basis of a two-dimensional kernel
containing the range of their symmetrized outer product. -/
private theorem pair_basis {n : ℕ} (D W : Mat n) (u v : Vec n) (hu : u ≠ 0) (hv : v ≠ 0)
    (hd : Disjoint (Function.support u) (Function.support v))
    (hD : D = vecMulVec u v + vecMulVec v u)
    (hsub : LinearMap.range D.mulVecLin ≤ LinearMap.ker Wᵀ.mulVecLin)
    (hdim : Module.finrank ℝ (LinearMap.ker Wᵀ.mulVecLin) = 2) :
    LinearIndependent ℝ ![u, v] ∧
      Submodule.span ℝ ({u, v} : Set (Vec n)) = LinearMap.ker Wᵀ.mulVecLin := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    simpa only [Ne, funext_iff, Pi.zero_apply, not_forall] using hu
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    simpa only [Ne, funext_iff, Pi.zero_apply, not_forall] using hv
  have hvi : v i = 0 := by_contra fun h ↦ Set.disjoint_left.mp hd hi h
  have huj : u j = 0 := by_contra fun h ↦ Set.disjoint_left.mp hd h hj
  have hli : LinearIndependent ℝ ![u, v] := by
    refine linearIndependent_fin2.mpr ⟨hv, ?_⟩
    intro a ha
    change a • v = u at ha
    exact hi (by simpa [hvi] using (congrFun ha i).symm)
  have hcol (k : Fin n) : v k • u + u k • v ∈ LinearMap.ker Wᵀ.mulVecLin := by
    apply hsub
    refine ⟨Pi.single k 1, ?_⟩
    rw [mulVecLin_apply, mulVec_single_one, hD]
    ext l
    simp [vecMulVec_apply, mul_comm]
  have huK : u ∈ LinearMap.ker Wᵀ.mulVecLin :=
    ((LinearMap.ker Wᵀ.mulVecLin).smul_mem_iff hj).mp (by simpa [huj] using hcol j)
  have hvK : v ∈ LinearMap.ker Wᵀ.mulVecLin :=
    ((LinearMap.ker Wᵀ.mulVecLin).smul_mem_iff hi).mp (by simpa [hvi] using hcol i)
  refine ⟨hli, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨huK, hvK⟩
  · rw [hdim, ← range_cons_cons_empty u v ![], finrank_span_eq_card hli]
    rfl

private theorem difference_data {n : ℕ} (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (hne : G ≠ H) :
    let D := G.adjMatrix ℝ - H.adjMatrix ℝ
    D.IsSymm ∧ (∀ i, D i i = 0) ∧ (∀ i j, Signed (D i j)) ∧ D ≠ 0 := by
  dsimp only
  refine ⟨G.isSymm_adjMatrix.sub H.isSymm_adjMatrix, ?_, ?_, ?_⟩
  · intro i
    simp [SimpleGraph.adjMatrix_apply]
  · intro i j
    by_cases hg : G.Adj i j <;> by_cases hh : H.Adj i j <;>
      simp [Signed, SimpleGraph.adjMatrix_apply, hg, hh]
  · intro hzero
    apply hne
    ext i j
    have e := congrFun (congrFun (sub_eq_zero.mp hzero) i) j
    by_cases hg : G.Adj i j <;> by_cases hh : H.Adj i j <;>
      simp_all [SimpleGraph.adjMatrix_apply]

private theorem exists_pivot {n : ℕ} (D : Mat n) (hne : D ≠ 0) :
    ∃ i j, D i j ≠ 0 := by
  by_contra! h
  exact hne (Matrix.ext fun i j ↦ h i j)

/-- **Signed outer-product factorization of a hollow ternary matrix of rank two.**

Let $D$ be a real symmetric matrix of rank two, with zero diagonal and entries in
$\{0,1,-1\}$. Then $D=uv^T+vu^T$ for two nonzero vectors with disjoint supports and entries
in the same three-element set. This statement does not assume $D$ comes from graphs.

Source: C. Zhu and Q. Yue, *A Characterization of Walk-Matrix Equivalence at Corank Two via
Reciprocal WQH Switching*, [arXiv:2609.36895v2](https://arxiv.org/pdf/2609.36895v2#page=5),
Lemma 3.2, pp. 5–6.
-/
public theorem _root_.Matrix.hollow_rank_two_signed_factorization {n : ℕ}
    (D : Matrix (Fin n) (Fin n) ℝ) (hsym : D.IsSymm) (hr : D.rank = 2)
    (hz : ∀ i, D i i = 0) (hs : ∀ i j, D i j = 0 ∨ D i j = 1 ∨ D i j = -1) :
    ∃ u v : Fin n → ℝ, u ≠ 0 ∧ v ≠ 0 ∧ Disjoint (Function.support u) (Function.support v) ∧
      (∀ i, (u i = 0 ∨ u i = 1 ∨ u i = -1) ∧ (v i = 0 ∨ v i = 1 ∨ v i = -1)) ∧
      D = vecMulVec u v + vecMulVec v u := by
  have hn : D ≠ 0 := by rintro rfl; simp at hr
  obtain ⟨r, s, hp⟩ := exists_pivot D hn
  exact ⟨_, _, signed_pivot D hsym hz hs r s hp (pivot_identity D hsym hz hr.le r s hp)⟩

/-- **Two signed vectors determine an adjacency difference at walk corank two.**

If distinct labelled simple graphs $G,H$ share their all-ones walk matrix $W$ of corank two,
the adjacency difference $D=A_G-A_H$ has rank two. Its kernel is the column space of $W$
and its image is the kernel of $W^T$. There is a basis $u,v$ of this last space consisting
of disjointly supported nonzero $\{0,1,-1\}$-vectors such that $D=uv^T+vu^T$.

Source: C. Zhu and Q. Yue, *A Characterization of Walk-Matrix Equivalence at Corank Two via
Reciprocal WQH Switching*, [arXiv:2609.36895v2](https://arxiv.org/pdf/2609.36895v2),
Theorem 1.1, pp. 2–3 (matrix and basis conclusion), and Lemmas 3.1–3.2, pp. 5–6. The
switching equivalence is not asserted here. -/
public theorem adjacency_difference {n : ℕ} (G H : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hne : G ≠ H)
    (hW : (Matrix.of fun i (j : Fin n) ↦ ((G.adjMatrix ℝ ^ j.val) *ᵥ (fun _ ↦ 1)) i) =
      (Matrix.of fun i (j : Fin n) ↦ ((H.adjMatrix ℝ ^ j.val) *ᵥ (fun _ ↦ 1)) i))
    (hr : (Matrix.of fun i (j : Fin n) ↦ ((G.adjMatrix ℝ ^ j.val) *ᵥ (fun _ ↦ 1)) i).rank + 2 = n) :
    let W := (Matrix.of fun i (j : Fin n) ↦ ((G.adjMatrix ℝ ^ j.val) *ᵥ (fun _ ↦ 1)) i)
    let D := G.adjMatrix ℝ - H.adjMatrix ℝ
    D.rank = 2 ∧ LinearMap.ker D.mulVecLin = LinearMap.range W.mulVecLin ∧
      LinearMap.range D.mulVecLin = LinearMap.ker Wᵀ.mulVecLin ∧
      ∃ u v : Fin n → ℝ, u ≠ 0 ∧ v ≠ 0 ∧ Disjoint (Function.support u) (Function.support v) ∧
        (∀ i, (u i = 0 ∨ u i = 1 ∨ u i = -1) ∧ (v i = 0 ∨ v i = 1 ∨ v i = -1)) ∧
        D = vecMulVec u v + vecMulVec v u ∧ LinearIndependent ℝ ![u, v] ∧
        Submodule.span ℝ ({u, v} : Set (Fin n → ℝ)) = LinearMap.ker Wᵀ.mulVecLin := by
  let D := G.adjMatrix ℝ - H.adjMatrix ℝ
  let W := K (G.adjMatrix ℝ)
  obtain ⟨hsym, hz, hs, hn⟩ := difference_data G H hne
  have hlt : (K (G.adjMatrix ℝ)).rank < n := by
    change (K (G.adjMatrix ℝ)).rank + 2 = n at hr
    omega
  have hkill : D * W = 0 := annihilate_walk (G.adjMatrix ℝ) (H.adjMatrix ℝ) hW
    (col_in_prefix _ hlt)
  obtain ⟨r, s, hp⟩ := exists_pivot D hn
  have hlo := two_le_rank D hsym hz r s hp
  have htwo := le_antisymm (difference_rank_le D W hsym hkill hr) hlo
  have him := range_eq_walk_kernel D W hsym hkill hr hlo
  refine ⟨htwo, kernel_eq_walk_range D W hkill hr hlo, him, ?_⟩
  obtain ⟨u, v, hu, hv, hd, hsg, he⟩ := D.hollow_rank_two_signed_factorization hsym htwo hz hs
  obtain ⟨hli, hspan⟩ := pair_basis D W u v hu hv hd he him.le (kernel_dim W hr)
  exact ⟨u, v, hu, hv, hd, hsg, he, hli, hspan⟩

end CorankTwoWalk

end SimpleGraph
