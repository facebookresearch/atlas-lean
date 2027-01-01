/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Simplices of maximum volume on a set of points

Let `V` be a set of points of `ℝᴺ` and `v₀, …, v_N` points of `V` that span a simplex of maximum
nonzero volume among the simplices with vertices in `V`. Volumes are measured by the determinant
of the homogenized points `(1, v_i)` (`homMat`), which equals the determinant of the edge vectors
`v_k - v₀` (`edgeMat`, `det_homMat_eq_det_edgeMat`).

## Main results

* `exists_bary_of_mem_convexHull`: every point of the convex hull of `V` has barycentric
  coordinates in `[-1, 1]` with respect to `v₀, …, v_N`.
* `exists_edge_coords_of_mem_convexHull`: every point of the convex hull of `V` is `v₀ + E u` with
  `|u_k| ≤ 1`, `E` the matrix of the edge vectors.
* `mem_convexHull_of_edge_coords`: `v₀ + E u` lies in the simplex when `u ≥ 0` and `∑ u_k ≤ 1`.
* `interior_convexHull_eq_empty`: if every simplex with vertices in `V` has volume zero, the
  convex hull of `V` has empty interior.
-/

@[expose] public section

namespace MathlibExt.Analysis.Convex.MaximumVolumeSimplex

open Matrix

variable {N : ℕ}

/-- **Homogenized point.** For $x \in \mathbb{R}^N$, the vector $(1, x) \in \mathbb{R}^{N+1}$. -/
def homVec (x : Fin N → ℝ) : Fin (N + 1) → ℝ := Fin.cons 1 x

/-- **Matrix of homogenized points.** For $v_0, \dots, v_N \in \mathbb{R}^N$, the square matrix of
size $N + 1$ whose column $c$ is $(1, v_c)$. -/
def homMat (v : Fin (N + 1) → Fin N → ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun r c => homVec (v c) r

/-! ### Barycentric coordinates -/

-- The quotients of Cramer's rule for the barycentric coordinates of `x` with respect to `v`. They
-- are these coordinates when `homMat v` has nonzero determinant (`sum_bary`, `sum_bary_smul`).
private noncomputable def bary (v : Fin (N + 1) → Fin N → ℝ) (x : Fin N → ℝ) : Fin (N + 1) → ℝ :=
  (homMat v).det⁻¹ • cramer (homMat v) (homVec x)

private theorem homMat_mulVec_bary (v : Fin (N + 1) → Fin N → ℝ) (hne : (homMat v).det ≠ 0)
    (x : Fin N → ℝ) : homMat v *ᵥ bary v x = homVec x := by
  rw [bary, mulVec_smul, mulVec_cramer, smul_smul, inv_mul_cancel₀ hne, one_smul]

private theorem sum_bary (v : Fin (N + 1) → Fin N → ℝ) (hne : (homMat v).det ≠ 0) (x : Fin N → ℝ) :
    ∑ i, bary v x i = 1 := by
  have h := congrFun (homMat_mulVec_bary v hne x) 0
  simpa [homMat, homVec, mulVec, dotProduct] using h

private theorem sum_bary_smul (v : Fin (N + 1) → Fin N → ℝ) (hne : (homMat v).det ≠ 0)
    (x : Fin N → ℝ) : ∑ i, bary v x i • v i = x := by
  funext k
  have h := congrFun (homMat_mulVec_bary v hne x) k.succ
  simp only [homMat, homVec, mulVec, dotProduct, of_apply, Fin.cons_succ] at h
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem homMat_update (v : Fin (N + 1) → Fin N → ℝ) (i : Fin (N + 1)) (x : Fin N → ℝ) :
    homMat (Function.update v i x) = (homMat v).updateCol i (homVec x) := by
  ext r c
  by_cases h : c = i
  · subst h
    simp [homMat]
  · simp [homMat, h]

private theorem bary_apply (v : Fin (N + 1) → Fin N → ℝ) (x : Fin N → ℝ) (i : Fin (N + 1)) :
    bary v x i = (homMat v).det⁻¹ * (homMat (Function.update v i x)).det := by
  rw [bary, Pi.smul_apply, smul_eq_mul, cramer_apply, homMat_update]

private theorem bary_combo (v : Fin (N + 1) → Fin N → ℝ) (x y : Fin N → ℝ) {a b : ℝ}
    (hab : a + b = 1) : bary v (a • x + b • y) = a • bary v x + b • bary v y := by
  have h : homVec (a • x + b • y) = a • homVec x + b • homVec y := by
    funext r
    refine Fin.cases ?_ (fun k => ?_) r
    · simp [homVec, hab]
    · simp [homVec]
  simp only [bary, h, map_add, map_smul]
  rw [smul_add, smul_comm _ a, smul_comm _ b]

/-- **Barycentric bound for a simplex of maximum volume.** Let $V \subseteq \mathbb{R}^N$ and let
$v_0, \dots, v_N \in V$ be such that the determinant of the matrix with columns $(1, v_i)$ is
nonzero and has maximum absolute value among all choices of $N + 1$ points of $V$. Then every point
$x$ of the convex hull of $V$ is $x = \sum_i \lambda_i v_i$ for real numbers $\lambda_i$ with
$\sum_i \lambda_i = 1$ and $|\lambda_i| \le 1$ for every $i$. -/
theorem exists_bary_of_mem_convexHull {V : Set (Fin N → ℝ)} {v : Fin (N + 1) → Fin N → ℝ}
    (hv : ∀ i, v i ∈ V)
    (hmax : ∀ w : Fin (N + 1) → Fin N → ℝ, (∀ i, w i ∈ V) → |(homMat w).det| ≤ |(homMat v).det|)
    (hne : (homMat v).det ≠ 0) {x : Fin N → ℝ} (hx : x ∈ convexHull ℝ V) :
    ∃ l : Fin (N + 1) → ℝ, ∑ i, l i = 1 ∧ x = ∑ i, l i • v i ∧ ∀ i, |l i| ≤ 1 := by
  let S : Set (Fin N → ℝ) := {y | ∀ i, |bary v y i| ≤ 1}
  have hVS : V ⊆ S := by
    intro y hy i
    have hw : ∀ k, Function.update v i y k ∈ V := by
      intro k
      by_cases h : k = i
      · subst h
        simpa using hy
      · simpa [h] using hv k
    rw [bary_apply, abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr hne), mul_one]
    exact hmax _ hw
  have hconv : Convex ℝ S := by
    intro y hy z hz a b ha hb hab i
    rw [bary_combo v y z hab, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul]
    calc |a * bary v y i + b * bary v z i| ≤ |a * bary v y i| + |b * bary v z i| :=
          abs_add_le _ _
      _ = a * |bary v y i| + b * |bary v z i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := by
          gcongr
          · exact hy i
          · exact hz i
      _ = 1 := by rw [mul_one, mul_one, hab]
  exact ⟨bary v x, sum_bary v hne x, (sum_bary_smul v hne x).symm, convexHull_min hVS hconv hx⟩

/-! ### The edge matrix -/

/-- **Edge matrix.** For $v_0, \dots, v_N \in \mathbb{R}^N$, the $N \times N$ matrix whose columns
are the vectors $v_k - v_0$, $1 \le k \le N$. -/
def edgeMat (v : Fin (N + 1) → Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun r k => v k.succ r - v 0 r

/-- **The homogenized determinant is the determinant of the edges.** For points $v_0, \dots, v_N$ of
$\mathbb{R}^N$, the determinant of the matrix with columns $(1, v_i)$ equals the determinant of the
matrix with columns $v_k - v_0$, $1 \le k \le N$. -/
theorem det_homMat_eq_det_edgeMat (v : Fin (N + 1) → Fin N → ℝ) :
    (homMat v).det = (edgeMat v).det := by
  let B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
    Matrix.of fun c r => homMat v r c - if c = 0 then 0 else homMat v r 0
  have h : (homMat v)ᵀ.det = B.det :=
    Matrix.det_eq_of_forall_row_eq_smul_add_const (fun c => if c = 0 then 0 else 1) 0 (by simp)
      fun c r => by by_cases hc : c = 0 <;> simp [B, hc]
  have h0 : ∀ k : Fin N, B k.succ 0 = 0 := fun k => by
    simp [B, homMat, homVec, Fin.succ_ne_zero]
  have h00 : B 0 0 = 1 := by simp [B, homMat, homVec]
  rw [← Matrix.det_transpose, h, Matrix.det_succ_column_zero, Fin.sum_univ_succ, h00]
  simp only [h0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero,
    one_mul]
  rw [← Matrix.det_transpose (edgeMat v)]
  congr 1

private theorem edgeMat_mulVec (v : Fin (N + 1) → Fin N → ℝ) (u : Fin N → ℝ) :
    edgeMat v *ᵥ u = ∑ k : Fin N, u k • (v k.succ - v 0) := by
  funext r
  simp [edgeMat, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

/-- **Edge coordinates on the hull.** Let $V \subseteq \mathbb{R}^N$ and let $v_0, \dots, v_N \in V$
be such that the determinant of the matrix with columns $(1, v_i)$ is nonzero and has maximum
absolute value among all choices of $N + 1$ points of $V$. Then every point $x$ of the convex hull
of $V$ is $x = v_0 + E u$, where $E$ is the $N \times N$ matrix with columns $v_k - v_0$,
$1 \le k \le N$, for a vector $u$ with $|u_k| \le 1$ for every $k$. -/
theorem exists_edge_coords_of_mem_convexHull {V : Set (Fin N → ℝ)} {v : Fin (N + 1) → Fin N → ℝ}
    (hv : ∀ i, v i ∈ V)
    (hmax : ∀ w : Fin (N + 1) → Fin N → ℝ, (∀ i, w i ∈ V) → |(homMat w).det| ≤ |(homMat v).det|)
    (hne : (homMat v).det ≠ 0) {x : Fin N → ℝ} (hx : x ∈ convexHull ℝ V) :
    ∃ u : Fin N → ℝ, x = v 0 + edgeMat v *ᵥ u ∧ ∀ k, |u k| ≤ 1 := by
  obtain ⟨l, hl1, hlx, hlb⟩ := exists_bary_of_mem_convexHull hv hmax hne hx
  refine ⟨fun k => l k.succ, ?_, fun k => hlb k.succ⟩
  rw [edgeMat_mulVec, hlx, Fin.sum_univ_succ]
  have h0 : l 0 = 1 - ∑ k : Fin N, l k.succ := by
    rw [Fin.sum_univ_succ] at hl1
    linarith
  rw [h0]
  simp only [smul_sub, Finset.sum_sub_distrib, sub_smul, one_smul, Finset.sum_smul]
  abel

/-- **The simplex in edge coordinates.** For points $v_0, \dots, v_N$ of $\mathbb{R}^N$ and a vector
$u \in \mathbb{R}^N$ with $u_k \ge 0$ for every $k$ and $\sum_k u_k \le 1$, the point $v_0 + E u$,
where $E$ is the $N \times N$ matrix with columns $v_k - v_0$, $1 \le k \le N$, lies in the convex
hull of $v_0, \dots, v_N$. -/
theorem mem_convexHull_of_edge_coords (v : Fin (N + 1) → Fin N → ℝ) {u : Fin N → ℝ}
    (hu : ∀ k, 0 ≤ u k) (hsum : ∑ k, u k ≤ 1) :
    v 0 + edgeMat v *ᵥ u ∈ convexHull ℝ (Set.range v) := by
  let l : Fin (N + 1) → ℝ := Fin.cons (1 - ∑ k, u k) u
  have hl0 : ∀ i, 0 ≤ l i := by
    intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [l]
      linarith
    · simpa [l] using hu k
  have hl1 : ∑ i, l i = 1 := by simp [l, Fin.sum_univ_succ]
  have hx : v 0 + edgeMat v *ᵥ u = ∑ i, l i • v i := by
    rw [edgeMat_mulVec, Fin.sum_univ_succ]
    simp only [l, Fin.cons_zero, Fin.cons_succ, smul_sub, Finset.sum_sub_distrib, sub_smul,
      one_smul, Finset.sum_smul]
    abel
  rw [hx]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => hl0 i) hl1
    (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)

/-! ### Degenerate sets -/

/-- **A set without simplices of positive volume has a hull with empty interior.** For a set
$V \subseteq \mathbb{R}^N$, if the determinant of the matrix with columns $(1, w_i)$ is zero for all
$w_0, \dots, w_N \in V$, then the convex hull of $V$ has empty interior. -/
theorem interior_convexHull_eq_empty {V : Set (Fin N → ℝ)}
    (h0 : ∀ w : Fin (N + 1) → Fin N → ℝ, (∀ i, w i ∈ V) → (homMat w).det = 0) :
    interior (convexHull ℝ V) = ∅ := by
  by_contra hne
  rw [← ne_eq, ← Set.nonempty_iff_ne_empty,
    interior_convexHull_nonempty_iff_affineSpan_eq_top] at hne
  obtain ⟨t, htV, hts, hti⟩ := exists_affineIndependent ℝ (Fin N → ℝ) V
  rw [hne] at hts
  have : Finite t := (finiteDimensional_iff_finite ℝ hti).mp inferInstance
  have := Fintype.ofFinite t
  have hcard : Fintype.card t = N + 1 := by
    have h := hti.affineSpan_eq_top_iff_card_eq_finrank_add_one.mp (by simpa using hts)
    simpa using h
  let e : Fin (N + 1) ≃ t := (Fintype.equivFinOfCardEq hcard).symm
  let w : Fin (N + 1) → Fin N → ℝ := fun i => (e i : Fin N → ℝ)
  have hli := (affineIndependent_iff_linearIndependent_vsub ℝ w 0).mp
    (hti.comp_embedding e.toEmbedding)
  have hcol : LinearIndependent ℝ (edgeMat w).col :=
    hli.comp (fun k : Fin N => (⟨k.succ, Fin.succ_ne_zero k⟩ : {x : Fin (N + 1) // x ≠ 0}))
      fun a b hab => Fin.succ_injective N (congrArg Subtype.val hab)
  have hdet := h0 w fun i => htV (e i).2
  rw [det_homMat_eq_det_edgeMat] at hdet
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_col_iff_isUnit.mp hcol)).ne_zero hdet

end MathlibExt.Analysis.Convex.MaximumVolumeSimplex
