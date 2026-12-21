/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Rank
import MathlibExt.Analysis.InnerProductSpace.SingularValuePerturbation
import MathlibExt.Combinatorics.Graph.MaxFlowMinCut
import Mathlib.Tactic.Linarith

/-!
# Doubly stochastic bounds for squared entry magnitudes

The largest singular value bounds each squared row and column norm. Filling the deficits in
these margins gives the upper stochastic bound. For the lower bound, every rectangle has enough
squared-entry mass relative to the least singular value. Max-flow min-cut then gives a doubly
stochastic matrix below the normalized entrywise squares.
-/

open Matrix Finset

namespace StochasticSingular

private lemma complete_upper {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hM : ∀ i j, 0 ≤ M i j) (hr : ∀ i, ∑ j, M i j ≤ c) (hs : ∀ j, ∑ i, M i j ≤ c) :
    ∃ Q ∈ doublyStochastic ℝ (Fin n), ∀ i j, M i j ≤ c * Q i j := by
  let r (i : Fin n) := c - ∑ j, M i j
  let s (j : Fin n) := c - ∑ i, M i j
  have r0 (i) : 0 ≤ r i := sub_nonneg.mpr (hr i)
  have s0 (j) : 0 ≤ s j := sub_nonneg.mpr (hs j)
  let d := ∑ i, r i
  have hd : d = ∑ j, s j := by simp only [d, r, s, sum_sub_distrib]; rw [sum_comm]
  have d0 : 0 ≤ d := sum_nonneg fun i _ ↦ r0 i
  let F : Matrix (Fin n) (Fin n) ℝ := of fun i j ↦ M i j + r i * s j / d
  have hh (i j) : M i j ≤ F i j :=
    le_add_of_nonneg_right (div_nonneg (mul_nonneg (r0 i) (s0 j)) d0)
  have hsum : (∀ i, ∑ j, F i j = c) ∧ ∀ j, ∑ i, F i j = c := by
    have rd (i) : r i * d / d = r i := by
      by_cases h : d = 0
      · have hi := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ r0 i)).mp h i (mem_univ i)
        simp [hi]
      · exact mul_div_cancel_right₀ _ h
    have sd (j) : d * s j / d = s j := by
      by_cases h : d = 0
      · have hj := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ s0 j)).mp (hd.symm.trans h) j (mem_univ j)
        simp [hj]
      · rw [mul_comm, mul_div_cancel_right₀ _ h]
    constructor
    · intro i
      simp only [F, of_apply, sum_add_distrib, ← sum_div, ← mul_sum, ← hd, rd]
      simp [r]
    · intro j
      simp only [F, of_apply, sum_add_distrib, ← sum_div, ← sum_mul]
      change (∑ i, M i j) + d * s j / d = c
      rw [sd]; simp [s]
  obtain ⟨Q, hQ, eqQ⟩ := (exists_mem_doublyStochastic_eq_smul_iff (M := F) hc).mpr
    ⟨fun i j ↦ (hM i j).trans (hh i j), hsum⟩
  exact ⟨Q, hQ, fun i j ↦ (hh i j).trans_eq (congrFun (congrFun eqQ i) j)⟩

open MathlibExt.Analysis.InnerProductSpace.SingularValuePerturbation

/- The squared Euclidean norm of each row and each column is at most the square of the
largest singular value. -/
private theorem marginal_bounds {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (∀ i, ∑ j, ‖A i j‖ ^ 2 ≤ (A.toEuclideanLin.singularValues 0) ^ 2) ∧
      ∀ j, ∑ i, ‖A i j‖ ^ 2 ≤ (A.toEuclideanLin.singularValues 0) ^ 2 := by
  rw [← opNorm_eq_singularValues_zero]
  have col (M : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
      ∑ i, ‖M i j‖ ^ 2 ≤ ‖M.toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
    have h := M.toEuclideanLin.toContinuousLinearMap.le_opNorm (PiLp.single 2 j (1 : ℂ))
    rw [PiLp.norm_single, norm_one, mul_one] at h
    change ‖WithLp.toLp 2 (M.mulVec (Pi.single j 1))‖ ≤ _ at h
    rw [M.mulVec_single_one] at h
    have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (M.col j))] at hs
    exact hs
  refine ⟨fun i ↦ ?_, col A⟩
  simpa only [Matrix.conjTranspose_apply, norm_star, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_toContinuousLinearMap, LinearIsometryEquiv.norm_map] using
    col A.conjTranspose i

open scoped InnerProductSpace

/- The least singular value bounds how much `A` can shrink a vector. -/
private theorem least_bound {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) :
    (A.toEuclideanLin.singularValues (n - 1)) ^ 2 * ‖x‖ ^ 2 ≤ ‖A.toEuclideanLin x‖ ^ 2 := by
  let T := A.toEuclideanLin
  have hT := T.isSymmetric_adjoint_comp_self
  have hd : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n := finrank_euclideanSpace_fin
  let k : Fin n := ⟨n - 1, by omega⟩
  let b := hT.eigenvectorBasis hd
  let μ := hT.eigenvalues hd
  have hdiag (i : Fin n) : ⟪b i, (T.adjoint ∘ₗ T) x⟫_ℂ = RCLike.ofReal (μ i) * ⟪b i, x⟫_ℂ := by
    simpa only [b, μ, OrthonormalBasis.repr_apply_apply] using
      hT.eigenvectorBasis_apply_self_apply hd x i
  change T.singularValues k ^ 2 * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2
  rw [T.sq_singularValues_fin hd k]
  calc
    μ k * ‖x‖ ^ 2 = ∑ i, μ k * ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
      rw [← Finset.mul_sum, b.sum_sq_norm_inner_right]
    _ ≤ ∑ i, μ i * ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
        (hT.eigenvalues_antitone hd ?_) (sq_nonneg _)
      exact Nat.le_sub_one_of_lt i.isLt
    _ = RCLike.re ⟪x, (T.adjoint ∘ₗ T) x⟫_ℂ := by
      rw [← b.sum_inner_mul_inner x, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hdiag, mul_left_comm, RCLike.re_ofReal_mul, ← inner_conj_symm x (b i),
        RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    _ = ‖T x‖ ^ 2 := by rw [LinearMap.comp_apply, T.adjoint_inner_right, inner_self_eq_norm_sq]

/- If `A` expands squared norms by at least `s ^ 2`, then the squared Frobenius error of
approximating `A` by `B` is at least `s ^ 2` times the dimension of the kernel of `B`. -/
private theorem defect_energy {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (s : ℝ)
    (hlo : ∀ x : EuclideanSpace ℂ (Fin n), s ^ 2 * ‖x‖ ^ 2 ≤ ‖A.toEuclideanLin x‖ ^ 2) :
    s ^ 2 * ((n : ℝ) - (B.rank : ℝ)) ≤ ∑ i, ∑ j, ‖A i j - B i j‖ ^ 2 := by
  classical
  let K := LinearMap.ker B.toEuclideanLin
  let d := Module.finrank ℂ K
  let b := stdOrthonormalBasis ℂ K
  let v : Fin d → EuclideanSpace ℂ (Fin n) := fun k => b k
  have hv : Orthonormal ℂ v := b.orthonormal.comp_linearIsometry K.subtypeₗᵢ
  have hr : B.rank = Module.finrank ℂ (LinearMap.range B.toEuclideanLin) :=
    B.rank_eq_finrank_range_toLin (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
  have hdim : B.rank + d = n := by
    rw [hr]
    exact B.toEuclideanLin.finrank_range_add_finrank_ker.trans finrank_euclideanSpace_fin
  have hdimR : (B.rank : ℝ) + (d : ℝ) = n := by exact_mod_cast hdim
  let D := A - B
  have hlower (k : Fin d) : s ^ 2 ≤ ‖D.toEuclideanLin (v k)‖ ^ 2 := by
    have hk : B.toEuclideanLin (v k) = 0 := (b k).property
    simpa [D, map_sub, LinearMap.sub_apply, hk, hv.norm_eq_one] using hlo (v k)
  -- Apply Bessel's inequality to the conjugate of each row of the error matrix.
  have hrow (i : Fin n) : ∑ k, ‖D.toEuclideanLin (v k) i‖ ^ 2 ≤ ∑ j, ‖D i j‖ ^ 2 := by
    let r : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (star (D i))
    have hcoord (k : Fin d) : inner ℂ r (v k) = D.toEuclideanLin (v k) i := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      change (v k).ofLp ⬝ᵥ star (star (D i)) = D i ⬝ᵥ (v k).ofLp
      rw [star_star, dotProduct_comm]
    calc
      ∑ k, ‖D.toEuclideanLin (v k) i‖ ^ 2 = ∑ k, ‖inner ℂ (v k) r‖ ^ 2 := by
        simp_rw [← hcoord, norm_inner_symm (𝕜 := ℂ) r]
      _ ≤ ‖r‖ ^ 2 := hv.sum_inner_products_le r
      _ = ∑ j, ‖D i j‖ ^ 2 := by simp [EuclideanSpace.norm_sq_eq, r]
  calc
    s ^ 2 * ((n : ℝ) - (B.rank : ℝ)) = ∑ _k : Fin d, s ^ 2 := by
      simp [← hdimR, mul_comm]
    _ ≤ ∑ k, ‖D.toEuclideanLin (v k)‖ ^ 2 := Finset.sum_le_sum fun k _ => hlower k
    _ = ∑ i, ∑ k, ‖D.toEuclideanLin (v k) i‖ ^ 2 := by
      simp_rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_comm
    _ ≤ ∑ i, ∑ j, ‖A i j - B i j‖ ^ 2 := Finset.sum_le_sum fun i _ => hrow i

/- Deleting a rectangle bounds its energy from below in terms of the signed excess
of its row and column counts over the matrix size. -/
private theorem rectangle_cut {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (s : ℝ)
    (hdef : ∀ B : Matrix (Fin n) (Fin n) ℂ,
      s ^ 2 * ((n : ℝ) - (B.rank : ℝ)) ≤ ∑ i, ∑ j, ‖A i j - B i j‖ ^ 2)
    (I J : Finset (Fin n)) :
    s ^ 2 * ((I.card : ℝ) + J.card - n) ≤ ∑ i ∈ I, ∑ j ∈ J, ‖A i j‖ ^ 2 := by
  classical
  let D (K : Finset (Fin n)) := Matrix.diagonal fun i => if i ∈ K then (1 : ℂ) else 0
  have hD (K : Finset (Fin n)) : (D K).rank = K.card := by
    simp [D, Matrix.rank_diagonal]
  let R := D Iᶜ * A
  let C := D I * A * D Jᶜ
  let B := R + C
  have hrank : B.rank ≤ Iᶜ.card + Jᶜ.card := calc
    B.rank ≤ R.rank + C.rank := by
      dsimp only [B]
      rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
      exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
        (Submodule.finrank_add_le_finrank_add_finrank _ _)
    _ ≤ (D Iᶜ).rank + (D Jᶜ).rank :=
      Nat.add_le_add (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
    _ = _ := by rw [hD, hD]
  have hI : I.card ≤ n := by simpa using Finset.card_le_univ I
  have hJ : J.card ≤ n := by simpa using Finset.card_le_univ J
  simp only [Finset.card_compl, Fintype.card_fin] at hrank
  have hreal : (B.rank : ℝ) ≤ ((n : ℝ) - I.card) + (n - J.card) := by
    exact_mod_cast hrank
  have hentry (i j : Fin n) :
      ‖A i j - B i j‖ ^ 2 = if i ∈ I then (if j ∈ J then ‖A i j‖ ^ 2 else 0) else 0 := by
    by_cases hi : i ∈ I <;> by_cases hj : j ∈ J <;>
      simp [B, R, C, D, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, hi, hj]
  calc
    s ^ 2 * ((I.card : ℝ) + J.card - n) ≤ s ^ 2 * ((n : ℝ) - B.rank) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg s)
    _ ≤ _ := hdef B
    _ = _ := by simp [hentry]

open Finset MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted

private abbrev Vertex (n : ℕ) := Option (Fin n) ⊕ Option (Fin n)

private abbrev source {n : ℕ} : Vertex n := .inl none
private abbrev sink {n : ℕ} : Vertex n := .inr none
private abbrev row {n : ℕ} (i : Fin n) : Vertex n := .inl (some i)
private abbrev col {n : ℕ} (j : Fin n) : Vertex n := .inr (some j)

/- Arc weights on the three consecutive layers, and zero elsewhere. -/
private def arcs {n : ℕ} (a : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    Vertex n → Vertex n → ℝ
  | .inl none, .inl (some i) => a i
  | .inl (some i), .inr (some j) => P i j
  | .inr (some j), .inr none => b j
  | _, _ => 0

private abbrev capacity {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :=
  arcs (fun _ => 1) C (fun _ => 1)

private lemma sum_vertices {n : ℕ} (f : Vertex n → ℝ) :
    ∑ v, f v = (f source + ∑ i, f (row i)) + (f sink + ∑ j, f (col j)) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_option, source, row, sink, col]

private lemma sum_vertices_on {n : ℕ} (S : Finset (Vertex n)) (f : Vertex n → ℝ) :
    ∑ v ∈ S, f v = ((if source ∈ S then f source else 0) +
      ∑ i with row i ∈ S, f (row i)) + ((if sink ∈ S then f sink else 0) +
      ∑ j with col j ∈ S, f (col j)) := by
  classical
  simpa only [← sum_filter, filter_mem_eq_inter, univ_inter] using
    sum_vertices (fun v => if v ∈ S then f v else 0)

private lemma cut_lower_bound {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (hcut : ∀ I J : Finset (Fin n), (I.card : ℝ) + J.card - n ≤ ∑ i ∈ I, ∑ j ∈ J, C i j)
    (S : Finset (Vertex n)) (hS : IsSTCut source sink S) :
    (n : ℝ) ≤ cutCapacity (capacity C) S := by
  classical
  let I := univ.filter fun i : Fin n => row i ∈ S
  let J := univ.filter fun j : Fin n => col j ∉ S
  have hcapacity : cutCapacity (capacity C) S =
      ((univ.filter fun i : Fin n => row i ∉ S).card : ℝ) +
        (∑ i ∈ I, ∑ j ∈ J, C i j) + ((univ.filter fun j : Fin n => col j ∈ S).card : ℝ) := by
    simp only [cutCapacity, sum_vertices_on, mem_sdiff, mem_univ, true_and, hS.1, hS.2,
      ite_true, ite_false, not_true_eq_false, not_false_eq_true]
    simp [capacity, arcs, row, col, I, J]
  have hcards (v : Fin n → Vertex n) :
      ((univ.filter fun i => v i ∈ S).card : ℝ) + (univ.filter fun i => v i ∉ S).card = n := by
    exact_mod_cast (by simpa using univ.card_filter_add_card_filter_not (fun i => v i ∈ S) :
      (univ.filter fun i => v i ∈ S).card + (univ.filter fun i => v i ∉ S).card = n)
  rw [hcapacity]
  linarith only [hcards row, hcards col, hcut I J]

/- Unit-capacity arcs all saturate if their total flow reaches their number. -/
private lemma saturated {n : ℕ} (a : Fin n → ℝ) (hle : ∀ i, a i ≤ 1)
    (htotal : (n : ℝ) ≤ ∑ i, a i) (i : Fin n) : a i = 1 := by
  have hle' : ∀ i ∈ univ, a i ≤ (1 : ℝ) := fun i _ => hle i
  apply (sum_eq_sum_iff_of_le hle').mp _ i (mem_univ i)
  exact le_antisymm (sum_le_sum hle') (by simpa using htotal)

/- A nonnegative capacity matrix dominates a doubly stochastic matrix if each rectangle
has capacity at least the sum of its two side cardinalities minus the matrix dimension. -/
private theorem flow_domination {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (hC : ∀ i j, 0 ≤ C i j)
    (hcut : ∀ I J : Finset (Fin n), (I.card : ℝ) + J.card - n ≤ ∑ i ∈ I, ∑ j ∈ J, C i j) :
    ∃ P ∈ doublyStochastic ℝ (Fin n), ∀ i j, P i j ≤ C i j := by
  classical
  have hcap : ∀ u v, 0 ≤ capacity C u v := by
    rintro ((⟨⟩ | i) | (⟨⟩ | j)) ((⟨⟩ | k) | (⟨⟩ | l)) <;>
      first | exact le_rfl | exact zero_le_one | apply hC
  obtain ⟨f, hf, _, _, S, hS, heq⟩ :=
    max_flow_min_cut (capacity C) hcap source sink (by simp [source, sink])
  let a := fun i => f source (row i)
  let P : Matrix (Fin n) (Fin n) ℝ := fun i j => f (row i) (col j)
  let b := fun j => f (col j) sink
  have hform : f = arcs a P b := by
    funext u v
    rcases u with ((⟨⟩ | i) | (⟨⟩ | j)) <;> rcases v with ((⟨⟩ | k) | (⟨⟩ | l)) <;>
      first | rfl | exact le_antisymm (hf.2.1 _ _) (hf.1 _ _)
  have hcons := hf.2.2
  rw [hform] at hcons
  have ha (i) : a i = ∑ j, P i j := by
    simpa [sum_vertices, arcs, row, col, source, sink] using
      hcons (row i) (by simp [row, source]) (by simp [row, sink])
  have hb (j) : ∑ i, P i j = b j := by
    simpa [sum_vertices, arcs, row, col, source, sink] using
      hcons (col j) (by simp [col, source]) (by simp [col, sink])
  have hatotal : (n : ℝ) ≤ ∑ i, a i := by
    have h := (cut_lower_bound C hcut S hS).trans_eq heq.symm
    rw [hform] at h
    simpa [flowValue, sum_vertices, arcs, row, col, source, sink] using h
  have hbtotal : (n : ℝ) ≤ ∑ j, b j := by
    calc
      (n : ℝ) ≤ ∑ i, a i := hatotal
      _ = ∑ i, ∑ j, P i j := sum_congr rfl fun i _ => ha i
      _ = ∑ j, ∑ i, P i j := sum_comm
      _ = ∑ j, b j := sum_congr rfl fun j _ => hb j
  refine ⟨P, mem_doublyStochastic_iff_sum.mpr ⟨fun i j => hf.1 (row i) (col j), ?_, ?_⟩,
    fun i j => hf.2.1 (row i) (col j)⟩
  · exact fun i => (ha i).symm.trans (saturated a (fun k => hf.2.1 source (row k)) hatotal i)
  · exact fun j => (hb j).trans (saturated b (fun k => hf.2.1 (col k) sink) hbtotal j)

private lemma lower_from_cuts {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : ℝ)
    (hcut : ∀ I J : Finset (Fin n), b ^ 2 * ((I.card : ℝ) + J.card - n) ≤
      ∑ i ∈ I, ∑ j ∈ J, ‖A i j‖ ^ 2) :
    ∃ P ∈ doublyStochastic ℝ (Fin n), ∀ i j, b ^ 2 * P i j ≤ ‖A i j‖ ^ 2 := by
  by_cases hb : b = 0
  · exact ⟨1, (doublyStochastic ℝ (Fin n)).one_mem, fun i j ↦ by simp [hb]⟩
  have hp : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  let C : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ ‖A i j‖ ^ 2 / b ^ 2
  have hc (i j) : 0 ≤ C i j := div_nonneg (sq_nonneg _) hp.le
  have hnorm (I J : Finset (Fin n)) : (I.card : ℝ) + J.card - n ≤ ∑ i ∈ I, ∑ j ∈ J, C i j := by
    simp only [C, Matrix.of_apply, ← Finset.sum_div]
    exact (le_div_iff₀ hp).mpr (by simpa only [mul_comm (b ^ 2)] using hcut I J)
  obtain ⟨P, hP, hPC⟩ := flow_domination C hc hnorm
  refine ⟨P, hP, fun i j ↦ ?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ hp).mp (hPC i j)

end StochasticSingular

open StochasticSingular in
/-- **Doubly stochastic bounds for the squared entry magnitudes of a complex matrix.**
Let $A$ be a complex square matrix of positive order with least and greatest singular values
$\sigma_{\min}$ and $\sigma_{\max}$. There are doubly stochastic matrices $P,Q$ such that
$\sigma_{\min}^2 P_{ij}\le |A_{ij}|^2\le \sigma_{\max}^2 Q_{ij}$ for every entry.

Source: recalled in R. Bhatia and T. Jain, *On symplectic eigenvalues of positive definite
matrices*, J. Math. Phys. 56 (2015), no. 11, 112201 (https://doi.org/10.1063/1.4935852), read in
[arXiv:1803.04647v1, Eq. (48), p. 17](https://arxiv.org/pdf/1803.04647v1#page=17), attributing
the bound to Elsner and Friedland.

Source: L. Elsner and S. Friedland, *Singular values, doubly stochastic matrices, and
applications*, Linear Algebra Appl. 220 (1995), 161–169, Main Theorem, p. 162, proved in §1
through rectangle estimates (Lemma 1.1), the completion of row and column deficits
(Lemma 1.2) and Cruse's criterion for doubly superstochastic matrices (not read; unverified). -/
public theorem Matrix.exists_doublyStochastic_singularValues_entry_bounds
    {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ P ∈ doublyStochastic ℝ (Fin n), ∃ Q ∈ doublyStochastic ℝ (Fin n), ∀ i j,
      (A.toEuclideanLin.singularValues (n - 1)) ^ 2 * P i j ≤ ‖A i j‖ ^ 2 ∧
      ‖A i j‖ ^ 2 ≤ (A.toEuclideanLin.singularValues 0) ^ 2 * Q i j := by
  let b := A.toEuclideanLin.singularValues (n - 1)
  obtain ⟨P, hP, hlow⟩ := lower_from_cuts A b fun I J ↦
    rectangle_cut A b (fun B ↦ defect_energy A B b (least_bound hn A)) I J
  obtain ⟨hr, hc⟩ := marginal_bounds A
  obtain ⟨Q, hQ, hupp⟩ := complete_upper (Matrix.of fun i j ↦ ‖A i j‖ ^ 2)
    ((A.toEuclideanLin.singularValues 0) ^ 2) (sq_nonneg _) (fun i j ↦ by simp)
    (by simpa only [Matrix.of_apply] using hr) (by simpa only [Matrix.of_apply] using hc)
  exact ⟨P, hP, Q, hQ, fun i j ↦ ⟨hlow i j, hupp i j⟩⟩
