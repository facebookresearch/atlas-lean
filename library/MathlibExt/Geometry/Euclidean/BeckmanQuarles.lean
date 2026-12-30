/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Geometry.Euclidean.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Instances.AddCircle.Real

@[expose] public section

open InnerProductSpace

/-- Two vectors in a 1-dimensional orthogonal complement with equal norm
    are equal or negations. -/
private theorem bq_eq_or_eq_neg_of_mem_orthogonal_of_finrank_one
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (K : Submodule ℝ V)
    (hK : Module.finrank ℝ Kᗮ = 1)
    (w w' : V) (hw : w ∈ Kᗮ) (hw' : w' ∈ Kᗮ) (hnorm : ‖w‖ = ‖w'‖) :
    w' = w ∨ w' = -w := by
  by_cases hw0 : w = 0
  · subst hw0
    rw [norm_zero] at hnorm
    have hw'0 : w' = 0 := norm_eq_zero.mp hnorm.symm
    simp [hw'0]
  · have hspan : ℝ ∙ (⟨w, hw⟩ : Kᗮ) = ⊤ :=
      (finrank_eq_one_iff_of_ne_zero (⟨w, hw⟩ : Kᗮ) (by simpa using hw0)).mp hK
    have hmem : (⟨w', hw'⟩ : Kᗮ) ∈ ℝ ∙ (⟨w, hw⟩ : Kᗮ) := by rw [hspan]; trivial
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
    have hweq : w' = a • w := by
      have h := congrArg Subtype.val ha
      simpa using h.symm
    have h2 : ‖w'‖ = |a| * ‖w‖ := by
      conv_lhs => rw [hweq]
      rw [norm_smul, Real.norm_eq_abs]
    have hnorma : |a| * ‖w‖ = ‖w‖ := by rw [← h2]; exact hnorm.symm
    have hne : ‖w‖ ≠ 0 := fun h => hw0 (norm_eq_zero.mp h)
    have hne0 : (0 : ℝ) ≠ ‖w‖ := fun h => hne h.symm
    have hpos : 0 < ‖w‖ := lt_of_le_of_ne' (norm_nonneg w) hne
    have hnorma' : |a| * ‖w‖ = 1 * ‖w‖ := by rw [one_mul]; exact hnorma
    have habs : |a| = 1 := mul_right_cancel₀ (ne_of_gt hpos) hnorma'
    rcases eq_or_eq_neg_of_abs_eq habs with rfl | rfl
    · left; rw [hweq, one_smul]
    · right; rw [hweq, neg_smul, one_smul]

/-- Let the orthogonal complement of `K` be one-dimensional. If `z - g` and `z' - g` lie in that
    complement and have equal norms, then `z = z'` or `dist z z' ^ 2 = 4 * ‖z - g‖ ^ 2`. -/
private theorem bq_eq_or_dist_sq_of_sub_mem_orthogonal
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (K : Submodule ℝ V) (hK : Module.finrank ℝ Kᗮ = 1) (g z z' : V)
    (hz : z - g ∈ Kᗮ) (hz' : z' - g ∈ Kᗮ) (hnorm : ‖z - g‖ = ‖z' - g‖) :
    z = z' ∨ dist z z' ^ 2 = 4 * ‖z - g‖ ^ 2 := by
  rcases bq_eq_or_eq_neg_of_mem_orthogonal_of_finrank_one K hK _ _ hz hz' hnorm with h | h
  · exact Or.inl (sub_left_injective h.symm)
  · right
    have hdiff : z - z' = (2 : ℝ) • (z - g) := by
      rw [← sub_sub_sub_cancel_right z z' g, h, two_smul, sub_neg_eq_add]
    rw [dist_eq_norm, hdiff, norm_smul, mul_pow]
    norm_num

/-- Circle–circle intersection distance in the plane. -/
private theorem bq_planar_kite_dichotomy
    (p q z z' : EuclideanSpace ℝ (Fin 2)) (hpq : p ≠ q)
    (h1 : dist z p = dist z' p) (h2 : dist z q = dist z' q) :
    z = z' ∨ dist z z' ^ 2
      = 4 * dist z p ^ 2
        - (dist z p ^ 2 - dist z q ^ 2 + dist p q ^ 2) ^ 2 / dist p q ^ 2 := by
  have hd : dist p q ≠ 0 := dist_ne_zero.mpr hpq
  -- polarization constant
  set α : ℝ := (dist z p ^ 2 - dist z q ^ 2 + dist p q ^ 2) / 2 with hα
  set g := p + (α / dist p q ^ 2) • (q - p) with hg
  have hres : ∀ x, dist x p = dist z p → dist x q = dist z q →
      x - g ∈ (ℝ ∙ (q - p))ᗮ ∧ ‖x - g‖ ^ 2 = dist z p ^ 2 - α ^ 2 / dist p q ^ 2 := by
    intro x hxp hxq
    have hpol : ⟪x - p, q - p⟫_ℝ = α := by
      have h := norm_sub_sq_real (x - p) (q - p)
      rw [sub_sub_sub_cancel_right, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, hxp, hxq,
        dist_comm q p] at h
      linarith
    rw [hg, ← sub_sub]
    constructor
    · rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
        real_inner_smul_left, hpol, real_inner_self_eq_norm_sq, ← dist_eq_norm, dist_comm q p,
        div_mul_cancel₀ _ (pow_ne_zero 2 hd), sub_self]
    · rw [norm_sub_sq_real, real_inner_smul_right, hpol, norm_smul, mul_pow, Real.norm_eq_abs,
        sq_abs, ← dist_eq_norm, ← dist_eq_norm, dist_comm q p, hxp]
      field_simp
      ring
  have hrank : Module.finrank ℝ (ℝ ∙ (q - p))ᗮ = 1 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (q - p))
    rw [finrank_span_singleton (sub_ne_zero.mpr hpq.symm), finrank_euclideanSpace_fin] at h1
    omega
  obtain ⟨hmem, hn⟩ := hres z rfl rfl
  obtain ⟨hmem', hn'⟩ := hres z' h1.symm h2.symm
  refine (bq_eq_or_dist_sq_of_sub_mem_orthogonal _ hrank g z z' hmem hmem'
    ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hn.trans hn'.symm))).imp_right fun h => ?_
  rw [h, hn, hα]
  ring

/-- If distinct members of the family `v` are at distance `s`, this gives the inner product of the
    differences of two members from a third, for all indices, equal or not. -/
private theorem bq_inner_sub_sub_of_pairwise_dist_eq
    {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [DecidableEq ι]
    {s : ℝ} (v : ι → V) (hdist : ∀ i j, i ≠ j → dist (v i) (v j) = s) (i j l : ι) :
    ⟪v j - v i, v l - v i⟫_ℝ = s ^ 2 / 2 *
      (1 - (if j = i then 1 else 0) - (if l = i then 1 else 0) + (if j = l then 1 else 0)) := by
  have hD : ∀ a b, ‖v a - v b‖ ^ 2 = s ^ 2 * (1 - (if a = b then 1 else 0)) := by
    intro a b
    split_ifs with h
    · simp [h]
    · rw [← dist_eq_norm, hdist a b h, sub_zero, mul_one]
  have h := norm_sub_sq_real (v j - v i) (v l - v i)
  rw [sub_sub_sub_cancel_right, hD, hD, hD] at h
  linarith

/-- Vertices of a regular simplex give linearly independent differences. -/
private theorem bq_linearIndependent_sub_of_pairwise_dist_eq
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {m : ℕ} {s : ℝ} (hs : 0 < s) (v : Fin (m + 1) → V)
    (hdist : ∀ i j : Fin (m + 1), i ≠ j → dist (v i) (v j) = s) :
    LinearIndependent ℝ (fun k : Fin m => v (Fin.succ k) - v 0) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  -- pairing the relation with each difference
  have key : ∀ l, g l + ∑ k, g k = 0 := by
    intro l
    have h : ⟪∑ k, g k • (v (Fin.succ k) - v 0), v (Fin.succ l) - v 0⟫_ℝ = 0 := by
      rw [hg, inner_zero_left]
    simp only [sum_inner, real_inner_smul_left, bq_inner_sub_sub_of_pairwise_dist_eq v hdist,
      Fin.succ_ne_zero, Fin.succ_inj, ite_false, sub_zero, mul_add, mul_one, mul_ite, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ← Finset.sum_mul] at h
    rw [add_comm, ← add_mul] at h
    exact (mul_eq_zero.mp h).resolve_right (by positivity)
  have hsum : ∑ k, g k = 0 := by
    have h : ∑ l, (g l + ∑ k, g k) = 0 := Finset.sum_eq_zero fun l _ => key l
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← one_add_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (by positivity)
  intro l
  simpa [hsum] using key l

/-- Centroid decomposition: deviation from a vertex as scaled sum of differences. -/
private theorem bq_centroid_decomp (m : ℕ)
    (v : Fin (m + 2) → EuclideanSpace ℝ (Fin (m + 2)))
    (i : Fin (m + 2)) :
    ((m : ℝ) + 2)⁻¹ • ∑ j, v j - v i
      = ((m : ℝ) + 2)⁻¹ • ∑ j, (v j - v i) := by
  have hnR : ((m : ℝ) + 2) ≠ 0 := by positivity
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, Nat.cast_add, Nat.cast_ofNat, inv_smul_smul₀ hnR]

/-- Squared distance from the centroid to a vertex, when distinct vertices are at distance `s`. -/
private theorem bq_centroid_dist {m : ℕ} {s : ℝ}
    (v : Fin (m + 2) → EuclideanSpace ℝ (Fin (m + 2)))
    (hdist : ∀ i j, i ≠ j → dist (v i) (v j) = s)
    (i : Fin (m + 2)) :
    ‖((m : ℝ) + 2)⁻¹ • ∑ j, v j - v i‖ ^ 2
      = s ^ 2 * ((m : ℝ) + 1) / (2 * ((m : ℝ) + 2)) := by
  rw [bq_centroid_decomp m v i, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    ← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum, bq_inner_sub_sub_of_pairwise_dist_eq v hdist]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-- Apex dichotomy for a regular simplex. -/
private theorem bq_regular_simplex_apex_dichotomy {m : ℕ} {s : ℝ} (hs : 0 < s)
    (v : Fin (m + 2) → EuclideanSpace ℝ (Fin (m + 2)))
    (hdist : ∀ i j, i ≠ j → dist (v i) (v j) = s)
    (z z' : EuclideanSpace ℝ (Fin (m + 2))) (r : ℝ)
    (hz : ∀ i, dist z (v i) = r) (hz' : ∀ i, dist z' (v i) = r) :
    z = z' ∨ dist z z' ^ 2
      = 4 * r ^ 2 - 2 * s ^ 2 * ((m : ℝ) + 1) / ((m : ℝ) + 2) := by
  set g : EuclideanSpace ℝ (Fin (m + 2))
    := ((m : ℝ) + 2)⁻¹ • ∑ j, v j with hg
  have hg_norm2 : ∀ i, ‖g - v i‖ ^ 2
      = s ^ 2 * ((m : ℝ) + 1) / (2 * ((m : ℝ) + 2)) := bq_centroid_dist v hdist
  have hg_eq : ∀ a b, dist (v a) g = dist (v b) g := by
    intro a b
    rw [dist_comm, dist_comm (v b), dist_eq_norm, dist_eq_norm]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((hg_norm2 a).trans (hg_norm2 b).symm)
  -- direction space and its rank
  set K : Submodule ℝ (EuclideanSpace ℝ (Fin (m + 2)))
    := Submodule.span ℝ (Set.range fun k : Fin (m + 1) => v (Fin.succ k) - v 0) with hK
  have horth_rank : Module.finrank ℝ Kᗮ = 1 := by
    have hKrank : Module.finrank ℝ K = m + 1 := by
      rw [hK, finrank_span_eq_card
        (bq_linearIndependent_sub_of_pairwise_dist_eq (m := m + 1) hs v hdist), Fintype.card_fin]
    have h := Submodule.finrank_add_finrank_orthogonal K
    rw [finrank_euclideanSpace_fin] at h
    omega
  -- g - v 0 lies in K
  have hgK : g - v 0 ∈ K := by
    rw [hg, bq_centroid_decomp]
    refine Submodule.smul_mem K _ (Submodule.sum_mem K fun j _ => ?_)
    refine Fin.cases ?_ (fun k => ?_) j
    · simp
    · exact Submodule.subset_span ⟨k, rfl⟩
  -- a point equidistant from the vertices projects to g
  have happ : ∀ x, (∀ i, dist x (v i) = r) → x - g ∈ Kᗮ ∧
      ‖x - g‖ ^ 2 = r ^ 2 - s ^ 2 * ((m : ℝ) + 1) / (2 * ((m : ℝ) + 2)) := by
    intro x hx
    have hmem : x - g ∈ Kᗮ := by
      refine (Submodule.mem_orthogonal' K _).mpr fun u hu => ?_
      refine (Submodule.span_le (p := (ℝ ∙ (x - g))ᗮ)).mpr ?_ hu |>
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      rintro _ ⟨k, rfl⟩
      refine Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ?_
      exact EuclideanGeometry.inner_vsub_vsub_of_dist_eq_of_dist_eq (hg_eq 0 k.succ)
        (by rw [dist_comm, dist_comm _ x, hx, hx])
    refine ⟨hmem, ?_⟩
    have hexp := norm_add_sq_real (x - g) (g - v 0)
    rw [Submodule.inner_left_of_mem_orthogonal hgK hmem, sub_add_sub_cancel, ← dist_eq_norm,
      hx, hg_norm2] at hexp
    linarith
  obtain ⟨hmem, hn⟩ := happ z hz
  obtain ⟨hmem', hn'⟩ := happ z' hz'
  refine (bq_eq_or_dist_sq_of_sub_mem_orthogonal K horth_rank g z z' hmem hmem'
    ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hn.trans hn'.symm))).imp_right fun h => ?_
  rw [h, hn]
  field_simp
  ring

/-- Standard basis inner products. -/
private theorem bq_single_inner {n : ℕ} (i j : Fin n) :
    ⟪EuclideanSpace.single i (1 : ℝ),
      EuclideanSpace.single j (1 : ℝ)⟫_ℝ
      = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp EuclideanSpace.orthonormal_single i j

/-- Inner product of a basis vector with the all-ones vector. -/
private theorem bq_single_one_inner {n : ℕ} (i : Fin n) :
    ⟪EuclideanSpace.single i (1 : ℝ),
      ∑ j, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = 1 := by
  rw [inner_sum]
  simp_rw [bq_single_inner]
  rw [Finset.sum_ite_eq]
  simp

/-- Squared norm of the all-ones vector. -/
private theorem bq_one_norm2 {n : ℕ} :
    ‖(∑ j, EuclideanSpace.single j (1 : ℝ) :
      EuclideanSpace ℝ (Fin n))‖ ^ 2 = (n : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [bq_single_one_inner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]

/-- Squared norm of a difference of distinct basis vectors. -/
private theorem bq_single_sub_norm2 {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ‖EuclideanSpace.single i (1 : ℝ)
      - EuclideanSpace.single j (1 : ℝ)‖ ^ 2 = 2 := by
  have h1 : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
  have h2 : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp
  have hij2 : ⟪EuclideanSpace.single i (1 : ℝ),
      EuclideanSpace.single j (1 : ℝ)⟫_ℝ = 0 := by
    rw [bq_single_inner, ite_eq_right hij]
  have hexp := norm_sub_sq_real (EuclideanSpace.single i (1 : ℝ))
    (EuclideanSpace.single j (1 : ℝ))
  rw [hij2, h1, h2] at hexp
  norm_num at hexp
  exact hexp

/-- Squared norm of a centered basis vector. -/
private theorem bq_single_centered_norm2 {n : ℕ} (hn : (n : ℝ) ≠ 0)
    (i : Fin n) :
    ‖EuclideanSpace.single i (1 : ℝ) - (n : ℝ)⁻¹ • ∑ j : Fin n,
        EuclideanSpace.single j (1 : ℝ)‖ ^ 2
      = ((n : ℝ) - 1) / (n : ℝ) := by
  have h1 : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
  have hone : ⟪EuclideanSpace.single i (1 : ℝ),
      ∑ j : Fin n, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = 1 :=
    bq_single_one_inner i
  have hnorm1 : ‖(∑ j : Fin n, EuclideanSpace.single j (1 : ℝ) :
      EuclideanSpace ℝ (Fin n))‖ ^ 2 = (n : ℝ) := bq_one_norm2
  have hexp := norm_sub_sq_real (EuclideanSpace.single i (1 : ℝ))
    ((n : ℝ)⁻¹ • ∑ j : Fin n, EuclideanSpace.single j (1 : ℝ))
  rw [inner_smul_right, hone, mul_one, h1] at hexp
  have hsmul : ‖(n : ℝ)⁻¹ • ∑ j : Fin n,
      EuclideanSpace.single j (1 : ℝ)‖ ^ 2
      = ((n : ℝ)⁻¹) ^ 2 * (n : ℝ) := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hnorm1]
  rw [hsmul] at hexp
  rw [hexp]
  field_simp
  ring

/-- If `p` is orthogonal to `y - x`, then `x` and `y` are both at squared distance
    `dist x y ^ 2 / 4 + ‖p‖ ^ 2` from the midpoint of `x` and `y` translated by `p`. -/
private theorem bq_dist_midpoint_add_sq
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x y p : V) (h : ⟪y - x, p⟫_ℝ = 0) :
    dist x ((1 / 2 : ℝ) • (x + y) + p) ^ 2 = dist x y ^ 2 / 4 + ‖p‖ ^ 2
      ∧ dist y ((1 / 2 : ℝ) • (x + y) + p) ^ 2 = dist x y ^ 2 / 4 + ‖p‖ ^ 2 := by
  have key : ∀ a : ℝ, |a| = 1 / 2 →
      ‖a • (y - x) - p‖ ^ 2 = dist x y ^ 2 / 4 + ‖p‖ ^ 2 := by
    intro a ha
    rw [norm_sub_sq_real, real_inner_smul_left, h, norm_smul, Real.norm_eq_abs, ha,
      ← dist_eq_norm, dist_comm y x]
    ring
  constructor
  · rw [dist_eq_norm, ← key (-(1 / 2)) (by norm_num)]
    congr 2
    module
  · rw [dist_eq_norm, ← key (1 / 2) (by norm_num)]
    congr 2
    module

/-- Regular simplex configuration around a pair. -/
private theorem bq_exists_regular_simplex_config {n : ℕ} (hn : 2 ≤ n)
    (x y : EuclideanSpace ℝ (Fin n)) (hxy : x ≠ y)
    {s : ℝ} (hs : 0 < s) :
    ∃ v : Fin n → EuclideanSpace ℝ (Fin n),
      (∀ i j, i ≠ j → dist (v i) (v j) = s) ∧
      (∀ i, dist x (v i) ^ 2
        = dist x y ^ 2 / 4 + s ^ 2 * ((n : ℝ) - 1) / (2 * (n : ℝ))) ∧
      (∀ i, dist y (v i) ^ 2
        = dist x y ^ 2 / 4 + s ^ 2 * ((n : ℝ) - 1) / (2 * (n : ℝ))) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnR : (n : ℝ) ≠ 0 := hnPos.ne'
  have hd : 0 < dist x y := dist_pos.mpr hxy
  -- all-ones vector and a multiple of `y - x` of the same norm
  set one : EuclideanSpace ℝ (Fin n)
    := ∑ j : Fin n, EuclideanSpace.single j (1 : ℝ) with hone_def
  have ht : 0 < Real.sqrt (n : ℝ) / dist x y := div_pos (Real.sqrt_pos.mpr hnPos) hd
  set t : ℝ := Real.sqrt (n : ℝ) / dist x y with ht_def
  have hnorm : ‖one‖ = ‖t • (y - x)‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, ← dist_eq_norm, dist_comm y x,
      div_mul_cancel₀ _ hd.ne', ← Real.sqrt_sq (norm_nonneg one), bq_one_norm2]
  -- reflection sending one to the other
  set ρ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)
    := Submodule.reflection (ℝ ∙ (one - t • (y - x)))ᗮ with hρ_def
  have hρ : ρ one = t • (y - x) := Submodule.reflection_sub hnorm
  set c : ℝ := s / Real.sqrt 2 with hc_def
  have hc2 : c ^ 2 = s ^ 2 / 2 := by
    rw [hc_def, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have horth : ∀ i, ⟪y - x, c • ρ (EuclideanSpace.single i (1 : ℝ) - (n : ℝ)⁻¹ • one)⟫_ℝ
      = 0 := by
    intro i
    have h : ⟪ρ one, ρ (EuclideanSpace.single i (1 : ℝ) - (n : ℝ)⁻¹ • one)⟫_ℝ = 0 := by
      rw [LinearIsometryEquiv.inner_map_map, inner_sub_right, real_inner_smul_right,
        real_inner_comm, bq_single_one_inner, real_inner_self_eq_norm_sq, bq_one_norm2,
        inv_mul_cancel₀ hnR, sub_self]
    rw [hρ, real_inner_smul_left] at h
    rw [real_inner_smul_right, (mul_eq_zero.mp h).resolve_left ht.ne', mul_zero]
  have hrad : ∀ i, ‖c • ρ (EuclideanSpace.single i (1 : ℝ) - (n : ℝ)⁻¹ • one)‖ ^ 2
      = s ^ 2 * ((n : ℝ) - 1) / (2 * (n : ℝ)) := by
    intro i
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hc2,
      LinearIsometryEquiv.norm_map, bq_single_centered_norm2 hnR i]
    field_simp
  -- the simplex vertices
  refine ⟨fun i => (1 / 2 : ℝ) • (x + y) + c • ρ (EuclideanSpace.single i (1 : ℝ)
    - (n : ℝ)⁻¹ • one), fun i j hij => ?_, fun i => ?_, fun i => ?_⟩
  · refine (sq_eq_sq₀ dist_nonneg hs.le).mp ?_
    rw [dist_add_left, dist_eq_norm, ← smul_sub, ← map_sub, sub_sub_sub_cancel_right,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hc2, LinearIsometryEquiv.norm_map,
      bq_single_sub_norm2 hij]
    ring
  · rw [(bq_dist_midpoint_add_sq x y _ (horth i)).1, hrad]
  · rw [(bq_dist_midpoint_add_sq x y _ (horth i)).2, hrad]

/-- Rigidity gives weak preservation. -/
private theorem bq_wpres_of_regular_simplex {n : ℕ} (hn : 2 ≤ n)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (r s t : ℝ) (hs : 0 < s) (ht : 0 < t) (hr : 0 < r)
    (hformula : t ^ 2 = 4 * r ^ 2 - 2 * s ^ 2 * ((n : ℝ) - 1) / (n : ℝ))
    (hPr : ∀ x y, dist x y = r → dist (f x) (f y) = r)
    (hPs : ∀ x y, dist x y = s → dist (f x) (f y) = s) :
    ∀ x y, dist x y = t → dist (f x) (f y) = t ∨ f x = f y := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hnR : ((m : ℝ) + 2) ≠ 0 := by positivity
  intro x y hxy
  have hne : x ≠ y := by
    intro hcon
    rw [hcon, dist_self] at hxy
    linarith [ht]
  obtain ⟨v, hvdist, hvx, hvy⟩ :=
    bq_exists_regular_simplex_config (by omega : 2 ≤ m + 2) x y hne hs
  have hn_cast : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
  have hRval : t ^ 2 / 4 + s ^ 2 * (((m : ℝ) + 2) - 1) / (2 * ((m : ℝ) + 2))
      = r ^ 2 := by
    have hform : t ^ 2
        = 4 * r ^ 2 - 2 * s ^ 2 * (((m : ℝ) + 2) - 1) / ((m : ℝ) + 2) := by
      have h := hformula
      rw [hn_cast] at h
      exact h
    field_simp [hnR] at hform ⊢
    linarith
  have hroot : ∀ {a : ℝ}, 0 ≤ a → a ^ 2 = dist x y ^ 2 / 4
      + s ^ 2 * (((m + 2 : ℕ) : ℝ) - 1) / (2 * ((m + 2 : ℕ) : ℝ)) → a = r := by
    intro a ha h2
    rw [hn_cast, hxy, hRval] at h2
    exact (pow_left_inj₀ ha hr.le two_ne_zero).mp h2
  have himg_dist : ∀ i j, i ≠ j → dist (f (v i)) (f (v j)) = s := by
    intro i j hij
    exact hPs _ _ (hvdist i j hij)
  have himg_x : ∀ i, dist (f x) (f (v i)) = r :=
    fun i => hPr _ _ (hroot dist_nonneg (hvx i))
  have himg_y : ∀ i, dist (f y) (f (v i)) = r :=
    fun i => hPr _ _ (hroot dist_nonneg (hvy i))
  have hN3 := bq_regular_simplex_apex_dichotomy hs (f ∘ v)
    (fun i j hij => himg_dist i j hij) (f x) (f y) r himg_x himg_y
  rcases hN3 with h | h
  · right
    exact h
  · left
    have ht2 : dist (f x) (f y) ^ 2 = t ^ 2 := by
      rw [h]
      have h2 := hformula
      rw [hn_cast] at h2
      have hbridge : ((m : ℝ) + 1) = (((m : ℝ) + 2) - 1) := by ring
      rw [hbridge, ← h2]
    have hnn : (0 : ℝ) ≤ dist (f x) (f y) := dist_nonneg
    exact (pow_left_inj₀ hnn ht.le two_ne_zero).mp ht2

/-- In dimension ≥ 2, every nonzero vector has a unit orthogonal vector. -/
private theorem bq_exists_unit_orthogonal {n : ℕ} (hn : 2 ≤ n)
    (v : EuclideanSpace ℝ (Fin n)) (hv : v ≠ 0) :
    ∃ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 ∧ ⟪v, w⟫_ℝ = 0 := by
  have hne : (ℝ ∙ v)ᗮ ≠ ⊥ := by
    intro hcon
    have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
    rw [hcon, finrank_bot, finrank_span_singleton hv, finrank_euclideanSpace_fin] at h
    omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨‖w‖⁻¹ • w, norm_smul_inv_norm hw0, by
    rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw,
      mul_zero]⟩

/-- Two spheres in ℝ^n (n ≥ 2), the first of radius `s₁ ≥ 0`, intersect when the triangle
    inequalities `|s₁ - s₂| ≤ dist x y ≤ s₁ + s₂` hold for their centers and radii. -/
private theorem bq_sphere_inter_nonempty {n : ℕ} (hn : 2 ≤ n)
    (s₁ s₂ : ℝ) (hs₁ : 0 ≤ s₁)
    (x y : EuclideanSpace ℝ (Fin n))
    (hlo : |s₁ - s₂| ≤ dist x y) (hhi : dist x y ≤ s₁ + s₂) :
    ∃ z, dist x z = s₁ ∧ dist y z = s₂ := by
  obtain ⟨u, hu1, hu⟩ : ∃ u, ‖u‖ = 1 ∧ y - x = dist x y • u := by
    by_cases hxy : x = y
    · exact ⟨EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ), by simp, by simp [hxy]⟩
    · have hd : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy))
      refine ⟨‖y - x‖⁻¹ • (y - x), norm_smul_inv_norm (norm_ne_zero_iff.mp hd), ?_⟩
      rw [dist_comm, dist_eq_norm, smul_inv_smul₀ hd]
  have hmem : ∀ a, |a| = s₁ → x + a • u ∈ Metric.sphere x s₁ := by
    intro a ha
    rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, hu1, mul_one, Real.norm_eq_abs, ha]
  have hval : ∀ a, dist y (x + a • u) = |dist x y - a| := by
    intro a
    rw [dist_eq_norm, ← sub_sub, hu, ← sub_smul, norm_smul, hu1, mul_one, Real.norm_eq_abs]
  -- the distance to `y` takes every intermediate value on the connected sphere about `x`
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast hn
  have hle := abs_le.mp hlo
  obtain ⟨z, hz, hyz⟩ := (isPreconnected_sphere hrank x s₁).intermediate_value
    (hmem s₁ (abs_of_nonneg hs₁)) (hmem (-s₁) (by rw [abs_neg, abs_of_nonneg hs₁]))
    (continuous_const.dist continuous_id).continuousOn
    (show s₂ ∈ Set.Icc (dist y (x + s₁ • u)) (dist y (x + (-s₁) • u)) from
      ⟨by rw [hval, abs_le]; constructor <;> linarith,
        by rw [hval]; exact le_trans (by linarith) (le_abs_self _)⟩)
  exact ⟨z, by rw [dist_comm]; exact hz, hyz⟩

/-- Kite configuration around a pair. -/
private theorem bq_exists_kite_config {n : ℕ} (hn : 2 ≤ n)
    (x y : EuclideanSpace ℝ (Fin n)) (hxy : x ≠ y) (σ τ : ℝ) :
    ∃ p q : EuclideanSpace ℝ (Fin n), dist p q = |σ - τ|
      ∧ dist x p ^ 2 = dist x y ^ 2 / 4 + σ ^ 2
      ∧ dist y p ^ 2 = dist x y ^ 2 / 4 + σ ^ 2
      ∧ dist x q ^ 2 = dist x y ^ 2 / 4 + τ ^ 2
      ∧ dist y q ^ 2 = dist x y ^ 2 / 4 + τ ^ 2 := by
  obtain ⟨u, hu1, huorth⟩ :=
    bq_exists_unit_orthogonal hn (y - x) (sub_ne_zero.mpr (Ne.symm hxy))
  have key : ∀ r : ℝ, dist x ((1 / 2 : ℝ) • (x + y) + r • u) ^ 2 = dist x y ^ 2 / 4 + r ^ 2
      ∧ dist y ((1 / 2 : ℝ) • (x + y) + r • u) ^ 2 = dist x y ^ 2 / 4 + r ^ 2 := by
    intro r
    have h := bq_dist_midpoint_add_sq x y (r • u) (by
      rw [real_inner_smul_right, huorth, mul_zero])
    rwa [norm_smul, hu1, mul_one, Real.norm_eq_abs, sq_abs] at h
  refine ⟨_, _, ?_, (key σ).1, (key σ).2, (key τ).1, (key τ).2⟩
  rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, hu1, mul_one, Real.norm_eq_abs]

/-- Arbitrarily small positive preserved distances force continuity. -/
private theorem bq_continuous_of_small_preserved {n : ℕ} (hn : 2 ≤ n)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hsmall : ∀ ε > 0, ∃ s, 0 < s ∧ s < ε ∧
      ∀ x y, dist x y = s → dist (f x) (f y) = s) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨s, hs0, hsε, hpres⟩ := hsmall (ε / 2) (by linarith)
  refine ⟨2 * s, by linarith, ?_⟩
  intro y hy
  have hdy : dist x y ≤ s + s := by
    rw [dist_comm]
    have : dist y x < 2 * s := hy
    linarith [this]
  obtain ⟨z, hxz, hyz⟩ := bq_sphere_inter_nonempty hn s s (le_of_lt hs0)
    x y (by rw [sub_self, abs_zero]; exact dist_nonneg) hdy
  have h1 : dist (f x) (f z) = s := hpres x z hxz
  have h2 : dist (f y) (f z) = s := hpres y z hyz
  calc dist (f y) (f x) ≤ dist (f y) (f z) + dist (f z) (f x) := dist_triangle _ _ _
    _ = s + s := by rw [h2, dist_comm (f z) (f x), h1]
    _ < ε := by linarith [hsε]

/-- Continuity plus a dense set of preserved distances gives an isometry. -/
private theorem bq_isometry_of_dense_preserved
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hcont : Continuous f)
    (hdense : ∀ t : ℝ, 0 ≤ t →
      t ∈ closure {s : ℝ | 0 ≤ s ∧ ∀ x y, dist x y = s → dist (f x) (f y) = s}) :
    Isometry f := by
  apply Isometry.of_dist_eq
  intro x y
  by_cases hxy : x = y
  · subst hxy; simp
  · have hd : 0 < dist x y := dist_pos.mpr hxy
    have hdne : dist x y ≠ 0 := ne_of_gt hd
    obtain ⟨S, hSmem, hlim⟩ := mem_closure_iff_seq_limit.mp (hdense _ (le_of_lt hd))
    have hSnn : ∀ m, 0 ≤ S m := fun m => (hSmem m).1
    have hSpres : ∀ m x y, dist x y = S m → dist (f x) (f y) = S m :=
      fun m => (hSmem m).2
    have hSd : ∀ m, dist (y + ((S m / dist x y) • (x - y))) y = S m := by
      intro m
      have hsub : (y + ((S m / dist x y) • (x - y))) - y
          = (S m / dist x y) • (x - y) := by abel
      have hnn : (0 : ℝ) ≤ S m / dist x y := div_nonneg (hSnn m) (le_of_lt hd)
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hnn,
        ← dist_eq_norm]
      exact div_mul_cancel₀ _ hdne
    have hxtend : Filter.Tendsto (fun m => y + ((S m / dist x y) • (x - y)))
        Filter.atTop (nhds x) := by
      have h1 : Filter.Tendsto (fun m => S m / dist x y) Filter.atTop (nhds 1) := by
        have h1' : Filter.Tendsto (fun m => S m / dist x y) Filter.atTop
            (nhds (dist x y / dist x y)) := hlim.div_const _
        rwa [div_self hdne] at h1'
      have h2 : Filter.Tendsto (fun m => (S m / dist x y) • (x - y)) Filter.atTop
          (nhds ((1 : ℝ) • (x - y))) :=
        h1.smul tendsto_const_nhds
      have h3 := h2.const_add y
      rwa [one_smul, add_sub_cancel] at h3
    have hfd : Filter.Tendsto
        (fun m => dist (f (y + ((S m / dist x y) • (x - y)))) (f y))
        Filter.atTop (nhds (dist (f x) (f y))) :=
      ((hcont.tendsto x).comp hxtend).dist tendsto_const_nhds
    have hval : Filter.Tendsto
        (fun m => dist (f (y + ((S m / dist x y) • (x - y)))) (f y))
        Filter.atTop (nhds (dist x y)) := by
      have h_eq : (fun m => dist (f (y + ((S m / dist x y) • (x - y)))) (f y)) = S := by
        funext m
        exact hSpres m _ _ (hSd m)
      rw [h_eq]
      exact hlim
    exact tendsto_nhds_unique hfd hval

/-- If `0 ≤ a` and `√a ^ k * b ^ j = 1`, then `a ^ k * (b ^ 2) ^ j = 1`. -/
private theorem bq_sq_unit_relation {a b : ℝ} (ha : 0 ≤ a) {k j : ℕ}
    (h : Real.sqrt a ^ k * b ^ j = 1) : a ^ k * (b ^ 2) ^ j = 1 := by
  rw [← Real.sq_sqrt ha, pow_right_comm, pow_right_comm b, ← mul_pow, h, one_pow]

/-- No multiplicative relation between √(11/3) and 1/√3. -/
private theorem bq_no_unit_relation_kite : ∀ k j : ℕ,
    (Real.sqrt (11 / 3)) ^ k * (1 / Real.sqrt 3) ^ j = 1 → k = 0 ∧ j = 0 := by
  intro k j h
  -- square both sides: (11/3)^k * (1/3)^j = 1
  have hsq := bq_sq_unit_relation (by norm_num) h
  rw [show (1 / Real.sqrt 3) ^ 2 = 1 / 3 by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]] at hsq
  -- clear denominators: 11^k = 3^(k+j) in ℝ
  have hR : (11 : ℝ) ^ k = 3 ^ (k + j) := by
    rw [div_pow, div_pow, one_pow, div_mul_div_comm, mul_one] at hsq
    have hden : (3 : ℝ) ^ k * 3 ^ j ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
    have heq := (div_eq_one_iff_eq hden).mp hsq
    rw [heq, ← pow_add]
  -- cast to ℕ
  have hN : 11 ^ k = 3 ^ (k + j) := by exact_mod_cast hR
  by_cases hk : k = 0
  · subst hk
    simp at hN
    -- hN : 1 = 3 ^ j
    have hj : j = 0 := by
      by_contra hj
      have hpos : 0 < j := Nat.pos_of_ne_zero hj
      have hlt : (1 : ℕ) < 3 ^ j := one_lt_pow₀ (by norm_num) (by omega)
      omega
    exact ⟨rfl, hj⟩
  · exfalso
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hdvd : 3 ∣ 11 ^ (k' + 1) := hN ▸ dvd_pow_self 3 (by omega : k' + 1 + j ≠ 0)
    have h11 : 3 ∣ 11 := Nat.prime_three.dvd_of_dvd_pow hdvd
    norm_num at h11

/-- Weak preservation plus a distinct preserved distance upgrades to preservation. -/
private theorem bq_pres_of_wpres {n : ℕ} (hn : 2 ≤ n)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t e : ℝ) (he : 0 < e) (hle : e ≤ 2 * t) (hne : e ≠ t)
    (hw : ∀ x y, dist x y = t → dist (f x) (f y) = t ∨ f x = f y)
    (hpres : ∀ x y, dist x y = e → dist (f x) (f y) = e) :
    ∀ x y, dist x y = t → dist (f x) (f y) = t := by
  intro x y hxy
  have ht : 0 ≤ t := hxy ▸ dist_nonneg
  rcases hw x y hxy with h | hcollapse
  · exact h
  · by_cases ht0 : t = 0
    · subst ht0
      simp [hcollapse]
    · have htpos : 0 < t := lt_of_le_of_ne' ht ht0
      have htri1 : |e - t| ≤ dist x y := by
        rw [hxy, abs_le]
        constructor <;> linarith
      have htri2 : dist x y ≤ e + t := by
        rw [hxy]
        linarith [he.le]
      obtain ⟨z, hxz, hyz⟩ := bq_sphere_inter_nonempty hn e t he.le x y htri1 htri2
      have h1 : dist (f x) (f z) = e := hpres x z hxz
      rcases hw y z hyz with h2 | h2
      · rw [hcollapse] at h1
        rw [h1] at h2
        exact absurd h2 hne
      · rw [hcollapse, h2, dist_self] at h1
        linarith [he]

/-- For `n ≥ 2`, let `0 < d`, `1 ≤ 2 * c` and `c ≠ 1`. If `f` preserves the distance `d`, and points
    at distance `c * d` have images at distance `c * d` or equal, then `f` preserves `c * d`. -/
private theorem bq_pres_mul_of_wpres {n : ℕ} (hn : 2 ≤ n)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {c d : ℝ} (hd : 0 < d) (hc : 1 ≤ 2 * c) (hc1 : c ≠ 1)
    (hw : ∀ x y, dist x y = c * d → dist (f x) (f y) = c * d ∨ f x = f y)
    (hpres : ∀ x y, dist x y = d → dist (f x) (f y) = d) :
    ∀ x y, dist x y = c * d → dist (f x) (f y) = c * d := by
  refine bq_pres_of_wpres hn f (c * d) d hd ?_ (fun h => hc1 ?_) hw hpres
  · rw [← mul_assoc]
    exact le_mul_of_one_le_left hd.le hc
  · exact (mul_eq_right₀ hd.ne').mp h.symm

/-- Let `0 < c` and `0 < e`. If `f` preserves the distance `e`, and preserves the distance `c * d`
    whenever it preserves the distance `d > 0`, then it preserves every distance `c ^ m * e`. -/
private theorem bq_pres_pow_mul {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {c e : ℝ} (hc : 0 < c) (he : 0 < e)
    (hstep : ∀ d : ℝ, 0 < d → (∀ x y, dist x y = d → dist (f x) (f y) = d) →
      ∀ x y, dist x y = c * d → dist (f x) (f y) = c * d)
    (hpres : ∀ x y, dist x y = e → dist (f x) (f y) = e) (m : ℕ) :
    ∀ x y, dist x y = c ^ m * e → dist (f x) (f y) = c ^ m * e := by
  induction m with
  | zero => simpa only [pow_zero, one_mul] using hpres
  | succ m ih =>
    rw [pow_succ', mul_assoc]
    exact hstep _ (mul_pos (pow_pos hc m) he) ih

/-- 1 < √(2(n+1)/n) for n > 0. -/
private theorem bq_one_lt_c {n : ℕ} (hn : 0 < n) :
    (1 : ℝ) < Real.sqrt (2 * ((n : ℝ) + 1) / (n : ℝ)) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Real.lt_sqrt zero_le_one, one_pow, lt_div_iff₀ hnPos]
  linarith

/-- Preservation scales by c = √(2(n+1)/n). -/
private theorem bq_pres_mul_c {n : ℕ} (hn : 2 ≤ n)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (d : ℝ) (hd : 0 < d)
    (hpres : ∀ x y, dist x y = d → dist (f x) (f y) = d) :
    ∀ x y, dist x y = Real.sqrt (2 * ((n : ℝ) + 1) / (n : ℝ)) * d →
      dist (f x) (f y) = Real.sqrt (2 * ((n : ℝ) + 1) / (n : ℝ)) * d := by
  have hn0 : n ≠ 0 := by omega
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hc := bq_one_lt_c (by omega : 0 < n)
  have hc0 : (0 : ℝ) < Real.sqrt (2 * ((n : ℝ) + 1) / (n : ℝ)) :=
    lt_trans zero_lt_one hc
  set c : ℝ := Real.sqrt (2 * ((n : ℝ) + 1) / (n : ℝ)) with hc_def
  have ht : 0 < c * d := mul_pos hc0 hd
  have hcsq : c ^ 2 = 2 * ((n : ℝ) + 1) / (n : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hformula : (c * d) ^ 2
      = 4 * d ^ 2 - 2 * d ^ 2 * ((n : ℝ) - 1) / (n : ℝ) := by
    rw [mul_pow, hcsq]
    field_simp
    ring
  have hw := bq_wpres_of_regular_simplex hn f d d (c * d) hd ht hd
    hformula hpres hpres
  exact bq_pres_mul_of_wpres hn f hd (by linarith) hc.ne' hw hpres

/-- 1 < c and 0 < q < 1 for n ≥ 3. -/
private theorem bq_cq_bounds {n : ℕ} (hn : 3 ≤ n) :
    (1 : ℝ) < Real.sqrt (2 * ((n : ℝ) + 1) / (n : ℝ))
    ∧ 0 < (2 : ℝ) / (n : ℝ) ∧ (2 : ℝ) / (n : ℝ) < 1 := by
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  refine ⟨bq_one_lt_c (by omega), div_pos (by norm_num) hnPos, ?_⟩
  rw [div_lt_one hnPos]
  have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith [this]

/-- ℕ-combinations kα − jβ are dense. -/
private theorem bq_additive_dense {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hirr : Irrational (α / β)) (T ε : ℝ) (hε : 0 < ε) :
    ∃ k j : ℕ, |(((k : ℝ) * α - (j : ℝ) * β) - T)| < ε := by
  have : Fact (0 < β) := ⟨hβ⟩
  -- the multiples of `α` return near `T` modulo `β` infinitely often
  have hcl : MapClusterPt (T : AddCircle β) Filter.atTop
      (fun k : ℕ => k • (α : AddCircle β)) :=
    ((mapClusterPt_atTop_nsmul_tfae (T : AddCircle β) (α : AddCircle β)).out 1 4).mpr
      (AddCircle.denseRange_zsmul_coe_iff.mpr hirr _)
  have hnear := (QuotientAddGroup.isOpenMap_coe (N := AddSubgroup.zmultiples β)).image_mem_nhds
    (Metric.ball_mem_nhds T hε)
  obtain ⟨k, ⟨t, ht, hkt⟩, hk⟩ := ((hcl.frequently hnear).and_eventually
    (Filter.eventually_ge_atTop ⌈(T + ε) / α⌉₊)).exists
  rw [Metric.mem_ball, Real.dist_eq] at ht
  obtain ⟨j, hj⟩ : ∃ j : ℤ, j • β = -t + k • α :=
    AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hkt)
  rw [zsmul_eq_mul, nsmul_eq_mul] at hj
  have hkα : T + ε ≤ k * α := (div_le_iff₀ hα).mp (Nat.ceil_le.mp hk)
  have hj0 : 0 < (j : ℝ) := pos_of_mul_pos_left (by linarith [(abs_lt.mp ht).2]) hβ.le
  lift j to ℕ using by exact_mod_cast hj0.le
  refine ⟨k, j, ?_⟩
  rw [Int.cast_natCast] at hj
  rwa [hj, show k * α - (-t + k * α) = t by ring]

/-- Log ratio is irrational when powers never hit 1. -/
private theorem bq_log_irrational {A B : ℝ} (hA : 1 < A) (hB0 : 0 < B)
    (hB1 : B < 1)
    (H : ∀ k j : ℕ, A ^ k * B ^ j = 1 → k = 0 ∧ j = 0) :
    Irrational (Real.log A / (-Real.log B)) := by
  have hβ : (0 : ℝ) < -Real.log B := neg_pos.mpr (Real.log_neg hB0 hB1)
  rintro ⟨r, hr⟩
  have hrQ : 0 < r := Rat.cast_pos.mp (hr ▸ div_pos (Real.log_pos hA) hβ)
  have hnumR : ((r.num.toNat : ℕ) : ℝ) = (r.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_pos.mpr hrQ).le
  -- clear denominators and exponentiate to a unit relation
  rw [Rat.cast_def, ← hnumR, div_eq_div_iff (Nat.cast_ne_zero.mpr r.den_ne_zero) hβ.ne'] at hr
  have hApos : (0 : ℝ) < A ^ r.den := pow_pos (zero_lt_one.trans hA) _
  have hBpos : (0 : ℝ) < B ^ r.num.toNat := pow_pos hB0 _
  have hlog_eq : Real.log (A ^ r.den * B ^ r.num.toNat) = 0 := by
    rw [Real.log_mul hApos.ne' hBpos.ne', Real.log_pow, Real.log_pow]
    linarith
  exact r.den_ne_zero (H _ _ (Real.eq_one_of_pos_of_log_eq_zero (mul_pos hApos hBpos) hlog_eq)).1

/-- Density of A^k B^j in (0, ∞). -/
private theorem bq_dense_pow_mul_pow (A B : ℝ) (hA : 1 < A)
    (hB0 : 0 < B) (hB1 : B < 1)
    (H : ∀ k j : ℕ, A ^ k * B ^ j = 1 → k = 0 ∧ j = 0)
    (t ε : ℝ) (ht : 0 < t) (hε : 0 < ε) :
    ∃ k j : ℕ, |A ^ k * B ^ j - t| < ε := by
  have hA0 : (0 : ℝ) < A := by linarith [hA]
  have hα : (0 : ℝ) < Real.log A := Real.log_pos hA
  have hβ : (0 : ℝ) < -Real.log B := by
    have h := Real.log_neg hB0 hB1
    linarith [h]
  have hirr := bq_log_irrational hA hB0 hB1 H
  -- continuity of exp at log t
  have hca : ContinuousAt Real.exp (Real.log t) :=
    Real.continuous_exp.continuousAt (x := Real.log t)
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp hca ε hε
  obtain ⟨k, j, hkj⟩ :=
    bq_additive_dense hα hβ hirr (Real.log t) δ hδ
  have hexp_eq : A ^ k * B ^ j
      = Real.exp ((k : ℝ) * Real.log A - (j : ℝ) * (-Real.log B)) := by
    have eA : A ^ k = Real.exp ((k : ℝ) * Real.log A) := by
      rw [Real.exp_nat_mul, Real.exp_log hA0]
    have eB : B ^ j = Real.exp ((j : ℝ) * Real.log B) := by
      rw [Real.exp_nat_mul, Real.exp_log hB0]
    have eB2 : Real.exp ((j : ℝ) * Real.log B)
        = Real.exp (-((j : ℝ) * (-Real.log B))) := by congr 1; ring
    rw [eA, eB, eB2, ← Real.exp_add]
    congr 1
  have hdist : dist ((k : ℝ) * Real.log A - (j : ℝ) * (-Real.log B))
      (Real.log t) < δ := by
    rwa [Real.dist_eq]
  have himg := hcont hdist
  rw [Real.dist_eq, Real.exp_log ht] at himg
  exact ⟨k, j, by rwa [hexp_eq]⟩

/-- No multiplicative relation between c and q for n ≥ 3. -/
private theorem bq_no_unit_relation_simplex {n : ℕ} (hn : 3 ≤ n) (k j : ℕ)
    (h : (Real.sqrt (2 * ((n : ℝ) + 1) / (n : ℝ))) ^ k * ((2 : ℝ) / (n : ℝ)) ^ j
      = 1) :
    k = 0 ∧ j = 0 := by
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnR : (n : ℝ) ≠ 0 := ne_of_gt hnPos
  -- square the relation
  have hsq := bq_sq_unit_relation (by positivity) h
  rw [show ((2 : ℝ) / (n : ℝ)) ^ 2 = 4 / (n : ℝ) ^ 2 by
    rw [div_pow]
    norm_num] at hsq
  -- clear denominators to a Nat equation
  have hR : (2 : ℝ) ^ k * ((n : ℝ) + 1) ^ k * (4 : ℝ) ^ j
      = (n : ℝ) ^ (k + 2 * j) := by
    rw [div_pow, div_pow, div_mul_div_comm] at hsq
    have hden : (n : ℝ) ^ k * ((n : ℝ) ^ 2) ^ j ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hnR) (pow_ne_zero _ (pow_ne_zero _ hnR))
    have heq := (div_eq_one_iff_eq hden).mp hsq
    rw [mul_pow] at heq
    have hrhs : (n : ℝ) ^ k * ((n : ℝ) ^ 2) ^ j = (n : ℝ) ^ (k + 2 * j) := by
      rw [← pow_mul, ← pow_add]
    rw [hrhs] at heq
    exact heq
  -- cast to ℕ
  have hN : 2 ^ k * (n + 1) ^ k * 4 ^ j = n ^ (k + 2 * j) := by
    have hR2 := hR
    exact_mod_cast hR2
  -- (n+1)^k divides a power of n, hence equals 1
  have hdvd : (n + 1) ^ k ∣ n ^ (k + 2 * j) := by
    refine ⟨2 ^ k * 4 ^ j, ?_⟩
    rw [← hN]
    ring
  have hcop : Nat.Coprime (n + 1) n :=
    Nat.coprime_self_add_left.mpr ((Nat.coprime_one_left_iff n).mpr trivial)
  have hcop_pow : Nat.Coprime ((n + 1) ^ k) (n ^ (k + 2 * j)) :=
    hcop.pow _ _
  have hk1 : (n + 1) ^ k = 1 := hcop_pow.eq_one_of_dvd hdvd
  have hk0 : k = 0 := by
    rcases (Nat.pow_eq_one.mp hk1) with h | h
    · exfalso
      have : 1 < n + 1 := by omega
      omega
    · exact h
  subst hk0
  simp only [pow_zero, one_mul] at hN
  -- hN : 4 ^ j = n ^ (0 + 2 * j)
  have h4j : (4 : ℕ) ^ j = n ^ (2 * j) := by
    have h := hN
    simp only [zero_add] at h
    exact h
  have h42 : (4 : ℕ) ^ j = (n ^ 2) ^ j := by
    rw [← pow_mul]
    exact h4j
  by_cases hj : j = 0
  · exact ⟨rfl, hj⟩
  · exfalso
    have h4eq : (4 : ℕ) = n ^ 2 := Nat.pow_left_injective hj h42
    have hn2 : n = 2 := by
      have h22 : (2 : ℕ) ^ 2 = n ^ 2 := by rw [← h4eq]; norm_num
      exact Nat.pow_left_injective two_ne_zero h22.symm
    omega

/-- All c^k q^j preserved for n ≥ 3. -/
private theorem bq_pres_pow_of_three_le {n : ℕ} (hn : 3 ≤ n)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hf : ∀ x y, dist x y = 1 → dist (f x) (f y) = 1) :
    ∀ k j : ℕ, ∀ x y,
      dist x y
        = (Real.sqrt (2 * ((n : ℝ) + 1) / (n : ℝ))) ^ k * ((2 : ℝ) / (n : ℝ)) ^ j →
      dist (f x) (f y)
        = (Real.sqrt (2 * ((n : ℝ) + 1) / (n : ℝ))) ^ k * ((2 : ℝ) / (n : ℝ)) ^ j := by
  have hn2 : 2 ≤ n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨hc1, hq0, hq1⟩ := bq_cq_bounds hn
  set c : ℝ := Real.sqrt (2 * ((n : ℝ) + 1) / (n : ℝ)) with hc_def
  set q : ℝ := (2 : ℝ) / (n : ℝ) with hq_def
  have hc0 : (0 : ℝ) < c := by linarith [hc1]
  have hXpos : (0 : ℝ) < 2 * ((n : ℝ) + 1) / (n : ℝ) :=
    div_pos (by linarith [hnPos]) hnPos
  have hcsq : c ^ 2 = 2 * ((n : ℝ) + 1) / (n : ℝ) := by
    rw [hc_def]
    exact Real.sq_sqrt hXpos.le
  have Hrel : ∀ k j : ℕ, c ^ k * q ^ j = 1 → k = 0 ∧ j = 0 := by
    intro k j h
    exact bq_no_unit_relation_simplex hn k j h
  -- Step 1: Pres (c^k)
  have step1 : ∀ k x y, dist x y = c ^ k → dist (f x) (f y) = c ^ k := by
    simpa only [mul_one] using bq_pres_pow_mul f hc0 one_pos (bq_pres_mul_c hn2 f) hf
  -- Step 2: WPres (q*d) from Pres d and Pres (c*d)
  have step2 : ∀ d : ℝ, 0 < d →
      (∀ x y, dist x y = d → dist (f x) (f y) = d) →
      (∀ x y, dist x y = c * d → dist (f x) (f y) = c * d) →
      ∀ x y, dist x y = q * d → dist (f x) (f y) = q * d ∨ f x = f y := by
    intro d hd hPd hPcd x y hxy
    have hcd : (0 : ℝ) < c * d := mul_pos hc0 hd
    have hqd : (0 : ℝ) < q * d := mul_pos hq0 hd
    have hformula : (q * d) ^ 2
        = 4 * d ^ 2 - 2 * (c * d) ^ 2 * ((n : ℝ) - 1) / (n : ℝ) := by
      rw [hq_def, mul_pow, mul_pow, hcsq]
      have hnR : (n : ℝ) ≠ 0 := ne_of_gt hnPos
      field_simp
      ring
    exact bq_wpres_of_regular_simplex hn2 f d (c * d) (q * d) hcd hqd hd
      hformula hPd hPcd x y hxy
  -- the same step for d = c^k q^j
  have step2' : ∀ j k : ℕ,
      (∀ x y, dist x y = c ^ k * q ^ j → dist (f x) (f y) = c ^ k * q ^ j) →
      (∀ x y, dist x y = c ^ (k + 1) * q ^ j → dist (f x) (f y) = c ^ (k + 1) * q ^ j) →
      ∀ x y, dist x y = c ^ k * q ^ (j + 1) →
        dist (f x) (f y) = c ^ k * q ^ (j + 1) ∨ f x = f y := by
    intro j k hPd hPcd
    rw [pow_succ', mul_assoc] at hPcd
    rw [pow_succ', mul_left_comm]
    exact step2 _ (mul_pos (pow_pos hc0 _) (pow_pos hq0 _)) hPd hPcd
  -- Step 3: bounded induction
  have step3 : ∀ j k, c ^ k * q ^ j ≥ 1 / 2 →
      ∀ x y, dist x y = c ^ k * q ^ j → dist (f x) (f y) = c ^ k * q ^ j := by
    intro j
    induction j with
    | zero =>
      intro k _ x y hxy
      simp only [pow_zero, mul_one] at hxy ⊢
      exact step1 k x y hxy
    | succ j ih =>
      intro k hk x y hxy
      have hqj : (0 : ℝ) < q ^ j := pow_pos hq0 _
      have hck : (0 : ℝ) < c ^ k := pow_pos hc0 _
      have hpos0 : (0 : ℝ) < c ^ k * q ^ j := mul_pos hck hqj
      have hge1 : c ^ k * q ^ j ≥ 1 / 2 := by
        have e : c ^ k * q ^ (j + 1) = (c ^ k * q ^ j) * q := by
          rw [pow_succ]
          ring
        have hle : (c ^ k * q ^ j) * q ≤ (c ^ k * q ^ j) * 1 :=
          mul_le_mul_of_nonneg_left hq1.le hpos0.le
        rw [mul_one] at hle
        linarith [hk, e, hle]
      have hge2 : c ^ (k + 1) * q ^ j ≥ 1 / 2 := by
        have e : c ^ (k + 1) * q ^ j = c * (c ^ k * q ^ j) := by
          rw [pow_succ']
          ring
        have hle : (1 : ℝ) * (c ^ k * q ^ j) ≤ c * (c ^ k * q ^ j) :=
          mul_le_mul_of_nonneg_right hc1.le hpos0.le
        rw [one_mul] at hle
        linarith [hge1, e, hle]
      have h12 : (1 : ℝ) ≤ 2 * (c ^ k * q ^ (j + 1)) := by linarith [hk]
      have hne : (1 : ℝ) ≠ c ^ k * q ^ (j + 1) := by
        intro hcon
        have h0 := Hrel k (j + 1) hcon.symm
        omega
      exact bq_pres_of_wpres hn2 f (c ^ k * q ^ (j + 1)) 1 zero_lt_one h12
        hne (step2' j k (ih k hge1) (ih (k + 1) hge2)) hf x y hxy
  -- Step 4: injectivity
  have hinj : Function.Injective f := by
    intro x y hfeq
    by_contra hne
    have htp : (0 : ℝ) < dist x y := dist_pos.mpr hne
    set t : ℝ := dist x y with ht_def
    set M : ℝ := max 1 t with hM_def
    have hM1 : (1 : ℝ) ≤ M := le_max_left _ _
    have hMt : t ≤ M := le_max_right _ _
    obtain ⟨k1, j1, hu⟩ := bq_dense_pow_mul_pow c q hc1 hq0 hq1 Hrel
      (M + t / 4) (t / 4) (by linarith [hM1, htp]) (by linarith [htp])
    set u : ℝ := c ^ k1 * q ^ j1 with hu_def
    have huI : M < u ∧ u < M + t / 2 := by
      rw [abs_lt] at hu
      constructor <;> linarith [hu]
    obtain ⟨k2, j2, hu'⟩ := bq_dense_pow_mul_pow c q hc1 hq0 hq1 Hrel
      (M + 3 * t / 4) (t / 4) (by linarith [hM1, htp]) (by linarith [htp])
    set u' : ℝ := c ^ k2 * q ^ j2 with hu'_def
    have hu'I : M + t / 2 < u' ∧ u' < M + t := by
      rw [abs_lt] at hu'
      constructor <;> linarith [hu']
    have hPu : ∀ x y, dist x y = u → dist (f x) (f y) = u :=
      step3 j1 k1 (by linarith [huI.1, hM1])
    have hPu' : ∀ x y, dist x y = u' → dist (f x) (f y) = u' :=
      step3 j2 k2 (by linarith [hu'I.1, hM1])
    have hlo : |u - u'| ≤ dist x y := by
      rw [abs_le]
      constructor <;> linarith [huI, hu'I, ht_def, htp]
    have hhi : dist x y ≤ u + u' := by
      have : M < u + u' := by linarith [huI.1, hu'I.1]
      linarith [this, hMt, ht_def]
    obtain ⟨z, hzx, hzy⟩ := bq_sphere_inter_nonempty hn2 u u'
      (by linarith [huI.1, hM1]) x y hlo hhi
    have h1 := hPu x z hzx
    have h2 := hPu' y z hzy
    rw [← hfeq] at h2
    linarith [h1, h2, huI, hu'I]
  -- Step 5: full induction via injectivity
  have key : ∀ j k, ∀ x y, dist x y = c ^ k * q ^ j →
      dist (f x) (f y) = c ^ k * q ^ j := by
    intro j
    induction j with
    | zero =>
      intro k x y hxy
      simp only [pow_zero, mul_one] at hxy ⊢
      exact step1 k x y hxy
    | succ j ih =>
      intro k x y hxy
      rcases step2' j k (ih k) (ih (k + 1)) x y hxy with h | h
      · exact h
      · exfalso
        rw [hinj h, dist_self] at hxy
        exact (mul_pos (pow_pos hc0 k) (pow_pos hq0 (j + 1))).ne hxy
  intro k j x y hxy
  exact key j k x y hxy

/-- Growth by `√3` on the plane, from `bq_pres_mul_c` with `n = 2`. -/
private theorem bq_pres_mul_sqrt3_fin2
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (e : ℝ) (he : 0 < e)
    (h : ∀ x y, dist x y = e → dist (f x) (f y) = e) :
    ∀ x y, dist x y = Real.sqrt 3 * e → dist (f x) (f y) = Real.sqrt 3 * e := by
  have hn2 : (2 : ℕ) ≤ 2 := by norm_num
  have hstep := bq_pres_mul_c hn2 f e he h
  have hc : Real.sqrt (2 * ((((2 : ℕ)) : ℝ) + 1) / ((((2 : ℕ)) : ℝ))) = Real.sqrt 3 := by
    congr 1
    norm_num
  rwa [hc] at hstep

/-- 1 < √(11/3) and 0 < 1/√3 < 1. -/
private theorem bq_kite_bounds :
    (1 : ℝ) < Real.sqrt (11 / 3) ∧ 0 < 1 / Real.sqrt 3 ∧ 1 / Real.sqrt 3 < 1 := by
  refine ⟨?_, by positivity, (div_lt_one (by positivity)).mpr ?_⟩ <;>
    exact (Real.lt_sqrt zero_le_one).mpr (by norm_num)

/-- All `√(11/3)^k (1/√3)^j` preserved on the plane. -/
private theorem bq_pres_pow_of_eq_two
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hf : ∀ x y, dist x y = 1 → dist (f x) (f y) = 1) :
    ∀ k j : ℕ, ∀ x y,
      dist x y = (Real.sqrt (11 / 3)) ^ k * (1 / Real.sqrt 3) ^ j →
      dist (f x) (f y) = (Real.sqrt (11 / 3)) ^ k * (1 / Real.sqrt 3) ^ j := by
  obtain ⟨hA1, hBpos, hBlt1⟩ := bq_kite_bounds
  set A : ℝ := Real.sqrt (11 / 3) with hA_def
  set B : ℝ := 1 / Real.sqrt 3 with hB_def
  have h3pos : (0 : ℝ) < 3 := by norm_num
  have h3nn : (0 : ℝ) ≤ 3 := le_of_lt h3pos
  have hsqrt3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr h3pos
  have hsqrt3ne : Real.sqrt 3 ≠ 0 := ne_of_gt hsqrt3pos
  have hsqrt3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt h3nn
  have hApos : (0 : ℝ) < A := zero_lt_one.trans hA1
  have hAsq : A ^ 2 = 11 / 3 := by
    rw [hA_def]
    exact Real.sq_sqrt (by norm_num)
  have hBsq : B ^ 2 = 1 / 3 := by
    rw [hB_def, div_pow, one_pow, hsqrt3sq]
  -- Step (ii): growth by √(11/3) via the asymmetric kite
  have stepA : ∀ d : ℝ, 0 < d → (∀ x y, dist x y = d → dist (f x) (f y) = d) →
      ∀ x y, dist x y = A * d → dist (f x) (f y) = A * d := by
    intro d hd hPd
    have hPsqrt := bq_pres_mul_sqrt3_fin2 f d hd hPd
    have hw : ∀ x y, dist x y = A * d →
        dist (f x) (f y) = A * d ∨ f x = f y := by
      intro x y hxy_t
      have htpos : (0 : ℝ) < A * d := mul_pos hApos hd
      have hne_xy : x ≠ y := by
        intro hcon
        rw [hcon, dist_self] at hxy_t
        linarith
      set σ : ℝ := -d / (2 * Real.sqrt 3) with hσ_def
      set τ : ℝ := 5 * d / (2 * Real.sqrt 3) with hτ_def
      obtain ⟨p, q, hpq_dist, hxp, hyp, hxq, hyq⟩ :=
        bq_exists_kite_config (by norm_num : 2 ≤ 2) x y hne_xy σ τ
      have hAsq_d : (A * d) ^ 2 / 4 = 11 * d ^ 2 / 12 := by
        rw [mul_pow, hAsq]; ring
      have hσsq : σ ^ 2 = d ^ 2 / 12 := by
        rw [hσ_def, div_pow, mul_pow, hsqrt3sq]; ring
      have hτsq : τ ^ 2 = 25 * d ^ 2 / 12 := by
        rw [hτ_def, div_pow, mul_pow, mul_pow, hsqrt3sq]; ring
      have hsqrt3d : (Real.sqrt 3 * d) ^ 2 = 3 * d ^ 2 := by
        rw [mul_pow, hsqrt3sq]
      rw [hxy_t, hAsq_d, hσsq] at hxp
      rw [hxy_t, hAsq_d, hσsq] at hyp
      rw [hxy_t, hAsq_d, hτsq] at hxq
      rw [hxy_t, hAsq_d, hτsq] at hyq
      have hnn : (0 : ℝ) ≤ Real.sqrt 3 * d := mul_nonneg (Real.sqrt_nonneg _) hd.le
      have hxp_d : dist x p = d := (sq_eq_sq₀ dist_nonneg hd.le).mp (by linarith)
      have hyp_d : dist y p = d := (sq_eq_sq₀ dist_nonneg hd.le).mp (by linarith)
      have hxq_d : dist x q = Real.sqrt 3 * d := (sq_eq_sq₀ dist_nonneg hnn).mp (by linarith)
      have hyq_d : dist y q = Real.sqrt 3 * d := (sq_eq_sq₀ dist_nonneg hnn).mp (by linarith)
      have hdiff : σ - τ = -(Real.sqrt 3 * d) := by
        have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt h3nn
        have h2s : (2 : ℝ) * Real.sqrt 3 ≠ 0 :=
          mul_ne_zero (by norm_num) hsqrt3ne
        rw [hσ_def, hτ_def, ← sub_div, div_eq_iff h2s]
        linear_combination 2 * d * h3
      have hστ : |σ - τ| = Real.sqrt 3 * d := by
        rw [hdiff, abs_neg, abs_of_pos (mul_pos hsqrt3pos hd)]
      have hpq_sqrt : dist p q = Real.sqrt 3 * d := by
        rw [hpq_dist, hστ]
      have hfpq : f p ≠ f q := by
        have h1 := hPsqrt p q hpq_sqrt
        intro hcon
        rw [hcon, dist_self] at h1
        have hpos : (0 : ℝ) < Real.sqrt 3 * d := mul_pos hsqrt3pos hd
        linarith
      have himg1 : dist (f x) (f p) = dist (f y) (f p) := by
        rw [hPd x p hxp_d, hPd y p hyp_d]
      have himg2 : dist (f x) (f q) = dist (f y) (f q) := by
        rw [hPsqrt x q hxq_d, hPsqrt y q hyq_d]
      have hN5 := bq_planar_kite_dichotomy (f p) (f q) (f x) (f y) hfpq himg1 himg2
      rcases hN5 with h | h
      · exact Or.inr h
      · left
        have e1 : dist (f x) (f p) = d := hPd x p hxp_d
        have e2 : dist (f x) (f q) = Real.sqrt 3 * d := hPsqrt x q hxq_d
        have e3 : dist (f p) (f q) = Real.sqrt 3 * d := hPsqrt p q hpq_sqrt
        rw [e1, e2, e3, hsqrt3d] at h
        have hX : d ^ 2 - 3 * d ^ 2 + 3 * d ^ 2 = d ^ 2 := by ring
        rw [hX] at h
        have hdne : d ≠ 0 := ne_of_gt hd
        have h3d : (3 : ℝ) * d ^ 2 ≠ 0 :=
          mul_ne_zero (by norm_num) (pow_ne_zero 2 hdne)
        have hY : (d ^ 2) ^ 2 / (3 * d ^ 2) = d ^ 2 / 3 := by
          field_simp
        rw [hY] at h
        have ht2 : dist (f x) (f y) ^ 2 = (A * d) ^ 2 := by
          have eA : (A * d) ^ 2 = 11 * d ^ 2 / 3 := by
            rw [mul_pow, hAsq]; ring
          rw [eA]; linarith [h]
        exact (pow_left_inj₀ dist_nonneg htpos.le two_ne_zero).mp ht2
    exact bq_pres_mul_of_wpres le_rfl f hd (by linarith) hA1.ne' hw hPd
  -- Step (iii): shrinking by √3 via the simplex step
  have stepB : ∀ d : ℝ, 0 < d → (∀ x y, dist x y = d → dist (f x) (f y) = d) →
      ∀ x y, dist x y = B * d → dist (f x) (f y) = B * d := by
    intro d hd hPd
    have hAd : (0 : ℝ) < A * d := mul_pos hApos hd
    have hBd : (0 : ℝ) < B * d := mul_pos hBpos hd
    have hPAd := stepA d hd hPd
    have hformula : (B * d) ^ 2
        = 4 * d ^ 2 - 2 * (A * d) ^ 2 * (((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ) := by
      rw [mul_pow, mul_pow, hAsq, hBsq]
      push_cast
      ring
    have hB2 : (1 : ℝ) ≤ 2 * B := by
      rw [hB_def, mul_one_div, one_le_div hsqrt3pos]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    exact bq_pres_mul_of_wpres le_rfl f hd hB2 hBlt1.ne
      (bq_wpres_of_regular_simplex le_rfl f d (A * d) (B * d) hAd hBd hd hformula hPd hPAd) hPd
  -- iterate stepB, then stepA
  intro k j
  simpa only [mul_one] using bq_pres_pow_mul f hApos (mul_pos (pow_pos hBpos j) one_pos) stepA
    (bq_pres_pow_mul f hBpos one_pos stepB hf j) k

/-- Density of preserved distances. -/
private theorem bq_dense_nonneg_preserved {n : ℕ} (hn : 2 ≤ n)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hf : ∀ x y : EuclideanSpace ℝ (Fin n), dist x y = 1 → dist (f x) (f y) = 1) :
    ∀ t : ℝ, 0 ≤ t →
      t ∈ closure {s : ℝ | 0 ≤ s ∧ ∀ x y, dist x y = s → dist (f x) (f y) = s} := by
  -- general closure argument from density of `A^k B^j` values
  have closure_of_dense : ∀ (A B : ℝ), 1 < A → 0 < B → B < 1 →
      (∀ k j : ℕ, A ^ k * B ^ j = 1 → k = 0 ∧ j = 0) →
      (∀ k j : ℕ, ∀ x y, dist x y = A ^ k * B ^ j →
        dist (f x) (f y) = A ^ k * B ^ j) →
      ∀ t : ℝ, 0 ≤ t →
        t ∈ closure
          {s : ℝ | 0 ≤ s ∧ ∀ x y, dist x y = s → dist (f x) (f y) = s} := by
    intro A B hA hB0 hB1 Hrel hpres t ht
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hnn : ∀ k j : ℕ, (0 : ℝ) ≤ A ^ k * B ^ j :=
      fun k j => mul_nonneg (pow_nonneg (le_of_lt (lt_trans zero_lt_one hA)) _)
        (pow_nonneg hB0.le _)
    rcases eq_or_lt_of_le ht with h0 | hpos
    · -- target `0`: find a small positive preserved value
      subst h0
      obtain ⟨k, j, hkj⟩ := bq_dense_pow_mul_pow A B hA hB0 hB1 Hrel
        (ε / 2) (ε / 2) (by linarith) (by linarith)
      refine ⟨A ^ k * B ^ j, ⟨hnn k j, hpres k j⟩, ?_⟩
      have h2 := abs_lt.mp hkj
      have hpos2 : (0 : ℝ) < A ^ k * B ^ j := by linarith [h2.1]
      rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos hpos2]
      linarith [h2.2]
    · -- positive target: approximate directly
      obtain ⟨k, j, hkj⟩ := bq_dense_pow_mul_pow A B hA hB0 hB1 Hrel
        t ε hpos hε
      refine ⟨A ^ k * B ^ j, ⟨hnn k j, hpres k j⟩, ?_⟩
      rw [Real.dist_eq, abs_sub_comm]
      exact hkj
  rcases eq_or_lt_of_le hn with h | h
  · -- `n = 2`: the asymmetric kite values
    subst h
    obtain ⟨hA, hB0, hB1⟩ := bq_kite_bounds
    have hpres := bq_pres_pow_of_eq_two f hf
    exact closure_of_dense _ _ hA hB0 hB1
      (fun k j h => bq_no_unit_relation_kite k j h) hpres
  · -- `3 ≤ n`: the simplex values
    have hn3 : 3 ≤ n := by omega
    obtain ⟨hc1, hq0, hq1⟩ := bq_cq_bounds hn3
    have hpres := bq_pres_pow_of_three_le hn3 f hf
    exact closure_of_dense _ _ hc1 hq0 hq1
      (fun k j h => bq_no_unit_relation_simplex hn3 k j h) hpres

section
namespace MathlibExt.Geometry.Euclidean.BeckmanQuarlesWanted

/--
**Beckman–Quarles theorem.** Let $n \ge 2$ and let $f : \mathbb{R}^n \to \mathbb{R}^n$ be a map of
$n$-dimensional real Euclidean space such that $\lVert f(x) - f(y) \rVert = 1$ whenever
$\lVert x - y \rVert = 1$. Then $f$ is an isometry, that is,
$\lVert f(x) - f(y) \rVert = \lVert x - y \rVert$ for all $x, y \in \mathbb{R}^n$.

Surjectivity of $f$ is neither assumed nor concluded.

Source: F. S. Beckman and D. A. Quarles Jr., On isometries of Euclidean spaces, Proc. Amer. Math.
Soc. 4 (1953) 810–815 original theorem; standard formulation for `ℝ^n, n ≥ 2`.

Proves `Wanted` entry `beckman_quarles`.
-/
theorem beckman_quarles
    {n : ℕ} (hn : 2 ≤ n)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hf : ∀ x y : EuclideanSpace ℝ (Fin n), dist x y = 1 → dist (f x) (f y) = 1) :
    Isometry f := by
  have hdense := bq_dense_nonneg_preserved hn f hf
  have hsmall : ∀ ε > 0, ∃ s, 0 < s ∧ s < ε ∧
      ∀ x y, dist x y = s → dist (f x) (f y) = s := by
    intro ε hε
    have hhalf : (0 : ℝ) < ε / 2 := by linarith
    have hmem := hdense (ε / 2) (le_of_lt hhalf)
    rw [Metric.mem_closure_iff] at hmem
    obtain ⟨s, hs, hclose⟩ := hmem (ε / 2) hhalf
    refine ⟨s, ?_, ?_, hs.2⟩
    · rcases eq_or_lt_of_le hs.1 with h0 | hpos
      · exfalso
        rw [← h0, Real.dist_eq, sub_zero, abs_of_pos hhalf] at hclose
        linarith [hclose]
      · exact hpos
    · rw [Real.dist_eq] at hclose
      have h2 := (abs_lt.mp hclose).1
      linarith [h2]
  exact bq_isometry_of_dense_preserved f
    (bq_continuous_of_small_preserved hn f hsmall) hdense

end MathlibExt.Geometry.Euclidean.BeckmanQuarlesWanted
end
