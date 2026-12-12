/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.Measurements.POVM
public import Mathlib.Analysis.Convex.Extreme
import QuantumInfo.ForMathlib.HermitianMat.Sqrt

/-!
# Extreme finite quantum measurements

Two criteria for a positive-operator-valued measurement to admit no nontrivial convex decomposition.

## i. Overview

Measurements have the same labelled finite outcome set and act on the same finite-dimensional
complex Hilbert space. Each effect is a positive semidefinite Hermitian matrix; their sum is the
identity. A tuple of Hermitian perturbations supported in the ranges of the effects preserves
positivity for small steps in both directions. For a nonzero real step the perturbed tuple remains
normalized precisely when the perturbations sum to zero.

## ii. Key results

* `POVM.mem_extremePoints_iff_supported`: a measurement is extreme exactly when the only supported
  zero-sum Hermitian tuple is zero.
* `POVM.mem_extremePoints_iff_linearIndependent_of_rank_one`: for rank-one effects this criterion
  is real linear independence of the effects.

## iii. Table of contents

* A. Supported perturbations of a single effect
* B. Decompositions of a measurement
* C. Extremality criteria

## iv. References

* G. M. D'Ariano, P. Lo Presti and P. Perinotti, *Classical randomness in quantum measurements*,
  J. Phys. A 38 (2005), 5979–5991, DOI 10.1088/0305-4470/38/26/010. See the version-specific
  locators in the theorem docstrings.
-/

open scoped BigOperators
open ComplexOrder

/-! ## A. Supported perturbations of a single effect -/

namespace HermitianMat

variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma conj_supportProj_of_support_le {A D : HermitianMat d ℂ}
    (hs : D.support ≤ A.support) : D.conj A.supportProj.mat = D := by
  have hk : D.support ≤ A.kerProj.ker := by simpa using hs
  have hz : A.kerProj.mat * D.mat = 0 := by
    apply (Matrix.toLpLin 2 2).injective
    rw [Matrix.toLpLin_mul_same, map_zero]
    exact LinearMap.range_le_ker_iff.mp hk
  have hl : A.supportProj.mat * D.mat = D.mat := by
    have h := congrArg (fun X : HermitianMat d ℂ => X.mat * D.mat) A.kerProj_add_supportProj
    simpa only [mat_add, add_mul, hz, zero_add, mat_one, one_mul] using h
  have hr : D.mat * A.supportProj.mat = D.mat := by
    simpa only [Matrix.conjTranspose_mul, conjTranspose_mat] using congrArg Matrix.conjTranspose hl
  apply HermitianMat.ext
  simpa only [conj_apply_mat, conjTranspose_mat, hl] using hr

private lemma one_add_smul_nonneg_of_abs_le (B : HermitianMat d ℂ) {s : ℝ}
    (hs : |s| ≤ 1 / (1 + ‖B‖)) : 0 ≤ 1 + s • B := by
  have hmul := (le_div_iff₀ (show 0 < 1 + ‖B‖ by positivity)).mp hs
  have hB : |s| * ‖B‖ ≤ 1 := by nlinarith [abs_nonneg s]
  have h : 0 ≤ B.cfc (fun x => 1 + s * x) := by
    apply (B.cfc_nonneg_iff _).2
    intro i
    have hi : |s * B.H.eigenvalues i| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (B.eigenvalue_norm_le i) (abs_nonneg s)).trans hB
    linarith [(abs_le.mp hi).1]
  simpa only [cfc_add_apply, cfc_const, cfc_const_mul_id, one_smul] using h

/-- A PSD matrix tolerates small Hermitian perturbations of either sign on its support. -/
private lemma small_perturb (A D : HermitianMat d ℂ) (hA : 0 ≤ A) (hs : D.support ≤ A.support) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 ≤ t → t ≤ ε → 0 ≤ A + t • D ∧ 0 ≤ A - t • D := by
  let R := A.cfc (fun x => (Real.sqrt x)⁻¹)
  let B := D.conj R.mat
  have hR : A.sqrt.mat * R.mat = A.supportProj.mat := by
    rw [sqrt, ← mat_cfc_mul_apply, supportProj_eq_cfc]
    apply congrArg HermitianMat.mat
    apply cfc_congr_of_nonneg hA
    intro x hx
    by_cases hx0 : x = 0
    · simp [hx0]
    · simp [hx0, (Real.sqrt_pos.2 (lt_of_le_of_ne hx (Ne.symm hx0))).ne']
  let L := conjLinear ℝ A.sqrt.mat
  have h1 : L 1 = A := by
    apply HermitianMat.ext
    simpa only [L, conjLinear_apply, conj_apply_mat, mat_one, mul_one, conjTranspose_mat]
      using sqrt_sq hA
  have hD : L B = D := by
    change (D.conj R.mat).conj A.sqrt.mat = D
    rw [conj_conj, hR]
    exact conj_supportProj_of_support_le hs
  have lift (s : ℝ) (h : |s| ≤ 1 / (1 + ‖B‖)) : 0 ≤ A + s • D := by
    have hp : 0 ≤ L (1 + s • B) := conj_nonneg _ (one_add_smul_nonneg_of_abs_le B h)
    simpa only [map_add, map_smul, h1, hD] using hp
  refine ⟨1 / (1 + ‖B‖), by positivity, fun t ht hε => ?_⟩
  have ht' : |t| ≤ 1 / (1 + ‖B‖) := by simpa only [abs_of_nonneg ht] using hε
  refine ⟨lift t ht', ?_⟩
  simpa only [neg_smul, ← sub_eq_add_neg] using lift (-t) (by rwa [abs_neg])

end HermitianMat

namespace HermitianMat

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- A Hermitian matrix supported on the support line of `A` is a real multiple of `A`. -/
private lemma exists_real_smul_of_support_le_finrank_one {A D : HermitianMat d ℂ}
    (h1 : Module.finrank ℂ A.support = 1) (hs : D.support ≤ A.support) :
    ∃ c : ℝ, D = c • A := by
  classical
  obtain ⟨v, hv, hspan⟩ := finrank_eq_one_iff'.mp h1
  have hv' : (v : EuclideanSpace ℂ d) ≠ 0 := fun h => hv (Subtype.ext h)
  -- The same generator is an eigenvector of every Hermitian matrix supported on this line.
  have scalar (B : HermitianMat d ℂ) (hB : B.support ≤ A.support) :
      ∃ b : ℝ, B.lin v = (b : ℂ) • (v : EuclideanSpace ℂ d) := by
    obtain ⟨z, hz⟩ := hspan ⟨B.lin v, hB ⟨v, rfl⟩⟩
    have he : B.lin v = z • (v : EuclideanSpace ℂ d) := (congrArg Subtype.val hz).symm
    have heig : Module.End.HasEigenvalue B.lin.toLinearMap z :=
      Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr he, hv'⟩
    obtain ⟨b, rfl⟩ := RCLike.conj_eq_iff_real.mp (B.isSymmetric.conj_eigenvalue_eq_self heig)
    exact ⟨b, he⟩
  obtain ⟨a, ha⟩ := scalar A le_rfl
  obtain ⟨b, hb⟩ := scalar D hs
  have ha0 : a ≠ 0 := by
    intro h
    have hk : (v : EuclideanSpace ℂ d) ∈ A.ker := by
      change A.lin v = 0
      simp [ha, h]
    rw [← A.support_orthogonal_eq_range] at hk
    exact hv' ((Submodule.disjoint_def.mp A.support.orthogonal_disjoint) _ v.property hk)
  refine ⟨b / a, HermitianMat.ext (Matrix.toEuclideanLin.injective ?_)⟩
  rw [mat_smul, ← Complex.coe_smul (b / a) A.mat, map_smul]
  apply LinearMap.ext
  intro x
  change D.lin x = ((b / a : ℝ) : ℂ) • A.lin x
  obtain ⟨y, hy, w, hw, rfl⟩ := A.support.exists_add_mem_mem_orthogonal x
  have hzA : A.lin w = 0 := (A.support_orthogonal_eq_range ▸ hw : w ∈ A.ker)
  have hzD : D.lin w = 0 := (D.support_orthogonal_eq_range ▸ Submodule.orthogonal_le hs hw :
    w ∈ D.ker)
  obtain ⟨t, ht⟩ := hspan ⟨y, hy⟩
  have hy' : t • (v : EuclideanSpace ℂ d) = y := congrArg Subtype.val ht
  rw [map_add, map_add, hzA, hzD, add_zero, add_zero, ← hy', map_smul, map_smul, ha, hb]
  simp only [smul_smul, Complex.ofReal_div]
  congr 1
  field_simp [Complex.ofReal_ne_zero.mpr ha0]

end HermitianMat

/-! ## B. Decompositions of a measurement -/

namespace POVM

variable {X d : Type*} [Fintype X] [Fintype d] [DecidableEq d]

private lemma extreme_of_no_perturb (P : POVM X d)
    (h : ∀ D : X → HermitianMat d ℂ, (∀ i, (D i).support ≤ (P.mats i).support) →
      ∑ i, D i = 0 → D = 0) :
    P.mats ∈ (Set.range (POVM.mats (X := X) (d := d))).extremePoints ℝ := by
  classical
  refine ⟨⟨P, rfl⟩, ?_⟩
  rintro _ ⟨Q, rfl⟩ _ ⟨R, rfl⟩ ⟨a, b, ha, hb, _, hab⟩
  have hs (i : X) : (Q.mats i - P.mats i).support ≤ (P.mats i).support := by
    have hi : a • Q.mats i + b • R.mats i = P.mats i := congrFun hab i
    have hPQ : (P.mats i).ker ≤ (Q.mats i).ker := by
      rw [← hi, HermitianMat.ker_add (smul_nonneg ha.le (Q.nonneg i))
        (smul_nonneg hb.le (R.nonneg i)), HermitianMat.ker_pos_smul _ ha.ne']
      exact inf_le_left
    have hk : (P.mats i).ker ≤ (Q.mats i - P.mats i).ker := by
      intro v hv
      rw [HermitianMat.mem_ker_iff_mulVec_zero, HermitianMat.mat_sub, Matrix.sub_mulVec,
        ((Q.mats i).mem_ker_iff_mulVec_zero v).mp (hPQ hv),
        ((P.mats i).mem_ker_iff_mulVec_zero v).mp hv, sub_self]
    rw [← HermitianMat.support_orthogonal_eq_range,
      ← HermitianMat.support_orthogonal_eq_range] at hk
    simpa only [Submodule.orthogonal_orthogonal] using Submodule.orthogonal_le hk
  have hz : Q.mats - P.mats = 0 := h _ hs (by
    change ∑ i, (Q.mats i - P.mats i) = 0
    rw [Finset.sum_sub_distrib, Q.normalized, P.normalized, sub_self])
  exact sub_eq_zero.mp hz

end POVM

namespace POVM

/-- A finite family of positive radii has a common positive lower bound,
including when the index type is empty. -/
private lemma exists_common_radius {X : Type*} [Finite X] (ε : X → ℝ)
    (hε : ∀ i, 0 < ε i) : ∃ t : ℝ, 0 < t ∧ ∀ i, t ≤ ε i := by
  classical
  let _ := Fintype.ofFinite X
  let s := insert 1 (Finset.univ.image ε)
  have hs : s.Nonempty := Finset.insert_nonempty ..
  have hpos (r : ℝ) (hr : r ∈ s) : 0 < r := by
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact zero_lt_one
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
      exact hε i
  refine ⟨s.min' hs, hpos _ (s.min'_mem hs), fun i ↦ s.min'_le _ ?_⟩
  exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem ε (Finset.mem_univ i))

/-- An extreme POVM admits no nonzero zero-sum perturbation that preserves
positivity in both directions for sufficiently small steps at each outcome. -/
private lemma perturbation_eq_zero_of_mem_extremePoints {X d : Type*}
    [Fintype X] [Fintype d] [DecidableEq d] (P : POVM X d)
    (h : P.mats ∈ (Set.range (POVM.mats (X := X) (d := d))).extremePoints ℝ)
    (D : X → HermitianMat d ℂ) (hsum : ∑ i, D i = 0)
    (bounds : ∀ i, ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 ≤ t → t ≤ ε →
      0 ≤ P.mats i + t • D i ∧ 0 ≤ P.mats i - t • D i) : D = 0 := by
  choose ε hε hb using bounds
  obtain ⟨t, ht, htε⟩ := exists_common_radius ε hε
  have hpert i := hb i t ht.le (htε i)
  let Q : POVM X d := {
    mats := P.mats + t • D
    nonneg := fun i ↦ (hpert i).1
    normalized := by
      change ∑ i, (P.mats i + t • D i) = 1
      rw [Finset.sum_add_distrib, ← Finset.smul_sum, hsum, smul_zero, add_zero, P.normalized] }
  let R : POVM X d := {
    mats := P.mats - t • D
    nonneg := fun i ↦ (hpert i).2
    normalized := by
      change ∑ i, (P.mats i - t • D i) = 1
      rw [Finset.sum_sub_distrib, ← Finset.smul_sum, hsum, smul_zero, sub_zero, P.normalized] }
  have hseg : P.mats ∈ openSegment ℝ Q.mats R.mats :=
    mem_openSegment_add_sub (𝕜 := ℝ) P.mats (t • D)
  have hQ : Q.mats = P.mats :=
    ((mem_extremePoints.mp h).2 Q.mats ⟨Q, rfl⟩ R.mats ⟨R, rfl⟩ hseg).1
  have hzero : t • D = 0 := by
    change P.mats + t • D = P.mats at hQ
    simpa using hQ
  exact (smul_eq_zero.mp hzero).resolve_left ht.ne'

end POVM

section

variable {X d : Type*} [Fintype X] [Fintype d] [DecidableEq d]

/-- Taking a real scalar multiple cannot enlarge the support of a Hermitian matrix. -/
private lemma HermitianMat.support_real_smul_le (A : HermitianMat d ℂ) (c : ℝ) :
    (c • A).support ≤ A.support := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [← HermitianMat.ker_orthogonal_eq_support, A.ker_pos_smul hc,
      A.ker_orthogonal_eq_support]

/-- A rank-one POVM admits no nonzero supported
zero-sum perturbation exactly when its effects are real-linearly independent. -/
private lemma POVM.supportCriterion_iff_linearIndependent_of_rankOne (P : POVM X d)
    (h1 : ∀ i, Module.finrank ℂ (P.mats i).support = 1) :
    (∀ D : X → HermitianMat d ℂ, (∀ i, (D i).support ≤ (P.mats i).support) →
      (∑ i, D i) = 0 → D = 0) ↔ LinearIndependent ℝ P.mats := by
  classical
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h c hsum i
    have hm : P.mats i ≠ 0 := by
      intro hz
      have hi := h1 i
      rw [hz, HermitianMat.support_zero, finrank_bot] at hi
      exact Nat.zero_ne_one hi
    have hzero := h (fun j ↦ c j • P.mats j)
      (fun j ↦ (P.mats j).support_real_smul_le (c j)) hsum
    have hi : c i • P.mats i = 0 := congrFun hzero i
    exact (smul_eq_zero.mp hi).resolve_right hm
  · intro h D hs hsum
    choose c hc using fun i ↦
      HermitianMat.exists_real_smul_of_support_le_finrank_one (h1 i) (hs i)
    have hcoeff := h c (by simpa only [← hc] using hsum)
    funext i
    rw [hc i, hcoeff i, zero_smul, Pi.zero_apply]

end

/-! ## C. Extremality criteria -/

namespace POVM

variable {X d : Type*} [Fintype X] [Fintype d] [DecidableEq d]

/-- **Extremality of a finite complex POVM.** Fix the outcome labels and the Hilbert space.
A measurement is extreme in the real convex set of all such effect tuples if and only if every
zero-sum family of Hermitian perturbations whose ranges lie in the corresponding effect ranges
is zero. A zero effect forces its perturbation to be zero; it need not be removed.

Source: G. M. D'Ariano, P. Lo Presti and P. Perinotti, *Classical randomness in quantum
measurements*, J. Phys. A 38 (2005), 5979–5991,
[DOI](https://doi.org/10.1088/0305-4470/38/26/010),
read in arXiv:quant-ph/0408115v2,
[§II, Theorem 1, (4), p. 3](https://arxiv.org/pdf/quant-ph/0408115v2#page=3).
They state the criterion for complex operators whose support and range lie in the support of
the effect. The Hermitian form of the criterion is proved here. -/
public theorem mem_extremePoints_iff_supported (P : POVM X d) :
    P.mats ∈ (Set.range (POVM.mats (X := X) (d := d))).extremePoints ℝ ↔
      ∀ D : X → HermitianMat d ℂ, (∀ i, (D i).support ≤ (P.mats i).support) →
        (∑ i, D i) = 0 → D = 0 := by
  refine ⟨?_, extreme_of_no_perturb P⟩
  intro h D hs hsum
  exact perturbation_eq_zero_of_mem_extremePoints P h D hsum
    (fun i => (P.mats i).small_perturb (D i) (P.nonneg i) (hs i))

/-- **Rank-one POVMs.** If each labelled effect has one-dimensional range, the measurement is
extreme exactly when its effects are linearly independent over the reals. This is independence
of the effects as Hermitian matrices, not of vectors generating their ranges. The one-dimensional
range hypothesis excludes zero effects.

Source: G. M. D'Ariano, P. Lo Presti and P. Perinotti, *Classical randomness in quantum
measurements*, J. Phys. A 38 (2005), 5979–5991,
[DOI](https://doi.org/10.1088/0305-4470/38/26/010),
read in arXiv:quant-ph/0408115v2,
[§II, Corollary 5, p. 4](https://arxiv.org/pdf/quant-ph/0408115v2#page=4).
They state linear independence of the effects; the form with real coefficients is proved here.
They obtain the corollary from their Theorem 2, which they identify with a result of
Parthasarathy (not read). -/
public theorem mem_extremePoints_iff_linearIndependent_of_rank_one (P : POVM X d)
    (h1 : ∀ i, Module.finrank ℂ (P.mats i).support = 1) :
    P.mats ∈ (Set.range (POVM.mats (X := X) (d := d))).extremePoints ℝ ↔
      LinearIndependent ℝ P.mats := by
  rw [P.mem_extremePoints_iff_supported]
  exact P.supportCriterion_iff_linearIndependent_of_rankOne h1

end POVM
