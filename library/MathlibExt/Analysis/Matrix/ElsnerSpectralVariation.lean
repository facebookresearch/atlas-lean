/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import MathlibExt.LinearAlgebra.Matrix.HadamardDeterminant

/-!
# Elsner's spectral variation bound

A characteristic polynomial bounds the distance to its roots from below. For the upper bound,
apply Hadamard's determinant inequality in an orthonormal basis containing an eigenvector of the
other matrix: on that vector the shifted matrix acts by the perturbation alone.
-/

public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma infDist_pow_le_norm_charpoly (A : Matrix n n ℂ) (z : ℂ) :
    Metric.infDist z (spectrum ℂ A) ^ Fintype.card n ≤ ‖A.charpoly.eval z‖ := by
  classical
  have hh := Multiset.prod_map_le_prod_map₀ (s := A.charpoly.roots)
    (fun _ => Metric.infDist z (spectrum ℂ A)) (fun w => ‖z - w‖)
    (fun _ _ => Metric.infDist_nonneg) (fun w hw => by
      rw [← dist_eq_norm]; apply Metric.infDist_le_dist_of_mem
      exact mem_spectrum_iff_isRoot_charpoly.mpr
        ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mp hw))
  rw [(IsAlgClosed.splits _).eval_eq_prod_roots_of_monic A.charpoly_monic, Multiset.norm_prod]
  simpa [Multiset.map_map, IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim,
    Function.comp_def] using hh

private lemma det_le_prod_norm_images (T : Matrix n n ℂ)
    (b : OrthonormalBasis (Fin (Fintype.card n)) ℂ (EuclideanSpace ℂ n)) :
    ‖T.det‖ ≤ ∏ i, ‖T.toEuclideanLin (b i)‖ := by
  let C := LinearMap.toMatrix b.toBasis b.toBasis T.toEuclideanLin
  have hc : C.det = T.det := (LinearMap.det_toMatrix b.toBasis _).trans (LinearMap.det_toLpLin 2 T)
  have hh := MathlibExt.LinearAlgebra.Matrix.HadamardDeterminant.hadamard_determinant_inequality
    C.transpose
  rw [Matrix.det_transpose, hc] at hh
  refine hh.trans_eq (prod_congr rfl fun i _ => ?_)
  rw [← b.repr.norm_map (T.toEuclideanLin (b i)), EuclideanSpace.norm_eq]
  simp [C, LinearMap.toMatrix_apply, Complex.sq_norm, OrthonormalBasis.coe_toBasis_repr_apply]

variable [Nonempty n]

private lemma norm_charpoly_le_of_mem_other_spectrum (A B : Matrix n n ℂ) {z : ℂ}
    (hz : z ∈ spectrum ℂ B) :
    ‖A.charpoly.eval z‖ ≤ (‖A‖ + ‖B‖) ^ (Fintype.card n - 1) * ‖A - B‖ := by
  classical
  let L := toEuclideanCLM (n := n) (𝕜 := ℂ)
  have hB : Module.End.HasEigenvalue B.toEuclideanLin z := by
    apply Module.End.hasEigenvalue_iff_mem_spectrum.mpr
    rwa [spectrum_toLpLin (A := B) 2]
  obtain ⟨x, hx⟩ := hB.exists_hasEigenvector
  let v : EuclideanSpace ℂ n := (‖x‖⁻¹ : ℂ) • x
  have hv : ‖v‖ = 1 := by simp [v, norm_smul, hx.2]
  have heig : L B v = z • v := by
    change B.toEuclideanLin v = _
    dsimp only [v]; rw [map_smul, Module.End.mem_eigenspace_iff.mp hx.1, smul_comm]
  let k : Fin (Fintype.card n) := ⟨0, Fintype.card_pos⟩
  let f : Fin (Fintype.card n) → EuclideanSpace ℂ n := fun _ => v
  have ho : Orthonormal ℂ (({k} : Set _).domRestrict f) :=
    orthonormal_subsingleton_iff.mpr (fun _ => hv)
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (by simp [finrank_euclideanSpace]) ho
  have hb₀ : b k = v := hb k (by simp)
  let T := algebraMap ℂ (Matrix n n ℂ) z - A
  have eval_eq : A.charpoly.eval z = T.det := eval_charpoly A z
  have applyT (y : EuclideanSpace ℂ n) : T.toEuclideanLin y = z • y - L A y := by
    change L (algebraMap ℂ (Matrix n n ℂ) z - A) y = _
    rw [map_sub, AlgHomClass.commutes L]; rfl
  -- The column belonging to the eigenvector has the sharper perturbation bound.
  have hk : ‖T.toEuclideanLin (b k)‖ ≤ ‖A - B‖ := by
    rw [hb₀, applyT, ← heig]
    change ‖(L B - L A) v‖ ≤ _
    rw [← map_sub, norm_sub_rev A B]
    simpa only [L, hv, mul_one, l2_opNorm_toEuclideanCLM] using (L (B - A)).le_opNorm v
  have hall (i : Fin (Fintype.card n)) : ‖T.toEuclideanLin (b i)‖ ≤ ‖A‖ + ‖B‖ := by
    rw [applyT]
    calc ‖z • b i - L A (b i)‖ ≤ ‖z • b i‖ + ‖L A (b i)‖ := norm_sub_le ..
      _ ≤ ‖z‖ * ‖b i‖ + ‖L A‖ * ‖b i‖ := by
        rw [norm_smul]; exact add_le_add le_rfl ((L A).le_opNorm _)
      _ ≤ ‖A‖ + ‖B‖ := by
        rw [b.orthonormal.norm_eq_one, mul_one, mul_one, add_comm]
        exact add_le_add (le_of_eq (l2_opNorm_toEuclideanCLM A)) (spectrum.norm_le_norm_of_mem hz)
  rw [eval_eq]
  refine (det_le_prod_norm_images T b).trans ?_
  rw [← prod_erase_mul _ _ (mem_univ k)]
  apply mul_le_mul _ hk (norm_nonneg _) (by positivity)
  calc ∏ i ∈ univ.erase k, ‖T.toEuclideanLin (b i)‖ ≤ ∏ _i ∈ univ.erase k, (‖A‖ + ‖B‖) :=
      prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hall i)
    _ = _ := by simp

/-- **Elsner's spectral variation bound.** For two complex $N\times N$ matrices $A,B$ of positive
size, the Hausdorff distance $d$ between their spectra satisfies
$d^N\le (\|A\|+\|B\|)^{N-1}\|A-B\|$, with the operator norm induced by the Euclidean norm.
Neither matrix is required to be normal or diagonalizable.

Source: O. F. Bandtlow and A. Güven, *Explicit upper bounds for the spectral distance of two trace
class operators*, Linear Algebra Appl. 466 (2015), 329–342
(https://doi.org/10.1016/j.laa.2014.10.008), read in arXiv:1510.05638v1, §1, pp. 1–2, equation (1)
(https://arxiv.org/pdf/1510.05638v1#page=2),
which attributes the finite-dimensional bound to Elsner. Here it is raised to the $N$th power. -/
theorem elsner_spectral_variation (A B : Matrix n n ℂ) :
    Metric.hausdorffDist (spectrum ℂ A) (spectrum ℂ B) ^ Fintype.card n ≤
      (‖A‖ + ‖B‖) ^ (Fintype.card n - 1) * ‖A - B‖ := by
  let R := (‖A‖ + ‖B‖) ^ (Fintype.card n - 1) * ‖A - B‖
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hn := (Fintype.card_pos (α := n)).ne'
  have root_le {x : ℝ} (hx : 0 ≤ x) (h : x ^ Fintype.card n ≤ R) :
      x ≤ R ^ ((Fintype.card n : ℝ)⁻¹) := by
    rw [← Real.pow_rpow_inv_natCast hx hn]
    exact Real.rpow_le_rpow (by positivity) h (by positivity)
  have hdist : Metric.hausdorffDist (spectrum ℂ A) (spectrum ℂ B) ≤
      R ^ ((Fintype.card n : ℝ)⁻¹) := by
    apply Metric.hausdorffDist_le_of_infDist (Real.rpow_nonneg hR _)
    · intro z hz; apply root_le Metric.infDist_nonneg
      simpa only [R, add_comm ‖B‖, norm_sub_rev B A] using
        (infDist_pow_le_norm_charpoly B z).trans (norm_charpoly_le_of_mem_other_spectrum B A hz)
    · intro z hz; exact root_le Metric.infDist_nonneg <|
        (infDist_pow_le_norm_charpoly A z).trans (norm_charpoly_le_of_mem_other_spectrum A B hz)
  exact (pow_le_pow_left₀ Metric.hausdorffDist_nonneg hdist _).trans_eq
    (Real.rpow_inv_natCast_pow hR hn)

end Matrix
