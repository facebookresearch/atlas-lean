/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.MoorePenrose
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Algebra.Order.Star.Real
import MathlibExt.Analysis.Matrix.MoorePenroseSpectral
import Mathlib.Tactic.Linarith

/-! # The range of a parallel sum and the intersection projection

For a common output $y=Au=Bv$, the parallel sum maps $u + v$ to $y$. For orthogonal
projections the same vector $y$ is itself a preimage under each projection, so twice the
parallel sum fixes the intersection. Its symmetry identifies the orthogonal projection.
-/

public section

open LinearMap

namespace Matrix
namespace ParallelImage

variable {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}

private lemma symmetry_inv (hA : A.IsSymm) : A.moorePenrose.IsSymm := by
  classical
  rw [hA.moorePenrose_eq_spectralPseudoInverse]
  exact (isHermitian_spectralPseudoInverse A).isSymm

-- The residual after applying S†S lies in ker S, and hence is killed by B.
private lemma absorb (ha : A.PosSemidef) (hb : B.PosSemidef) :
    B * (A + B).moorePenrose * (A + B) = B := by
  let S := A + B
  apply Matrix.mulVec_injective; funext x
  let z := x - S.moorePenrose *ᵥ (S *ᵥ x)
  have hz : S *ᵥ z = 0 := by
    rw [show z = _ from rfl, mulVec_sub, mulVec_mulVec, mulVec_mulVec,
      (isMoorePenroseInverse_moorePenrose S).1, sub_self]
  have q := congrArg (fun t ↦ z ⬝ᵥ t) hz
  rw [show S = A + B from rfl, add_mulVec, dotProduct_add, dotProduct_zero] at q
  have qa : 0 ≤ z ⬝ᵥ A *ᵥ z := by simpa only [star_trivial] using ha.dotProduct_mulVec_nonneg z
  have qb : 0 ≤ z ⬝ᵥ B *ᵥ z := by simpa only [star_trivial] using hb.dotProduct_mulVec_nonneg z
  have bz : B *ᵥ z = 0 := hb.dotProduct_mulVec_zero_iff.mp (by simp only [star_trivial]; linarith)
  change B *ᵥ (x - S.moorePenrose *ᵥ (S *ᵥ x)) = 0 at bz
  rw [mulVec_sub, sub_eq_zero] at bz
  simpa only [← mulVec_mulVec] using bz.symm

private lemma identities (ha : A.PosSemidef) (hb : B.PosSemidef) :
    (A + B) * (A + B).moorePenrose * B = B ∧
      A * (A + B).moorePenrose * B = B * (A + B).moorePenrose * A := by
  let S := A + B
  let D := S.moorePenrose
  have hS : S.IsSymm := (ha.add hb).isHermitian.isSymm
  have hd : D.IsSymm := symmetry_inv hS
  have r : B * D * S = B := absorb ha hb
  have l : S * D * B = B := by
    simpa only [transpose_mul, hS.eq, hd.eq, hb.isHermitian.isSymm.eq, Matrix.mul_assoc] using
      congrArg transpose r
  refine ⟨l, ?_⟩
  change A * D * B = B * D * A
  change (A + B) * D * B = B at l
  change B * D * (A + B) = B at r
  rw [Matrix.add_mul, Matrix.add_mul] at l; rw [Matrix.mul_add] at r
  exact add_right_cancel (l.trans r.symm)

private lemma joint (ha : A.PosSemidef) (hb : B.PosSemidef) (u v y : ι → ℝ)
    (hu : A *ᵥ u = y) (hv : B *ᵥ v = y) :
    (A * (A + B).moorePenrose * B) *ᵥ (u + v) = y := by
  obtain ⟨l, e⟩ := identities ha hb
  let D := (A + B).moorePenrose
  have h₁ : (A * D * B) *ᵥ u = (B * D) *ᵥ y := by rw [e, ← mulVec_mulVec, hu]
  have h₂ : (A * D * B) *ᵥ v = (A * D) *ᵥ y := by rw [← mulVec_mulVec, hv]
  rw [mulVec_add, h₁, h₂, add_comm, ← add_mulVec, ← Matrix.add_mul, ← hv, mulVec_mulVec]
  exact congrArg (· *ᵥ v) l

end ParallelImage

/-- **Range of the parallel sum of positive semidefinite matrices.**
For real positive semidefinite matrices $A$ and $B$, the range of $A(A + B)^\dagger B$ is
exactly the intersection of their column spaces. This includes singular sums.

Source: W. N. Anderson, Jr. and R. J. Duffin, *Series and parallel addition of matrices*,
Journal of Mathematical Analysis and Applications 26 (1969), 576–594, abstract, p. 576,
doi:10.1016/0022-247X(69)90200-5
(https://www.sciencedirect.com/science/article/pii/0022247X69902005), for the range identity. -/
theorem range_parallelSum_eq_inf {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}
    (ha : A.PosSemidef) (hb : B.PosSemidef) :
    range (A * (A + B).moorePenrose * B).mulVecLin = range A.mulVecLin ⊓ range B.mulVecLin := by
  refine le_antisymm ?_ ?_
  · apply le_inf
    · rw [Matrix.mul_assoc, mulVecLin_mul]; exact range_comp_le_range ..
    · rw [(ParallelImage.identities ha hb).2, Matrix.mul_assoc, mulVecLin_mul]
      exact range_comp_le_range ..
  · rintro y ⟨⟨u, hu⟩, ⟨v, hv⟩⟩; exact ⟨u + v, ParallelImage.joint ha hb u v y hu hv⟩

/-- **Orthogonal projection onto an intersection from the parallel sum.**
For real orthogonal projection matrices $P,Q$, twice $P(P + Q)^\dagger Q$ acts on Euclidean
space as the orthogonal projection onto the intersection of their ranges. No commutation of
$P$ and $Q$ is required.

Source: W. N. Anderson, Jr. and R. J. Duffin, *Series and parallel addition of matrices*,
Journal of Mathematical Analysis and Applications 26 (1969), 576–594, abstract, p. 576,
doi:10.1016/0022-247X(69)90200-5
(https://www.sciencedirect.com/science/article/pii/0022247X69902005), for the projection
identity. -/
theorem twice_parallelSum_eq_starProjection_inf {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Q : Matrix ι ι ℝ} (hp : P.IsSymm) (hp₂ : P * P = P) (hq : Q.IsSymm) (hq₂ : Q * Q = Q) :
    ((2 : ℝ) • (P * (P + Q).moorePenrose * Q)).toEuclideanLin =
      ((range P.toEuclideanLin ⊓ range Q.toEuclideanLin).starProjection).toLinearMap := by
  classical
  have psd {R : Matrix ι ι ℝ} (hs : R.IsSymm) (hi : R * R = R) : R.PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial, hs.eq, hi] using
      posSemidef_conjTranspose_mul_self R
  have hP := psd hp hp₂
  have hQ := psd hq hq₂
  let D := (P + Q).moorePenrose
  let T := P * D * Q
  let K := range P.toEuclideanLin ⊓ range Q.toEuclideanLin
  have ht : T.IsSymm := by
    have hd : D.IsSymm := ParallelImage.symmetry_inv (hP.add hQ).isHermitian.isSymm
    change (P * D * Q)ᵀ = P * D * Q
    rw [transpose_mul, transpose_mul, hd.eq, hp.eq, hq.eq, ← Matrix.mul_assoc]
    exact (ParallelImage.identities hP hQ).2.symm
  have sym : (((2 : ℝ) • T).toEuclideanLin).IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr
    (isHermitian_iff_isSymm.mpr (by rw [Matrix.IsSymm, transpose_smul, ht.eq]))
  have raw : range T.mulVecLin = range P.mulVecLin ⊓ range Q.mulVecLin :=
    range_parallelSum_eq_inf hP hQ
  have member (x : EuclideanSpace ℝ ι) : T.toEuclideanLin x ∈ K := by
    have h := raw ▸ (mem_range_self T.mulVecLin (WithLp.ofLp x))
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h
    exact ⟨⟨WithLp.toLp 2 a, congrArg (WithLp.toLp 2) ha⟩,
      ⟨WithLp.toLp 2 b, congrArg (WithLp.toLp 2) hb⟩⟩
  have fix (y : EuclideanSpace ℝ ι) (hy : y ∈ K) : ((2 : ℝ) • T).toEuclideanLin y = y := by
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := hy
    have fixed {R : Matrix ι ι ℝ} (hi : R * R = R) (v) (hv : R.toEuclideanLin v = y) :
        R *ᵥ WithLp.ofLp y = WithLp.ofLp y := by
      have e : R *ᵥ WithLp.ofLp v = WithLp.ofLp y := congrArg WithLp.ofLp hv
      rw [← e, mulVec_mulVec, hi]
    have h := ParallelImage.joint hP hQ _ _ _ (fixed hp₂ u hu) (fixed hq₂ v hv)
    apply WithLp.ofLp_injective
    change ((2 : ℝ) • T) *ᵥ WithLp.ofLp y = WithLp.ofLp y
    simpa only [two_smul, add_mulVec, mulVec_add] using h
  ext1 x; symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · change ((2 : ℝ) • T).toEuclideanLin x ∈ K
    rw [map_smul, LinearMap.smul_apply]; exact K.smul_mem _ (member x)
  · intro y hy; rw [inner_sub_left, sym, fix y hy, sub_self]

end Matrix
