/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The real Moore–Penrose inverse

Every finite rectangular real matrix has a unique inverse satisfying the four Penrose equations.
The existence proof factors the matrix through a basis of its column space and uses invertible
Gram matrices for the two full-rank factors.

The four equations are from R. Penrose, *A generalized inverse for matrices* (1955).
The construction is adapted from an earlier formalization of N. Krislock and
H. Wolkowicz's paper *Explicit Sensor Network Localization using Semidefinite Representations and
Facial Reductions* (2010),
`FormalizedPapers/LinearAlgebra/KrislockWolkowicz2010/SensorNetworkLocalization/TwoCliqueReduction.lean`.
-/

public section

namespace Matrix

/-- `X` satisfies the four Penrose equations for `A`; these characterize the Moore–Penrose
inverse. -/
@[expose] def IsMoorePenroseInverse {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (X : Matrix κ ι ℝ) : Prop :=
  A * X * A = A ∧ X * A * X = X ∧ (A * X)ᵀ = A * X ∧ (X * A)ᵀ = X * A

private lemma injective_of_rank {ι κ : Type*} [Fintype κ]
    {A : Matrix ι κ ℝ} (hA : A.rank = Fintype.card κ) : Function.Injective A.mulVec := by
  change Function.Injective A.mulVecLin
  apply LinearMap.ker_eq_bot.mp
  apply Submodule.finrank_eq_zero.mp
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Matrix.finrank_range_mulVecLin, hA, Module.finrank_pi] at h
  omega

private lemma exists_leftInverse_isSymm {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι κ ℝ} (hA : Function.Injective A.mulVec) :
    ∃ X : Matrix κ ι ℝ, X * A = 1 ∧ (A * X)ᵀ = A * X := by
  classical
  have hg : (Aᵀ * A).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.conjTranspose_mul_self A hA
  have hi : (Aᵀ * A)⁻¹ * (Aᵀ * A) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hg.isUnit)
  let X := (Aᵀ * A)⁻¹ * Aᵀ
  have hx : X * A = 1 := by
    dsimp only [X]
    rw [Matrix.mul_assoc, hi]
  refine ⟨X, hx, ?_⟩
  dsimp only [X]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, Matrix.mul_assoc]

private lemma full_rank_factorization {ι κ : Type*} [Fintype κ]
    (A : Matrix ι κ ℝ) :
    ∃ R : Matrix ι (Fin A.rank) ℝ, ∃ C : Matrix (Fin A.rank) κ ℝ,
      R * C = A ∧ Function.Injective R.mulVec ∧ Function.Injective Cᵀ.mulVec := by
  classical
  let S := LinearMap.range A.mulVecLin
  have hs : Module.finrank ℝ S = A.rank := Matrix.finrank_range_mulVecLin A
  let b := (Module.finBasis ℝ S).reindex (finCongr hs)
  let f := S.subtype.comp b.equivFun.symm.toLinearMap
  let R := LinearMap.toMatrix' f
  have hf : R.mulVecLin = f := Matrix.toLin'_toMatrix' f
  have hR : Function.Injective R.mulVec := by
    change Function.Injective R.mulVecLin
    rw [hf]
    exact S.injective_subtype.comp b.equivFun.symm.injective
  let g := b.equivFun.toLinearMap.comp A.mulVecLin.rangeRestrict
  let C := LinearMap.toMatrix' g
  have hC : R * C = A := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro x
    simp [f, g]
  have hCt : Function.Injective Cᵀ.mulVec := by
    apply injective_of_rank
    rw [Matrix.rank_transpose]
    apply le_antisymm C.rank_le_card_height
    rw [Fintype.card_fin]
    calc
      A.rank = (R * C).rank := congrArg Matrix.rank hC.symm
      _ ≤ C.rank := Matrix.rank_mul_le_right R C
  exact ⟨R, C, hC, hR, hCt⟩

private lemma penrose_exists {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) : ∃ X, IsMoorePenroseInverse A X := by
  classical
  obtain ⟨R, C, hRC, hR, hC⟩ := full_rank_factorization A
  obtain ⟨L, hLR, hRL⟩ := exists_leftInverse_isSymm hR
  obtain ⟨N₀, hN₀C, hN₀⟩ := exists_leftInverse_isSymm hC
  let N := N₀ᵀ
  have hCN : C * N = 1 := by
    have hh := congrArg Matrix.transpose hN₀C
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] using hh
  have hNC : (N * C)ᵀ = N * C := by
    simpa only [N, Matrix.transpose_mul, Matrix.transpose_transpose] using hN₀.symm
  have hAX : A * (N * L) = R * L := by
    calc
      _ = (R * C) * (N * L) := congrArg (fun M => M * (N * L)) hRC.symm
      _ = R * (C * N) * L := by simp only [Matrix.mul_assoc]
      _ = R * L := by rw [hCN, Matrix.mul_one]
  have hXA : (N * L) * A = N * C := by
    calc
      _ = (N * L) * (R * C) := congrArg (fun M => (N * L) * M) hRC.symm
      _ = N * (L * R) * C := by simp only [Matrix.mul_assoc]
      _ = N * C := by rw [hLR, Matrix.mul_one]
  refine ⟨N * L, ?_, ?_, ?_, ?_⟩
  · rw [hAX]
    calc
      _ = (R * L) * (R * C) := congrArg (fun M => (R * L) * M) hRC.symm
      _ = R * (L * R) * C := by simp only [Matrix.mul_assoc]
      _ = R * C := by rw [hLR, Matrix.mul_one]
      _ = A := hRC
  · rw [hXA]
    calc
      _ = N * (C * N) * L := by simp only [Matrix.mul_assoc]
      _ = N * L := by rw [hCN, Matrix.mul_one]
  · rw [hAX, hRL]
  · rw [hXA, hNC]

private lemma symmetric_absorption {ι : Type*} [Fintype ι]
    {P Q : Matrix ι ι ℝ} (hP : Pᵀ = P) (hQ : Qᵀ = Q)
    (hPQ : P * Q = Q) (hQP : Q * P = P) : P = Q := by
  have ht := congrArg Matrix.transpose hPQ
  simpa only [Matrix.transpose_mul, hP, hQ, hQP] using ht

private lemma penrose_unique {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι κ ℝ} {X Y : Matrix κ ι ℝ}
    (hX : IsMoorePenroseInverse A X) (hY : IsMoorePenroseInverse A Y) : X = Y := by
  have hAX : A * X = A * Y := by
    apply symmetric_absorption hX.2.2.1 hY.2.2.1
    · rw [← Matrix.mul_assoc, hX.1]
    · rw [← Matrix.mul_assoc, hY.1]
  have hXA : X * A = Y * A := by
    have h1 : (X * A) * (Y * A) = X * A := by
      calc
        _ = X * (A * Y * A) := by simp only [Matrix.mul_assoc]
        _ = X * A := by rw [hY.1]
    have h2 : (Y * A) * (X * A) = Y * A := by
      calc
        _ = Y * (A * X * A) := by simp only [Matrix.mul_assoc]
        _ = Y * A := by rw [hX.1]
    have ht := congrArg Matrix.transpose h1
    simp only [Matrix.transpose_mul, hX.2.2.2, hY.2.2.2] at ht
    exact ht.symm.trans h2
  calc
    X = X * A * X := hX.2.1.symm
    _ = Y * A * X := by rw [hXA]
    _ = Y * (A * Y) := by rw [Matrix.mul_assoc, hAX]
    _ = Y := by rw [← Matrix.mul_assoc, hY.2.1]

/-- The Moore–Penrose inverse of a finite rectangular real matrix, characterized by the four
Penrose equations. -/
noncomputable def moorePenrose {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) : Matrix κ ι ℝ :=
  Classical.choose (penrose_exists A)

/-- The Moore–Penrose inverse satisfies the four Penrose equations. -/
theorem isMoorePenroseInverse_moorePenrose {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) : IsMoorePenroseInverse A (moorePenrose A) :=
  Classical.choose_spec (penrose_exists A)

/-- Any matrix satisfying the four Penrose equations for `A` is its Moore–Penrose inverse. -/
theorem IsMoorePenroseInverse.eq_moorePenrose {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι κ ℝ} {X : Matrix κ ι ℝ} (hX : IsMoorePenroseInverse A X) :
    X = moorePenrose A :=
  penrose_unique hX (isMoorePenroseInverse_moorePenrose A)

/-- The Moore–Penrose inverse of a rectangular zero matrix is zero. -/
@[simp]
theorem moorePenrose_zero {ι κ : Type*} [Fintype ι] [Fintype κ] :
    moorePenrose (0 : Matrix ι κ ℝ) = 0 :=
  (IsMoorePenroseInverse.eq_moorePenrose (X := 0) (A := (0 : Matrix ι κ ℝ))
    (by simp [IsMoorePenroseInverse])).symm

/-- For a unit square matrix, the Moore–Penrose inverse is the usual matrix inverse. -/
theorem moorePenrose_eq_inv_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A) : moorePenrose A = A⁻¹ := by
  have hdet := (isUnit_iff_isUnit_det A).mp hA
  have hleft := nonsing_inv_mul A hdet
  have hright := mul_nonsing_inv A hdet
  have h : IsMoorePenroseInverse A A⁻¹ := by simp [IsMoorePenroseInverse, hleft, hright]
  exact h.eq_moorePenrose.symm

end Matrix
