/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.RegularGrothendieckSteinberg

noncomputable section

open MathlibExt.LinearAlgebra.HermitianFlags
open MathlibExt.AlgebraicGeometry.RegularGrothendieckSteinberg
open WantedExt.AlgebraicGeometry.RegularGrothendieckSteinbergWanted

private def A : Mat 2 := !![2, 1; 0, 3]

private def eigenvalueThree : SpectralCover :=
  ⟨(⟨A, by norm_num [discriminant, A, Matrix.trace, Fin.sum_univ_two, Matrix.det_fin_two]⟩, 3),
    by norm_num [quadratic, A, Matrix.trace, Fin.sum_univ_two, Matrix.det_fin_two]⟩

/-- This regular matrix is genuinely outside the normal-matrix special case. -/
example : A * A.conjTranspose ≠ A.conjTranspose * A := by
  intro h
  have h00 := congrArg (fun M : Mat 2 => M 0 0) h
  norm_num [map_ofNat, A, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- The normalized Hermitian projector follows the non-orthogonal eigenline,
and differs from the raw algebraic spectral idempotent. -/
example : orthogonalProjector eigenvalueThree = !![1 / 2, 1 / 2; 1 / 2, 1 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [map_ofNat, orthogonalProjector, spectralIdempotent, eigenvalueThree, A,
      Matrix.mul_apply, Matrix.trace, Fin.sum_univ_two]

/-- The realized comparison sends the eigenvalue-`3` point of `A` to the flag whose rank-one
projector is that Hermitian projector. -/
example : (eigenlineSpectralRealization.homeomorphism.symm eigenvalueThree).val.2.val 1 =
    !![1 / 2, 1 / 2; 1 / 2, 1 / 2] := by
  rw [eigenlineSpectralRealization.inverse_projector]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [map_ofNat, orthogonalProjector, spectralIdempotent, eigenvalueThree, A,
      Matrix.mul_apply, Matrix.trace, Fin.sum_univ_two]

/-- Every point of the eigenline incidence over the eigenvalue `3` of `A` carries that projector:
the realized comparison is injective. -/
example (p : EigenIncidence) (hp : p.val.1 = eigenvalueThree) :
    p.val.2.val 1 = !![1 / 2, 1 / 2; 1 / 2, 1 / 2] := by
  have h := eigenlineSpectralRealization.homeomorphism.symm_apply_apply p
  rw [eigenlineSpectralRealization.forward, hp] at h
  rw [← h, eigenlineSpectralRealization.inverse_projector]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [map_ofNat, orthogonalProjector, spectralIdempotent, eigenvalueThree, A,
      Matrix.mul_apply, Matrix.trace, Fin.sum_univ_two]

/-- The Weyl involution built from the realized comparison moves that point to the eigenline
of the other eigenvalue `2`, the first coordinate axis. -/
example (p : EigenIncidence) (hp : p.val.1 = eigenvalueThree) :
    (eigenDeck eigenlineSpectralRealization p).val.2.val 1 = !![1, 0; 0, 0] := by
  rw [eigenDeck_projector, hp]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [map_ofNat, orthogonalProjector, spectralIdempotent, deck, eigenvalueThree, A,
      Matrix.mul_apply, Matrix.trace, Fin.sum_univ_two]
