/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Oppenheim's inequality for real positive semidefinite matrices

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
the `oppenheim_inequality` statement below is taken from leanprover/lean-eval
at commit 38361be884302c7edce1908c4aef8296eb2cb27e, module
`LeanEval.LinearAlgebra.Oppenheim` (manifest
`manifests/problems/oppenheim_inequality.toml`, rev 1, submitter Kim Morrison,
status archived), distributed under the Apache License, Version 2.0. lean-eval
ships no `NOTICE` file. Changes made: replaced the benchmark imports and
`Batteries.Util.ProofWanted` `theorem_wanted` marker with narrow imports and a
proved `public theorem`, kept the declaration in the
`MathlibExt.Algebra.OppenheimWanted.LinearAlgebra` namespace, and updated the
docstrings to match ATLAS citation conventions. The mathematical statement is
unchanged.
-/
module

public import Mathlib.Analysis.Matrix.Order
import MathlibExt.LinearAlgebra.Matrix.OppenheimDeterminant

/-!
# Oppenheim's inequality for real positive semidefinite matrices

Proves `MathlibExt.Algebra.OppenheimWanted.LinearAlgebra.oppenheim_inequality`
for real positive semidefinite matrices by complexifying both factors via
`Matrix.map Complex.ofReal`, applying
`Matrix.PosSemidef.oppenheim_det_hadamard` over `ℂ`, and pulling the resulting
determinant inequality back to `ℝ`.

## References

* [A. Oppenheim, *Inequalities connected with definite Hermitian forms*
  (pp. 114–119)][oppenheim1930inequalities] (not read; unverified)
-/

namespace MathlibExt.Algebra.OppenheimWanted
namespace LinearAlgebra

open scoped MatrixOrder Matrix ComplexOrder

private lemma posSemidef_map_ofReal {n : Type*} [Finite n]
    {M : Matrix n n ℝ} (hM : M.PosSemidef) :
    (M.map Complex.ofReal).PosSemidef := by
  let _ := Fintype.ofFinite n
  have hsym (i j : n) : M j i = M i j := by
    simpa [Matrix.conjTranspose_apply] using
      congr_fun (congr_fun hM.isHermitian i) j
  have hH : (M.map Complex.ofReal).IsHermitian := by
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.map_apply, hsym i j]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun z ↦ ?_
  let u : n → ℝ := fun i ↦ (z i).re
  let v : n → ℝ := fun i ↦ (z i).im
  have hre : (star z ⬝ᵥ (M.map Complex.ofReal) *ᵥ z).re =
      u ⬝ᵥ M *ᵥ u + v ⬝ᵥ M *ᵥ v := by
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply,
      Complex.star_def, Complex.re_sum, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
      u, v, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have him : (star z ⬝ᵥ (M.map Complex.ofReal) *ᵥ z).im = 0 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply,
      Complex.star_def, Complex.im_sum, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Finset.mul_sum]
    have hsplit : ∑ i, ∑ j,
        ((z i).re * (M i j * (z j).im) + -(z i).im * (M i j * (z j).re)) =
        (∑ i, ∑ j, (z i).re * M i j * (z j).im) -
        ∑ i, ∑ j, (z i).im * M i j * (z j).re := by
      simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    calc
      _ = ∑ i, ∑ j,
          ((z i).re * (M i j * (z j).im) + -(z i).im * (M i j * (z j).re)) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      _ = (∑ i, ∑ j, (z i).re * M i j * (z j).im) -
          ∑ i, ∑ j, (z i).im * M i j * (z j).re := hsplit
      _ = 0 := by
        rw [sub_eq_zero, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hsym i j]
        ring
  rw [Complex.nonneg_iff]
  exact ⟨hre.symm ▸ add_nonneg (hM.dotProduct_mulVec_nonneg u)
    (hM.dotProduct_mulVec_nonneg v), him.symm⟩

/-- **Oppenheim's inequality (1930).** For real positive semidefinite matrices
`A` and `B` indexed by the same finite type `n`, the determinant of their
Hadamard (entrywise) product satisfies `det(A) · ∏ᵢ B_{ii} ≤ det(A ⊙ B)`, a
determinant bound in the same setting as the Schur product theorem.

Source: [A. Oppenheim, *Inequalities connected with definite Hermitian forms*
(pp. 114–119)][oppenheim1930inequalities] (not read; unverified). The reduction
from real positive semidefinite matrices to the complex theorem
`Matrix.PosSemidef.oppenheim_det_hadamard` via complexification is derived here. -/
public theorem oppenheim_inequality
    {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    A.det * ∏ i, B i i ≤ (A ⊙ B).det := by
  have hC := ((posSemidef_map_ofReal hA).oppenheim_det_hadamard
    (posSemidef_map_ofReal hB)).2
  have hdetA : (A.map Complex.ofReal).det = (A.det : ℂ) := by
    change (Complex.ofRealHom.mapMatrix A).det = Complex.ofRealHom A.det
    exact (Complex.ofRealHom.map_det A).symm
  have hhad : A.map Complex.ofReal ⊙ B.map Complex.ofReal =
      (A ⊙ B).map Complex.ofReal := by
    ext i j
    simp [Matrix.hadamard_apply]
  have hdetH : ((A ⊙ B).map Complex.ofReal).det = ((A ⊙ B).det : ℂ) := by
    change (Complex.ofRealHom.mapMatrix (A ⊙ B)).det =
      Complex.ofRealHom (A ⊙ B).det
    exact (Complex.ofRealHom.map_det (A ⊙ B)).symm
  have hprod : (∏ i, (B.map Complex.ofReal) i i) = ((∏ i, B i i : ℝ) : ℂ) := by
    simp [Complex.ofReal_prod]
  rw [hdetA, hprod, hhad, hdetH, ← Complex.ofReal_mul] at hC
  exact Complex.real_le_real.mp hC

end LinearAlgebra

end MathlibExt.Algebra.OppenheimWanted
