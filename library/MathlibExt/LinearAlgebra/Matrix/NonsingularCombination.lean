/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.MvPolynomial
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# A nonsingular combination of matrices over an infinite domain

Let $K$ be an infinite integral domain, $L$ a commutative $K$-algebra and $f_1, \dots, f_m$
square matrices over $K$. If some $L$-linear combination $\sum_i c_i f_i$ has nonzero
determinant, then so does some $K$-linear combination $\sum_i t_i f_i$: the determinant
$\det(\sum_i X_i f_i)$ is a nonzero polynomial in the indeterminates $X_i$, and a nonzero
polynomial over an infinite domain does not vanish at every point.

## References

J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, proof of
Theorem 4.42, pp. 104–105.
-/

@[expose] public section

namespace Matrix

open MvPolynomial

variable {K : Type*} [CommRing K] {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]

-- Evaluating the generic determinant `det (∑ i, X i • f i)` at a point of a `K`-algebra.
private lemma aeval_det_sum_X_smul_map_C {S : Type*} [CommRing S] [Algebra K S]
    (f : ι → Matrix n n K) (s : ι → S) :
    aeval s (∑ i, (X i : MvPolynomial ι K) • (f i).map (C : K →+* MvPolynomial ι K)).det =
      (∑ i, s i • (f i).map (algebraMap K S)).det := by
  rw [AlgHom.map_det]
  congr 1
  ext j k
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, map_sum, map_mul, aeval_X, aeval_C]

/-- **A nonsingular member of a matrix pencil over an infinite domain.** Let $K$ be an infinite
integral domain, $L$ a commutative $K$-algebra and $f_1, \dots, f_m$ square matrices over $K$.
If some $L$-linear combination $\sum_i c_i f_i$ has nonzero determinant, then so does some
$K$-linear combination $\sum_i t_i f_i$.

This is the step used in Fontaine and Ouyang's proof of Theorem 4.42 (pp. 104–105): the
polynomial $\det(t_1 \bar f_1 + \dots + t_m \bar f_m)$ is not identically zero, so, $K$ being
infinite, some $\lambda_i \in K$ give
$\det(\lambda_1 \bar f_1 + \dots + \lambda_m \bar f_m) \ne 0$. Fontaine and Ouyang use this
argument over an infinite field $K$; here $K$ need only be an infinite integral domain, and $L$ may
be any commutative $K$-algebra. -/
theorem exists_det_sum_smul_ne_zero [IsDomain K] [Infinite K] {L : Type*} [CommRing L]
    [Algebra K L] (f : ι → Matrix n n K) (c : ι → L)
    (hc : (∑ i, c i • (f i).map (algebraMap K L)).det ≠ 0) :
    ∃ t : ι → K, (∑ i, t i • f i).det ≠ 0 := by
  set P : MvPolynomial ι K :=
    (∑ i, (X i : MvPolynomial ι K) • (f i).map (C : K →+* MvPolynomial ι K)).det with hP
  have hP0 : P ≠ 0 := by
    intro h
    apply hc
    rw [← aeval_det_sum_X_smul_map_C f c, ← hP, h, map_zero]
  by_contra! h
  apply hP0
  apply MvPolynomial.funext
  intro t
  rw [map_zero, ← coe_aeval_eq_eval, AlgHom.coe_toRingHom, hP, aeval_det_sum_X_smul_map_C f t]
  simpa using h t

end Matrix
