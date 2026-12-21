/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Unipotent contractions in finite dimension

A norm-nonincreasing complex operator with all eigenvalues equal to one has trace equal to the
dimension. Each diagonal entry in an orthonormal basis has real part at most one, so equality of
the sum forces the operator to fix every basis vector.

## Main results

* `Module.End.eq_one_of_forall_eigenvalue_eq_one_of_norm_le`: a norm-nonincreasing endomorphism
  of a finite-dimensional complex inner product space is the identity if every eigenvalue is one.
-/

public section

open Polynomial

namespace Module.End

/-- **A contraction with no eigenvalue other than one is the identity.** Let $T$ be an
endomorphism of a finite-dimensional complex inner product space. If $T$ does not increase the
norm of any vector and every eigenvalue of $T$ equals $1$, then $T$ fixes every vector.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
[§6B, Exercise 17, p. 209](https://linear.axler.net/LADR4e.pdf#page=223), when $1$ is the only
eigenvalue. The formulation also covers the zero space, as derived here. -/
theorem eq_one_of_forall_eigenvalue_eq_one_of_norm_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (T : End ℂ V)
    (he : ∀ z, T.HasEigenvalue z → z = 1) (hc : ∀ x, ‖T x‖ ≤ ‖x‖) : T = 1 := by
  classical
  let b := stdOrthonormalBasis ℂ V
  have hs := IsAlgClosed.splits T.charpoly
  have hroots : T.charpoly.roots = Multiset.replicate T.charpoly.roots.card 1 :=
    Multiset.eq_replicate_card.mpr fun z hz ↦ he z <|
      (T.hasEigenvalue_iff_isRoot_charpoly z).mpr ((mem_roots T.charpoly_monic.ne_zero).mp hz)
  have ht : LinearMap.trace ℂ V T = (finrank ℂ V : ℂ) := by
    rw [trace_eq_sum_roots_charpoly_of_splits hs, hroots, Multiset.sum_replicate,
      ← hs.natDegree_eq_card_roots, T.charpoly_natDegree, nsmul_one]
  let d (i : Fin (finrank ℂ V)) := (inner ℂ (b i) (T (b i))).re
  have hle (i) : d i ≤ 1 := calc
    d i ≤ ‖b i‖ * ‖T (b i)‖ := re_inner_le_norm (𝕜 := ℂ) (b i) (T (b i))
    _ ≤ 1 := by simpa [b.orthonormal.norm_eq_one] using hc (b i)
  have hsum : ∑ i, d i = ∑ _i : Fin (finrank ℂ V), (1 : ℝ) := by
    rw [LinearMap.trace_eq_sum_inner T b] at ht
    simpa [d, Complex.re_sum] using congrArg Complex.re ht
  have hd := (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hle i)).mp hsum
  apply b.toBasis.ext
  intro i
  change T (b i) = b i
  apply eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := ℂ) (hc _)
  rw [inner_re_symm, b.orthonormal.norm_eq_one, one_pow]
  exact hd i (Finset.mem_univ i)

end Module.End
