/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# Nilpotence from the absence of nonzero eigenvalues

For a finite-dimensional endomorphism whose characteristic polynomial splits over its scalar
field, ruling out nonzero eigenvalues suffices to establish nilpotence.
-/

@[expose] public section

namespace Module.End

open Polynomial

/-- **Nilpotence detected by eigenvalues.** Let $T$ be an endomorphism of a finite-dimensional
vector space $V$ over a field $K$. Suppose that the characteristic polynomial of $T$ splits over
$K$ and that every eigenvalue of $T$ in $K$ equals zero. Then $T$ is nilpotent.

Source: S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024, §8A, 8.17(b), p. 304
(https://linear.axler.net/LADR4e.pdf), for a nonzero complex vector space with zero as its sole
eigenvalue (chapter assumptions, p. 297). The extension to arbitrary fields under the splitting
hypothesis and to the zero space, which has no eigenvalues, is derived here. -/
theorem isNilpotent_of_splits_of_forall_eigenvalue_eq_zero {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (T : End K V)
    (hs : T.charpoly.Splits) (h : ∀ μ, T.HasEigenvalue μ → μ = 0) : IsNilpotent T := by
  apply (LinearMap.isNilpotent_iff_charpoly T).mpr
  have hz : T.charpoly.roots = Multiset.replicate (Multiset.card T.charpoly.roots) 0 :=
    Multiset.eq_replicate_of_mem fun μ hμ ↦ h μ <| (T.hasEigenvalue_iff_isRoot_charpoly μ).mpr <|
      (mem_roots T.charpoly_monic.ne_zero).mp hμ
  calc
    T.charpoly = _ := hs.eq_prod_roots_of_monic T.charpoly_monic
    _ = X ^ finrank K V := by
      rw [hz, ← hs.natDegree_eq_card_roots, T.charpoly_natDegree]
      simp

end Module.End
