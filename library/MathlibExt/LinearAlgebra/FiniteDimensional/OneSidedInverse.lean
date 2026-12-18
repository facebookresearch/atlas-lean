/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# One-sided inverses between spaces of equal finite dimension

For maps between two vector spaces of the same finite dimension, one composition suffices
to test whether the maps are inverses. The spaces need not be identical.
-/

@[expose] public section

namespace LinearMap

/-- **Testing inverses by one composition.** Let $V$ and $W$ be finite-dimensional vector spaces
over a division ring $K$, with $\dim_K V = \dim_K W$. For linear maps $T : V \to W$ and
$S : W \to V$, the composite $S \circ T$ fixes every vector of $V$ if and only if $T \circ S$
fixes every vector of $W$.

Source: S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024, 3.68, p. 85
(https://linear.axler.net/LADR4e.pdf), for real or complex scalars (chapter assumptions, p. 51).
The extension to arbitrary division rings is derived here. -/
theorem comp_eq_id_comm_of_finrank_eq_finrank {K V W : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [FiniteDimensional K V] [FiniteDimensional K W] (hdim : Module.finrank K V = Module.finrank K W)
    {S : W →ₗ[K] V} {T : V →ₗ[K] W} : S ∘ₗ T = id ↔ T ∘ₗ S = id := by
  simp only [LinearMap.ext_iff, comp_apply, id_apply]
  change Function.LeftInverse S T ↔ Function.RightInverse S T
  have hT := injective_iff_surjective_of_finrank_eq_finrank (f := T) hdim
  exact ⟨fun h ↦ h.rightInverse_of_surjective (hT.mp h.injective),
    fun h ↦ h.leftInverse_of_injective (hT.mpr h.surjective)⟩

end LinearMap
