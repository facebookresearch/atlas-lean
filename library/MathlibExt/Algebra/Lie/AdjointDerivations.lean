/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Lie.AdjointAction.Derivation
public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Derivation.Killing

/-!
# The adjoint isomorphism onto derivations
-/

namespace LieDerivation

/-- For a finite-dimensional Lie algebra `L` with zero solvable radical over a field `K` of
characteristic zero, `x ↦ ad K L x` is a Lie algebra isomorphism from `L` onto its `K`-derivations.

Source: J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (5 May 2013),
Chapter I, §4, Theorem 4.22, p. 46. -/
public theorem exists_lieEquiv_ad (K L : Type*) [Field K] [CharZero K] [LieRing L]
    [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L] :
    ∃ e : L ≃ₗ⁅K⁆ LieDerivation K L L, ∀ x : L, e x = ad K L x := by
  refine ⟨LieEquiv.ofBijective (ad K L) ⟨?_, IsKilling.exists_eq_ad⟩, fun _ ↦ rfl⟩
  exact (injective_iff_map_eq_zero (ad K L)).mpr fun x ↦ (IsKilling.ad_apply_eq_zero_iff K L x).mp

end LieDerivation
