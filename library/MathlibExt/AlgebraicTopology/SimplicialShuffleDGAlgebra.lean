/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialShuffleDGAlgebra.Symmetry
public import MathlibExt.AlgebraicTopology.SimplicialShuffleDGAlgebra.UnitLaws

/-!
# The shuffle DG algebra on normalized cochains

For a simplicial commutative `k`-algebra over a commutative ring `k`, the underlying complex
is the fixed Moore complex extended to nonpositive degrees. Multiplication on coefficients is
the signed shuffle sum, and the unit comes from the scalar map in simplicial degree zero.

## References

* [S. Eilenberg and J. A. Zilber, *On Products of Complexes*
  (§2)][eilenbergZilber1953products] (not read; unverified).
-/

public noncomputable section

namespace WantedExt.AlgebraicGeometry.SimplicialAlgebraShuffleWanted

open CategoryTheory
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.Algebra.Homology.DGCyclicBarModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle

universe u

/-- Assemble the explicit shuffle product on a normalized simplicial algebra. -/
@[nolint defsWithUnderscore]
def simplicial_shuffle_dg_algebra (k : Type u) [CommRing k] (A : SAlg k) :
  Σ N : DGAlgebra k, ShuffleAlgebraModel A N := by
  let N : DGAlgebra k :=
    { X := normalizedComplex A
      mon :=
        { one := shuffleOne A
          mul := shuffleMul A
          one_mul := shuffleOne_mul A
          mul_one := shuffleMul_one A
          mul_assoc := shuffleMul_assoc A } }
  refine ⟨N, ⟨Iso.refl _, ?_, coefficient_shuffleOne A, shuffleMul_comm A⟩⟩
  intro p q x y
  exact (coeffAt_prodAt A (by omega) (p := p) rfl (q := q) rfl rfl x y).trans
    (shuffleAt_rfl A _ _)

end WantedExt.AlgebraicGeometry.SimplicialAlgebraShuffleWanted
