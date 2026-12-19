/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Linear phenomenological transport and entropy production -/

namespace WantedExt.Physics

open scoped BigOperators

private structure FluxForceResponse (ι : Type*) where
  flux : (ι → ℝ) → (ι → ℝ)
  rate : (ι → ℝ) → ℝ

/-- **Linear phenomenological transport laws and second-law positive semidefiniteness.**
For a nonempty finite index set of independent scalar flux/force components with real transport
matrix `L`, the linear near-equilibrium closure sends the force vector `X` to the flux `L *ᵥ X`.
The entropy-production rate is the sum of the products of each flux with its conjugate force,
namely `∑ i, ∑ j, L i j * X i * X j`, or the quadratic form `Xᵀ L X`. This is also the
quadratic form of the symmetric part `S = (L + Lᵀ) / 2`; the antisymmetric part
`(L - Lᵀ) / 2` contributes zero for every force vector.

Nonnegative entropy production for every real force vector is equivalent to positive
semidefiniteness of `S`, not of `L` in general. Under this condition the diagonal entries are
nonnegative, and `(L i j + L j i)² ≤ 4 * L i i * L j j` for all indices. If `L` is also
symmetric, the latter bound becomes `(L i j)² ≤ L i i * L j j`. Symmetry is not assumed by
the second-law criterion. The nonempty-index condition records the physical setting; the
algebraic formulas also make sense for an empty index set.

Source: H. B. Callen, *Thermodynamics and an Introduction to Thermostatistics*, 2nd ed.,
Wiley (1985), §14-2, Eq. (14.6), p. 309, for the flux–force sum; §14-3, Eq. (14.23), p. 313,
for the linear closure. The cited passages do not prove the symmetric-part equivalence,
the antisymmetric cancellation, or the diagonal and pairwise bounds stated here. -/
public def_wanted linearPhenomenologicalTransport {ι : Type*} [Fintype ι]
    (_hι : Nonempty ι) (L : Matrix ι ι ℝ) :
    { response : FluxForceResponse ι //
      let S := (1 / 2 : ℝ) • (L + L.transpose)
      let A := (1 / 2 : ℝ) • (L - L.transpose)
      (∀ X : ι → ℝ,
        response.flux X = L.mulVec X ∧
        response.rate X = dotProduct (response.flux X) X ∧
        response.rate X = (∑ i, ∑ j, L i j * X i * X j) ∧
        response.rate X = dotProduct X (L.mulVec X) ∧
        response.rate X = dotProduct X (S.mulVec X) ∧
        dotProduct X (A.mulVec X) = 0) ∧
      ((∀ X, 0 ≤ response.rate X) ↔ S.PosSemidef) ∧
      ((∀ X, 0 ≤ response.rate X) →
        (∀ i, 0 ≤ L i i) ∧
        (∀ i j, (L i j + L j i) ^ 2 ≤ 4 * L i i * L j j) ∧
        (L.IsSymm → ∀ i j, (L i j) ^ 2 ≤ L i i * L j j)) }

end WantedExt.Physics
