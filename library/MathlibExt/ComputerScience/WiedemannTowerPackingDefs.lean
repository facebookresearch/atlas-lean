/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ComputerScience.WiedemannTower

/-!
# Packing small-field elements in a Wiedemann tower: definitions

The definitions that the statement of `WantedExt.ComputerScience.WiedemannTowerWanted` uses: the
composite of the coefficient maps through several levels of the tower of binary fields in
`MathlibExt.ComputerScience.WiedemannTower`, the relative multilinear monomials, and the packing of
coordinates and of evaluation tables.
-/

@[expose] public section

namespace WiedemannTower

noncomputable section

/-- The composite of the natural coefficient maps through `k` tower levels. -/
def iteratedInclusion : (i k : ℕ) → Tower i →+* Tower (i + k)
  | _, 0 => RingHom.id _
  | i, k + 1 => (inclusion (i + k)).comp (iteratedInclusion i k)

/-- Concatenate subsets of the first `i` and final `k` positions. -/
def appendSubset (i k : ℕ) (S : Finset (Fin i)) (U : Finset (Fin k)) :
    Finset (Fin (i + k)) :=
  S.map (Fin.castAddEmb k) ∪ U.map (Fin.natAddEmb i)

/-- The relative multilinear monomial in `X_i, …, X_(i+k-1)` indexed by `U`. -/
def relativeMonomial (i k : ℕ) (U : Finset (Fin k)) : Tower (i + k) :=
  monomial (i + k) (U.map (Fin.natAddEmb i))

/-- Pack `2^k` coefficients from tower level `i` into level `i+k`, using the relative
multilinear basis in `X_i, …, X_(i+k-1)`. -/
def packCoordinates (i k : ℕ) (a : Finset (Fin k) → Tower i) : Tower (i + k) :=
  ∑ U, iteratedInclusion i k (a U) * relativeMonomial i k U

/-- Pack the first `k` Boolean coordinates of an evaluation table. -/
def packEvaluations (i k m : ℕ)
    (t : Finset (Fin (k + m)) → Tower i) : Finset (Fin m) → Tower (i + k) :=
  fun v => packCoordinates i k fun u => t (appendSubset k m u v)

end

end WiedemannTower

end
