/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Basis.Basic
public import MathlibExt.ComputerScience.WiedemannTowerPackingDefs

/-!
# Packing small-field elements in a Wiedemann tower

The tower of binary fields, its generators and its multilinear basis over `ZMod 2` are in
`MathlibExt.ComputerScience.WiedemannTower`, the packing of coordinates and of evaluation tables in
`MathlibExt.ComputerScience.WiedemannTowerPackingDefs`. Recorded here is
`WiedemannTower.towerPacking`: `2^k` elements of level `i` are the coordinates of one element of
level `i + k`.
-/

@[expose] public section

namespace WiedemannTower

noncomputable section

/-- **Packing small-field elements into tower-field elements.** For a base level `i` and
height difference `k`, the level `i+k` Wiedemann field has dimension `2^k` over level `i`,
with the relative multilinear basis in `X_i, …, X_(i+k-1)`. The exact coordinate-packing
sum is the inverse of the basis coordinate map, so it is a linear equivalence. Expanding
its coefficients in the absolute multilinear basis concatenates their canonical bit
representations. Pointwise packing of Boolean evaluation tables gives the corresponding
bijection between `(k+m)`-variate and `m`-variate multilinear evaluations.

For one tower step, the final identity is Karatsuba reduction: `p = a*c`, `q = b*d`, and
`r = (a+b)*(c+d)` are the three general products at level `i`; multiplying `q` by the
fixed preceding generator is the constant multiplication specific to the Wiedemann tower.

Sources: Doug Wiedemann, *An Iterated Quadratic Extension of GF(2)*, Fibonacci Quarterly
(1988), Theorem 2(i), p. 292; Benjamin E. Diamond and Jim Posen, *Succinct Arguments over
Towers of Binary Fields*, EUROCRYPT (2025), Sections 2.3 and 4.3 in the numbering of IACR
ePrint 2023/1784, version of 27 April 2025, a major revision of the EUROCRYPT 2025 paper. -/
theorem_wanted towerPacking (i k : ℕ) :
    letI : Algebra (Tower i) (Tower (i + k)) := (iteratedInclusion i k).toAlgebra
    Fintype.card (Finset (Fin k)) = 2 ^ k ∧
      (∃ b : Module.Basis (Finset (Fin k)) (Tower i) (Tower (i + k)),
        (∀ U, b U = relativeMonomial i k U) ∧
        (∀ a, b.equivFun.symm a = packCoordinates i k a) ∧
        ∀ c : Finset (Fin k) → Finset (Fin i) → ZMod 2,
          packCoordinates i k (fun U => ∑ S, c U S • monomial i S) =
            ∑ U, ∑ S, c U S • monomial (i + k) (appendSubset i k S U)) ∧
      (∀ m, Function.Bijective (packEvaluations i k m)) ∧
      ∀ a b c d : Tower i,
        let p := a * c
        let q := b * d
        let r := (a + b) * (c + d)
        let X := generator (i + 1) (Fin.last i)
        (inclusion i a + inclusion i b * X) *
            (inclusion i c + inclusion i d * X) =
          inclusion i (p + q) +
            inclusion i (r + p + q + q * (stage i).previous) * X

end

end WiedemannTower

end
