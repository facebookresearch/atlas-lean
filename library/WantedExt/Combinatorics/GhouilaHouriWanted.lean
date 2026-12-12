/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular

open scoped BigOperators

namespace Matrix

/-- **Ghouila–Houri equicoloring criterion.** For an integer matrix, total unimodularity,
row equicoloring, and column equicoloring are equivalent. Each subset admits a signing
by `{-1, 1}` whose signed sums lie in `{-1, 0, 1}` simultaneously for all columns or rows,
respectively. Zero dimensions and empty subsets are included.

Source: A. Ghouila-Houri, *Caractérisation des matrices totalement unimodulaires*,
Comptes Rendus Hebdomadaires des Séances de l'Académie des Sciences 254 (1962), 1192–1194,
https://gallica.bnf.fr/ark:/12148/bpt6k32062/f1250.item.
See also A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986, Chapter 19,
https://www.wiley.com/en-us/Theory+of+Linear+and+Integer+Programming-p-9780471982326,
and M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*,
Graduate Texts in Mathematics 271, Springer, 2014, Chapter 4,
https://doi.org/10.1007/978-3-319-11008-0. -/
public theorem_wanted isTotallyUnimodular_iff_equicoloring (m n : ℕ)
    (A : Matrix (Fin m) (Fin n) ℤ) :
    (A.IsTotallyUnimodular ↔
      ∀ R : Finset (Fin m), ∃ s : R → ℤ,
        (∀ i : R, s i ∈ ({-1, 1} : Set ℤ)) ∧
          ∀ j : Fin n, (∑ i : R, s i * A i j) ∈ ({-1, 0, 1} : Set ℤ)) ∧
    (A.IsTotallyUnimodular ↔
      ∀ K : Finset (Fin n), ∃ t : K → ℤ,
        (∀ j : K, t j ∈ ({-1, 1} : Set ℤ)) ∧
          ∀ i : Fin m, (∑ j : K, A i j * t j) ∈ ({-1, 0, 1} : Set ℤ))

end Matrix
