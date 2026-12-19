/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Elementary factors for products with prescribed zeros

The order-zero and higher-index elementary factors used to build
Weierstrass products with prescribed zeros.
-/

public section

namespace WantedExt.Analysis.ElementaryFactorWanted

/-- **Elementary factor of index $m$.** For each natural number $m$, the elementary
factor of index $m$ is the function $E_m : \mathbb{C} \to \mathbb{C}$ defined by
$E_m(w) = (1 - w)\exp\left(\sum_{j=1}^m w^j/j\right)$.
For $m = 0$ the sum is empty, giving $E_0(w) = 1 - w$.
The bundled subtype records the function together with this defining formula.

Source: Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex
Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026),
§8.2.1, Definition 8.2.1, p. 200. -/
def_wanted elementaryFactor (m : ℕ) :
    { E : ℂ → ℂ // ∀ w : ℂ,
      E w = (1 - w) * Complex.exp (∑ j ∈ Finset.Icc 1 m, w ^ j / (j : ℂ)) }

end WantedExt.Analysis.ElementaryFactorWanted
