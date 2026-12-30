/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.LatticeExteriorBoundary
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Lattice isoperimetric bound for finite sets

In dimension `d ≥ 2`, the exterior boundary of a finite subset of `ℤ^d` has at least
`|S|^((d - 1) / d)` points, the isoperimetric bound that Pirogov–Sinai theory uses to compare
the volume enclosed by a contour with its size.

## References

* [S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems* (§7.4.1, Lemma 7.28,
  (7.45), p. 349)][friedli2017statistical]
-/

@[expose] public section

namespace WantedExt.StatisticalMechanics

open MathlibExt.Combinatorics.LatticeExteriorBoundary

/-- **Lattice isoperimetric bound for finite sets.** Let $d \ge 2$ and let $S$ be a finite
subset of $\mathbb Z^d$. With the exterior boundary $\partial_{\mathrm{ex}} S$, the set of
points outside $S$ at $\ell^\infty$ distance at most $1$ from $S$,

$$|\partial_{\mathrm{ex}} S| \ge |S|^{(d - 1)/d}.$$

Source: [S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems* (§7.4.1,
Lemma 7.28, (7.45), p. 349)][friedli2017statistical]. -/
public theorem_wanted card_rpow_le_card_exteriorBoundary {d : ℕ} (hd : 2 ≤ d)
    (S : Finset (Fin d → ℤ)) :
    (S.card : ℝ) ^ (((d : ℝ) - 1) / d) ≤ (exteriorBoundary S).card

end WantedExt.StatisticalMechanics
