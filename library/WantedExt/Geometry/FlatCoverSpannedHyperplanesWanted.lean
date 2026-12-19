/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.InfiniteTransversalsSpannedHyperplanes
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# An upper bound on spanned hyperplanes from a cover by flats

When all but a few points of a large finite set in $\mathbb{R}^d$ lie on positive-dimensional
flats whose dimensions sum to less than $d$, the set spans comparatively few hyperplanes.

## References

* [T. Do, *Extending Erdős-Beck's theorem to higher dimensions*][do2018extending]
-/

@[expose] public section

namespace MathlibExt.Geometry.FlatCoverSpannedHyperplanesWanted

open MathlibExt.Geometry.InfiniteTransversalsSpannedHyperplanesWanted

/-- **An upper bound on spanned hyperplanes from a cover by flats.** Let $d \ge 2$. There is an
$N$ such that the following holds for every finite set $S$ of $n \ge N$ points of $\mathbb{R}^d$,
every family $F_1, \ldots, F_k$ of affine subspaces of $\mathbb{R}^d$ of positive dimension with
$\dim F_1 + \cdots + \dim F_k < d$, and every natural number $x$: if at most $x$ points of $S$ lie
outside $F_1 \cup \cdots \cup F_k$, then at most $(x + d)\,n^{d-1}$ distinct hyperplanes are
spanned by $S$, that is, are affine hyperplanes of $\mathbb{R}^d$ equal to the affine span of a
subset of $S$. The dimension of an affine subspace is the dimension of its direction, and the
family may be empty ($k = 0$).

Source: [T. Do, *Extending Erdős-Beck's theorem to higher dimensions* (Proposition 1.8, p. 4, under
the standing assumptions on $d$ and $n$ of p. 2)][do2018extending]. -/
public theorem_wanted encard_spannedHyperplaneSet_le_of_flat_cover (d : ℕ) (hd : 2 ≤ d) :
    ∃ N : ℕ, ∀ S : Finset (Fin d → ℝ), N ≤ S.card →
      ∀ (k : ℕ) (F : Fin k → AffineSubspace ℝ (Fin d → ℝ)),
        (∀ i, 0 < Module.finrank ℝ (F i).direction) →
        ∑ i, Module.finrank ℝ (F i).direction < d →
        ∀ x : ℕ, ((S : Set (Fin d → ℝ)) \ ⋃ i, (F i : Set (Fin d → ℝ))).encard ≤ x →
          (ITSP.SpannedHyperplaneSet d (S : Set (Fin d → ℝ))).encard ≤
            ((x + d) * S.card ^ (d - 1) : ℕ)

end MathlibExt.Geometry.FlatCoverSpannedHyperplanesWanted
