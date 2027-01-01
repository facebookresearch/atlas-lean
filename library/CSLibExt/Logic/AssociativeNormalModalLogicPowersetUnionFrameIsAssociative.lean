/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.AssociativeModalLogic

/-!
# The powerset-union frame is associative

The powerset-union frame has the subsets of the natural numbers as points, and its ternary
relation holds of `X`, `Y` and `Z` when `X = Y ∪ Z` (`powersetUnionFrame`). It is an associative
frame (`powersetUnionFrame_isAssociative`), since its relation is the graph of the associative
operation of union.

`powersetUnionLogic` is the logic of this frame: the set of formulas valid on it.

## References

* S. B. Knudstorp, *Diamonds and dominoes: impossibility results for associative modal logics*,
  The Journal of Symbolic Logic (2026), pp. 1–26, https://doi.org/10.1017/jsl.2026.10256,
  Section 3, the proof of Theorem 3.6, p. 8 (not read; unverified).
-/

@[expose] public section

namespace AssociativeModalLogic.Wanted

/-- **The powerset-union frame.** The frame on subsets of the natural numbers induced by union. -/
def powersetUnionFrame : Frame (Set ℕ) := Frame.ofRelation (fun x y z => x = y ∪ z)

/-- **The logic of the powerset-union frame.** The formulas valid on the powerset-union
frame. -/
def powersetUnionLogic : Set (Formula ℕ) :=
  {φ | φ.valid (Cslib.Logic.Modal.modelsOfFrame powersetUnionFrame)}

/-- **The powerset-union frame is associative.** The powerset-union frame, whose points are the
subsets of $\mathbb{N}$ and whose ternary relation holds of $X$, $Y$ and $Z$ when
$X = Y \cup Z$, is an associative frame: for all subsets $X$, $A$, $B$, $C$ of $\mathbb{N}$,
there is a subset $Y$ with $X = Y \cup C$ and $Y = A \cup B$ if and only if there is a subset $Z$
with $X = A \cup Z$ and $Z = B \cup C$.

This is `Frame.ofSemigroup_isAssociative` for the semigroup of subsets of $\mathbb{N}$ under
union.

Source: S. B. Knudstorp, *Diamonds and dominoes: impossibility results for associative modal
logics*, The Journal of Symbolic Logic (2026), pp. 1–26, https://doi.org/10.1017/jsl.2026.10256,
Section 3, the proof of Theorem 3.6, p. 8 (not read; unverified). -/
public theorem powersetUnionFrame_isAssociative : Frame.IsAssociative powersetUnionFrame :=
  letI : Semigroup (Set ℕ) := { mul := (· ∪ ·), mul_assoc := Set.union_assoc }
  Frame.ofSemigroup_isAssociative (Set ℕ)

end AssociativeModalLogic.Wanted
