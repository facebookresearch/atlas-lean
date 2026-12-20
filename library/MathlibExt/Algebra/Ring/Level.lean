/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Ring.Invertible
public import Mathlib.Data.ENat.Lattice

/-!
# Level of a field or ring

`Ring.level` counts the fewest squares needed to represent minus one.
-/

@[expose] public section

/-- The **level** $s(A)$ of a commutative ring $A$ with identity and $2$ invertible is the
least positive integer $n$ such that $-1$ is a sum of $n$ squares in $A$, or $\infty$ if
there is no such representation. Invertibility of $2$ restricts the domain by convention;
the minimum itself does not use the inverse.

For a field of characteristic other than two, finite level means **nonreal** and infinite
level means **formally real**.

Source: [Yong Hu, *The Pythagoras number and the u-invariant of Laurent series fields in
several variables* (arXiv:1303.1005v2, (2.1)–(2.2), pp. 3–4)][hu2015pythagoras]
(not read; unverified).

Source: [Olivier Benoist, *Sums of squares in function fields over Henselian local fields*
(arXiv:1905.11665v2, introduction, p. 1)][benoist2020sums] (not read; unverified). -/
noncomputable def Ring.level (A : Type*) [CommRing A] [_two : Invertible (2 : A)] : ℕ∞ :=
  ⨅ n : {n : ℕ // 0 < n ∧ ∃ a : Fin n → A, ∑ i, a i ^ 2 = -1}, (n.val : ℕ∞)
