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

/-- **Level cannot increase along a ring homomorphism.** For a unital homomorphism $A \to B$ of
commutative rings in which $2$ is invertible, the level of $B$ is at most the level of $A$,
including the case of infinite level. Indeed, the images of the entries in a sum of squares
representing $-1$ give a representation of the same length in $B$.

See also Yong Hu, The Pythagoras number and the u-invariant of Laurent series fields in several
variables, Journal of Algebra 426 (2015), 243–258 (not read; unverified). This formalization
makes no claim of independence or priority. -/
theorem Ring.level_le_of_hom {A B : Type*} [CommRing A] [CommRing B]
    [Invertible (2 : A)] [Invertible (2 : B)] (f : A →+* B) : Ring.level B ≤ Ring.level A := by
  unfold Ring.level
  refine le_iInf fun ⟨n, hn, a, ha⟩ => iInf_le_of_le ⟨n, hn, f ∘ a, ?_⟩ le_rfl
  simpa only [map_sum, map_pow, map_neg, map_one, Function.comp_apply] using congrArg f ha
