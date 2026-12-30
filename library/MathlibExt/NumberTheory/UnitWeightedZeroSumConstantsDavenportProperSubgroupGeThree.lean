/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Fin.VecNotation
import MathlibExt.NumberTheory.WeightedZeroSumCosets

/-!
# Weighted zero-sum free pairs for a proper subgroup of the units of a field

Let $F$ be a field and $A$ a proper subgroup of the multiplicative group $F^\times$. Then some
sequence $x_1, x_2$ in $F$ has no $A$-weighted zero-sum subsequence: there is no nonempty
$I \subseteq \{1, 2\}$ with weights $a_i \in A$ for $i \in I$ such that
$\sum_{i \in I} a_i x_i = 0$ (`davenport_proper_subgroup_ge_three`).
-/

namespace MetaMathlibExt

set_option quotPrecheck false in
local notation "davenportSet" R:max M:max A:max => {k : ℕ | 0 < k ∧ ∀ x : Fin k → M,
  ∃ I : Finset (Fin k), I.Nonempty ∧
    ∃ a : Fin k → R, (∀ i ∈ I, a i ∈ A) ∧ ∑ i ∈ I, a i • x i = 0}

/-- **Weighted zero-sum free pairs for a proper subgroup of $F^\times$.** Let $F$ be a field and
$A$ a proper subgroup of the multiplicative group $F^\times$. Then some sequence $x_1, x_2$ in
$F$ has no $A$-weighted zero-sum subsequence: there is no nonempty $I \subseteq \{1, 2\}$ with
weights $a_i \in A$ for $i \in I$ such that $\sum_{i \in I} a_i x_i = 0$.

Hence the weighted Davenport constant $D_A(F)$, the least positive $k$ such that every sequence
of length $k$ in $F$ has an $A$-weighted zero-sum subsequence, is at least $3$ when it exists.

It follows from `MetaMathlibExt.pair_no_weightedZeroSum_iff`, applied to the pair $(1, -c)$ for an
element $c$ of $F^\times$ outside $A$, since $1$ and $c$ lie in different cosets of $A$.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *On Unit-Weighted Zero-Sum Constants
of `ℤ_n`*, INTEGERS 24 (2024), Article A38, Corollary 7.7 (`integers-2024-A38-cor-7-7`). -/
public theorem davenport_proper_subgroup_ge_three {F : Type*} [Field F]
    (A : Subgroup Fˣ) (hA : A ≠ ⊤) :
    2 ∉ davenportSet F F (((↑) : Fˣ → F) '' A) :=
  -- A zero-sum subsequence of `(1, -c)` puts `1` and `c` in one coset, so every `c` lies in `A`.
  fun h => hA (A.eq_top_iff'.mpr fun c => by
    simpa [QuotientGroup.eq] using
      (pair_no_weightedZeroSum_iff A one_ne_zero (neg_ne_zero.mpr c.ne_zero)).not.mp
        (not_not.mpr (h.2 ![1, -(c : F)])))

end MetaMathlibExt
