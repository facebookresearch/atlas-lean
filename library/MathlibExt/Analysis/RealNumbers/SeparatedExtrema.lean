/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Supremum and infimum of separated real sets

If every element of a nonempty set `A` of real numbers is at most every element of a nonempty set
`B`, then `A` is bounded above, `B` is bounded below, and the least upper bound of `A` is at most
the greatest lower bound of `B`.

In a conditionally complete lattice, Mathlib's `exists_between_of_forall_le` gives, under the
same hypotheses, an element that is an upper bound of `A` and a lower bound of `B`.

## Main statements

* `Real.bddAbove_bddBelow_sSup_le_sInf_of_forall_le`: for nonempty `A B : Set ℝ` with `a ≤ b`
  for all `a ∈ A` and `b ∈ B`, the set `A` is bounded above, `B` is bounded below, `sSup A` and
  `sInf B` are the least upper bound of `A` and the greatest lower bound of `B`, and
  `sSup A ≤ sInf B`.

## Conventions

* `sup A` is `sSup A` and `inf B` is `sInf B`; `IsLUB A (sSup A)` and `IsGLB B (sInf B)` say that
  they are the least upper bound and the greatest lower bound.

## References

* Derived here from the repository page [Supremum and infimum of separated real
  sets](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/SetTheory/number-systems/order-completeness-of-the-real-line/separated-extrema.md),
  which credits [Jiří Lebl, *Basic Analysis I* (v6.3, §1.2, Proposition 1.2.7,
  p. 33)][lebl2026basic1] (not read; unverified)
-/

public section

namespace Real

/-- **Supremum and infimum of separated real sets.** Let $A$ and $B$ be nonempty subsets of
$\mathbb R$ such that $a \le b$ for every $a \in A$ and every $b \in B$. Then $A$ has an upper
bound, $B$ has a lower bound, and $\sup A \le \inf B$. Here $\sup A$ is the least upper bound of
$A$ and $\inf B$ is the greatest lower bound of $B$; both exist because $\mathbb R$ is order
complete.

Source: Derived here from the repository page [Supremum and infimum of separated real
sets](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/SetTheory/number-systems/order-completeness-of-the-real-line/separated-extrema.md),
which credits [Jiří Lebl, *Basic Analysis I* (v6.3, §1.2, Proposition 1.2.7,
p. 33)][lebl2026basic1] (not read; unverified). -/
theorem bddAbove_bddBelow_sSup_le_sInf_of_forall_le {A B : Set ℝ} (hA : A.Nonempty)
    (hB : B.Nonempty) (h : ∀ a ∈ A, ∀ b ∈ B, a ≤ b) :
    BddAbove A ∧ BddBelow B ∧ IsLUB A (sSup A) ∧ IsGLB B (sInf B) ∧ sSup A ≤ sInf B := by
  have hbA : BddAbove A := hB.elim fun b hb => ⟨b, fun a ha => h a ha b hb⟩
  have hbB : BddBelow B := hA.elim fun a ha => ⟨a, fun b hb => h a ha b hb⟩
  obtain ⟨s, hs⟩ := exists_isLUB hA hbA
  obtain ⟨i, hi⟩ := exists_isGLB hB hbB
  rw [hs.csSup_eq hA, hi.csInf_eq hB]
  exact ⟨hbA, hbB, hs, hi, hi.2 fun b hb => hs.2 fun a ha => h a ha b hb⟩

end Real
