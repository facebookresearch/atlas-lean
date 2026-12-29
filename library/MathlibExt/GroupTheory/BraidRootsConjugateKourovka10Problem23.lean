/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Uniqueness of roots in braid groups up to conjugacy (Kourovka Notebook Problem 10.23)

Kourovka Notebook, Archive of Solved Problems, Problem 10.23 (G. S. Makanin): is it true that
extraction of roots in braid groups is unique up to conjugation?
-/

module

public import MathlibExt.GroupTheory.BraidGroupShared
import MathlibExt.GroupTheory.BraidRoots.Internal.Periodic

@[expose] public section

namespace MathlibExt.GroupTheory.BraidRootsConjugateKourovka10Problem23Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 10.23 (G. S.
Makanin). UnsolvedMath record UM-00700638 (`KOU-10.23`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

`Bₙ` is `BraidGroup n` of `BraidGroupShared`, the Artin group of type `A_{n-1}`, i.e. Artin's
presentation on `σ₁, …, σₙ₋₁`. Uniqueness up to conjugation: `α ^ k = β ^ k` with `k ≥ 1` implies
that `α` and `β` are conjugate; `k = 0` is excluded since `α ^ 0 = β ^ 0` always.
-/

open MathlibExt.GroupTheory.BraidGroupShared (BraidGroup)

/-- **Makanin's root-uniqueness question for braid groups.** The statement that for every natural
number $n$ and every integer $k \ge 1$, any two elements $\alpha, \beta$ of the braid group $B_n$ on
$n$ strands with $\alpha^k = \beta^k$ are conjugate in $B_n$. This is Kourovka Problem 10.23
(G. S. Makanin). -/
def braidRootsUniqueUpToConjugacy : Prop :=
  ∀ (n k : ℕ), 0 < k → ∀ α β : BraidGroup n, α ^ k = β ^ k → IsConj α β

/--
**Roots in braid groups are unique up to conjugacy (González-Meneses).** For every natural number
$n$ and every integer $k \ge 1$, if two elements $\alpha, \beta$ of the braid group $B_n$ on $n$
strands satisfy $\alpha^k = \beta^k$, then $\alpha$ and $\beta$ are conjugate in $B_n$. This answers
Kourovka Problem 10.23 (G. S. Makanin) affirmatively.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The
Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 10.23
(G. S. Makanin); resolution: J. González-Meneses, The nth root of a braid is unique up to conjugacy,
Algebr. Geom. Topol. 3 (2003), 1103-1118, main theorem; Kourovka Archive, Problem 10.23 ("Yes, it is
true"), https://doi.org/10.2140/agt.2003.3.1103.
-/
public theorem braidRootsUniqueUpToConjugacy_holds : braidRootsUniqueUpToConjugacy :=
  BraidRoots.Internal.roots_of_periodic BraidRoots.Internal.Periodic.periodicCase

end MathlibExt.GroupTheory.BraidRootsConjugateKourovka10Problem23Wanted
