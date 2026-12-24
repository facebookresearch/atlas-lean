/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# A stabilizer-chain lower bound on the number of cosets met by a product set

Let $1 \le m \le n$, let $A$ be a nonempty set of permutations of an $n$-point set, and let
$\alpha_1, \dots, \alpha_m$ be distinct points and $r_1, \dots, r_m$ positive integers such that
each $\alpha_i$ has at least $r_i$ distinct images under the members of $A$ that fix
$\alpha_1, \dots, \alpha_{i-1}$. This module states, as a wanted theorem, Helfgott and Seress's
lemma that the set $A^m$ of $m$-fold products of members of $A$ then meets at least
$r_1 \cdots r_m$ cosets of the subgroup fixing all $m$ points.
-/

open scoped Pointwise

namespace MathlibExt.GroupTheory.Perm

/-- **A stabilizer-chain lower bound on the number of cosets met by a product set.** Let $n$ and
$m$ be integers with $1 \le m \le n$, and let $A$ be a nonempty set of permutations of an
$n$-point set. Choose distinct points $\alpha_1, \dots, \alpha_m$ and positive integers
$r_1, \dots, r_m$, and suppose that for each $i$ the point $\alpha_i$ has at least $r_i$ distinct
images under those members of $A$ that fix each of $\alpha_1, \dots, \alpha_{i-1}$; for $i = 1$
this uses all of $A$. Let $H$ be the subgroup of permutations fixing all $m$ chosen points.
Helfgott and Seress state that the set $A^m$ of all products $a_1 \cdots a_m$ with every
$a_j \in A$ meets at least $\prod_{i=1}^m r_i$ distinct cosets of $H$.

Conventions: points and indices are numbered from $0$ (`Fin n` and `Fin m`). A permutation acts
by function application, so $a(\alpha)$ is the image of $\alpha$ under $a$, and products compose
as functions. Under the statement's right action $\alpha^{gh} = (\alpha^g)^h$, its right coset
$Hg$ is the left coset $gH$ here, an element of `Equiv.Perm (Fin n) ⧸ H`.

Source: as stated on the repository page [A stabilizer-chain lower bound on the number of cosets
met by a product set](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/GroupTheory/finite-simple-groups/babai-diameter-conjecture/permutation-stabilizer-chain-coset-count.md),
which credits [H. A. Helfgott and Á. Seress, *On the diameter of permutation groups* (Section
3.5, Lemma 3.17)][helfgottSeress2014diameter] (not read; unverified). -/
public theorem_wanted prod_le_ncard_cosets_pow {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (A : Finset (Equiv.Perm (Fin n))) (hA : A.Nonempty) (α : Fin m → Fin n)
    (hα : Function.Injective α) (r : Fin m → ℕ) (hr : ∀ i, 0 < r i)
    (himg : ∀ i, r i ≤
      ((A.filter fun a => ∀ j < i, a (α j) = α j).image fun a => a (α i)).card) :
    ∏ i, r i ≤ ((QuotientGroup.mk : Equiv.Perm (Fin n) →
      Equiv.Perm (Fin n) ⧸ fixingSubgroup (Equiv.Perm (Fin n)) (Set.range α)) ''
        ((A ^ m : Finset (Equiv.Perm (Fin n))) : Set (Equiv.Perm (Fin n)))).ncard

end MathlibExt.GroupTheory.Perm
