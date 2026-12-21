/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.End
public import Mathlib.GroupTheory.Perm.Support

namespace WantedExt.GroupTheory.TranspositionClassImageRestrictionWanted

/-- **Restriction on images of the transposition class.** For an integer $n \ge 2$, let $S_n$ be
the symmetric group on $n$ letters. For each integer $j$ with $1 \le j \le \lfloor n/2 \rfloor$,
let $C_j$ consist of the permutations that exchange the two letters in each of $j$ disjoint pairs
and fix all remaining letters (the involutions moving exactly $2j$ letters). If an automorphism
$\varphi$ of $S_n$ satisfies $\varphi(C_1) = C_j$ for some $j > 1$, then $n = 6$ and $j = 3$.

Source: Jon McCammond, *The Exceptional Symmetry*, arXiv:1412.1855v1 (2014), §1, Lemma 2 and
Figure 1, p. 3, <https://arxiv.org/abs/1412.1855v1>. -/
public theorem_wanted transpositionClass_image_restriction (n j : ℕ) (hn : 2 ≤ n)
    (hj1 : 1 ≤ j) (hj2 : j ≤ n / 2) (hjgt : 1 < j) (φ : MulAut (Equiv.Perm (Fin n)))
    (hφ : ⇑φ '' {σ : Equiv.Perm (Fin n) | σ * σ = 1 ∧ σ.support.card = 2 * 1}
      = {σ : Equiv.Perm (Fin n) | σ * σ = 1 ∧ σ.support.card = 2 * j}) :
    n = 6 ∧ j = 3

end WantedExt.GroupTheory.TranspositionClassImageRestrictionWanted
