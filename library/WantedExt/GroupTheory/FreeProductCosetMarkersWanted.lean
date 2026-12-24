/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.CoprodI
public import Mathlib.GroupTheory.Finiteness

/-!
# Coset markers in a free product

The two factors are indexed by `false` for `G × Multiplicative ℤ` and `true` for `H`.
`Monoid.CoprodI.Word.equiv` gives the reduced word of each free product element.
-/

namespace Monoid.CoprodI

universe u

open Classical in
/-- Let $G$ be a finitely generated group, $K = G \times \mathbb Z$, and $H$ a finite group
with at least two elements. Fix $a \ne 1$ in $H$. In $K * H$, mark a word precisely when its
reduced form ends in the letter $a$ from $H$; in particular the empty word is unmarked.
Each left coset $wH$ contains exactly one marked element and each left coset $wK$ contains at
most one. The finite generation of $G$ and the finiteness and nontriviality of $H$ specify
the setting of the domino problem rather than the marking rule.

Source: [N. Aubrun, S. Barbieri and M. Sablik, *A notion of effectiveness for subshifts on
finitely generated groups*, Theoretical Computer Science 661 (2017), 35–55,
doi:10.1016/j.tcs.2016.11.033; arXiv:1412.2582v3 (proof of Theorem 3.7, pp. 27–28,
reduced-word marker construction)][aubrun2017effectiveness] (not read; unverified). -/
public theorem_wanted freeProduct_coset_markers (G H : Type u) [Group G] [_fg : Group.FG G]
    [Group H] [_fin : Finite H] [_nt : Nontrivial H] (a : H) (ha : a ≠ 1) :
    let F : Bool → Type u := fun b => bif b then H else G × Multiplicative ℤ
    letI : ∀ b, Group (F b) := Bool.rec (motive := fun b => Group (F b))
      (inferInstance : Group (G × Multiplicative ℤ)) (inferInstance : Group H)
    let marked (x : Monoid.CoprodI F) := (Word.equiv x).toList.getLast? = some ⟨true, a⟩
    ∀ w : Monoid.CoprodI F,
      (∃! h : H, marked (w * of (M := F) (i := true) h)) ∧
      ∀ k k' : G × Multiplicative ℤ, marked (w * of (M := F) (i := false) k) →
        marked (w * of (M := F) (i := false) k') → k = k'

end Monoid.CoprodI
