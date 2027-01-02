/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.BourbakiWitt
import Mathlib.Order.Zorn

/-!
# The Abian–Brown fixed-point theorem

For a monotone self-map `f`, the points `y` with `y ≤ f y` are closed under suprema of
nonempty chains. Zorn's lemma gives a maximal such point above any given one, and applying
`f` to that maximal point shows that it is fixed.
-/

public section

open ChainCompletePartialOrder

namespace Monotone

/-- **Abian–Brown fixed-point theorem.** Let $P$ be a partially ordered set in which every
nonempty chain has a least upper bound. If $f : P \to P$ is monotone and $x \in P$ satisfies
$x \le f(x)$, then there is a point $p \in P$ with $x \le p$ and $f(p) = p$.

Source: S. Abian and A. B. Brown, *A theorem on partially ordered sets, with applications to
fixed point theorems*, Canadian Journal of Mathematics 13 (1961), pp. 78–82. -/
theorem exists_ge_isFixedPt {P : Type*} [ChainCompletePartialOrder P] {f : P → P}
    (hf : Monotone f) {x : P} (hx : x ≤ f x) : ∃ p ≥ x, Function.IsFixedPt f p := by
  have ⟨p, hxp, hp⟩ := zorn_le_nonempty₀ {y | y ≤ f y} ?_ x hx
  · exact ⟨p, hxp, hp.eq_of_ge (hf hp.1) hp.1⟩
  · intro c hc hchain y hy
    let C : NonemptyChain P := ⟨c, ⟨y, hy⟩, hchain⟩
    refine ⟨cSup C, cSup_le C _ ?_, fun z hz ↦ le_cSup C z hz⟩
    exact fun z hz ↦ le_trans (hc hz) (hf (le_cSup C z hz))

end Monotone
