/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Multiset.DershowitzManna
import Mathlib.Algebra.Order.Sub.Unbundled.Basic

/-!
# The multiset extension of a relation

The multiset extension `Relation.MultisetExtension r` of a binary relation `r` relates finite
multisets: `S₁` is above `S₂` when `S₂` arises from `S₁` by replacing a nonempty part of `S₁` by
elements that are each below, for `r`, some element of that part. For the strict order `>` of a
preorder it is Mathlib's Dershowitz–Manna ordering read in the other direction
(`Relation.multisetExtension_gt_iff_isDershowitzMannaLT`).

## References

* [U. Waldmann, *Automated Reasoning* (Section 1.4, pp. 8–9)][waldmann2019ar1]
  (not read; unverified)
-/

@[expose] public section

namespace Relation

variable {α : Type*} [DecidableEq α]

/-- **Multiset extension of a relation.** Let $\succ$ be a binary relation `r` on a type `α`.
When α is nonempty, (α, r) is an abstract reduction system in the sense of the roadmap. The
multiset extension $\succ_{\mathrm{mul}}$ of $\succ$ relates finite multisets over `α`
(`Multiset α`): $S_1 \succ_{\mathrm{mul}} S_2$ when there are finite multisets $X$ and $Y$ with
$\emptyset \ne X \subseteq S_1$, $S_2 = (S_1 - X) \cup Y$ and, for every $y \in Y$, some
$x \in X$ with $x \succ y$.

Conventions: $S \cup T$ is the sum `S + T` (multiplicities add, unlike Mathlib's `∪`);
$S - T$ is the truncated difference `S - T`; $X \subseteq S_1$ is `X ≤ S₁` (multiplicities
compare, unlike Mathlib's `⊆`).

So $S_2$ arises from $S_1$ by replacing a nonempty part $X$ of $S_1$ by elements that are each
below some element of $X$. The replacement $Y$ may be empty, so removing a nonempty part of a
multiset gives a multiset below it, and the empty multiset is above no multiset. The definition
does not need `α` to be nonempty.

Source: [U. Waldmann, *Automated Reasoning* (Section 1.4, pp. 8–9)][waldmann2019ar1]
(not read; unverified). -/
def MultisetExtension (r : α → α → Prop) (S₁ S₂ : Multiset α) : Prop :=
  ∃ X Y : Multiset α, X ≠ 0 ∧ X ≤ S₁ ∧ S₂ = S₁ - X + Y ∧ ∀ y ∈ Y, ∃ x ∈ X, r x y

/-- **The multiset extension of `>` is the Dershowitz–Manna ordering.** For a preorder on `α`,
$S_1$ is above $S_2$ in the multiset extension of the strict order $>$ exactly when $S_2$ is below
$S_1$ in Mathlib's Dershowitz–Manna ordering `Multiset.IsDershowitzMannaLT`. -/
theorem multisetExtension_gt_iff_isDershowitzMannaLT [Preorder α] {S₁ S₂ : Multiset α} :
    MultisetExtension (· > ·) S₁ S₂ ↔ Multiset.IsDershowitzMannaLT S₂ S₁ := by
  constructor
  · rintro ⟨X, Y, hX, hXS, rfl, hY⟩
    exact ⟨S₁ - X, Y, X, hX, rfl, (tsub_add_cancel_of_le hXS).symm, hY⟩
  · rintro ⟨X, Y, Z, hZ, rfl, rfl, hY⟩
    exact ⟨Z, Y, hZ, Multiset.le_add_left _ _, by rw [add_tsub_cancel_right], hY⟩

end Relation
