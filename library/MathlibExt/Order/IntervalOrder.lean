/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Bool.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Preorder.Chain
public import Mathlib.Order.Sum.Order
import Mathlib.Data.Set.Card

/-!
# Interval orders

Fishburn's forbidden subposet theorem for finite interval orders and the characterization
of $2+2$-free posets by their strict down-sets and up-sets. The disjoint sum of two copies
of the chain `false < true` is the poset $2+2$.
-/

open Set

namespace MathlibExt.Order

variable (α : Type*) [PartialOrder α]

/-- **Interval order.** A poset $P$ is an interval order if each $x \in P$ can be assigned a
nonempty closed real interval $[l(x), r(x)]$ so that $x < y$ if and only if $r(x) < l(y)$
for all $x,y \in P$. Point intervals are allowed. The empty poset is included.

Source: P. C. Fishburn, *Intransitive indifference with unequal indifference intervals*,
Journal of Mathematical Psychology 7(1) (1970), 144–149. -/
public abbrev IsIntervalOrder : Prop :=
  ∃ l r : α → ℝ, (∀ x, l x ≤ r x) ∧ ∀ x y, x < y ↔ r x < l y

-- Two strict comparisons without either cross-comparison give an induced copy of 2+2.
private theorem noTwoPlusTwo_iff_cross :
    IsEmpty ((Bool ⊕ Bool) ↪o α) ↔ ∀ a b c d : α, a < b → c < d → a < d ∨ c < b := by
  constructor
  · intro h a b c d hab hcd
    by_contra hcross
    obtain ⟨had, hcb⟩ := not_or.mp hcross
    -- Equality at either diagonal would force the opposite strict comparison.
    have had' : ¬ a ≤ d := by
      intro hle
      rcases hle.lt_or_eq with hlt | rfl
      · exact had hlt
      · exact hcb (hcd.trans hab)
    have hcb' : ¬ c ≤ b := by
      intro hle
      rcases hle.lt_or_eq with hlt | rfl
      · exact hcb hlt
      · exact had (hab.trans hcd)
    let f : Bool ⊕ Bool → α :=
      Sum.elim (fun i => if i then b else a) (fun i => if i then d else c)
    apply h.false
    refine OrderEmbedding.ofMapLEIff f ?_
    rintro (i | i) (j | j) <;> cases i <;> cases j <;>
      simp [f, Bool.false_lt_true.not_ge] <;> grind
  · intro h
    refine ⟨fun e => ?_⟩
    have cross := h _ _ _ _ (e.strictMono (Sum.inl_lt_inl_iff.mpr Bool.false_lt_true))
      (e.strictMono (Sum.inr_lt_inr_iff.mpr Bool.false_lt_true))
    simp at cross

private theorem chain_iff_cross {β : Type*} (r : β → β → Prop) :
    IsChain (· ⊆ ·) (range fun y => {x | r x y}) ↔
      ∀ a b c d, r a b → r c d → r a d ∨ r c b := by
  constructor
  · intro h a b c d hab hcd
    rcases h.total (mem_range_self b) (mem_range_self d) with hbd | hdb
    · exact Or.inl (hbd hab)
    · exact Or.inr (hdb hcd)
  · rintro h _ ⟨b, rfl⟩ _ ⟨d, rfl⟩ _
    by_contra hne
    obtain ⟨hbd, hdb⟩ := not_or.mp hne
    obtain ⟨a, hab, had⟩ := not_subset.mp hbd
    obtain ⟨c, hcd, hcb⟩ := not_subset.mp hdb
    exact (h a b c d hab hcd).elim had hcb

/-- **Down-set characterization.** A poset $P$ contains no induced copy of $2+2$, two
chains of two elements with no comparisons between the chains, if and only if its strict
down-sets $D(y) = \{x \in P : x < y\}$ are linearly ordered by inclusion. The same equivalence
holds for the strict up-sets $U(y) = \{x \in P : y < x\}$. This includes the empty poset.

Source: P. C. Fishburn, *Intransitive indifference with unequal indifference intervals*,
Journal of Mathematical Psychology 7(1) (1970), 144–149. -/
public theorem twoPlusTwo_free_iff_isChain :
    (IsEmpty ((Bool ⊕ Bool) ↪o α) ↔ IsChain (· ⊆ ·) (range (Iio : α → Set α))) ∧
    (IsEmpty ((Bool ⊕ Bool) ↪o α) ↔ IsChain (· ⊆ ·) (range (Ioi : α → Set α))) := by
  rw [noTwoPlusTwo_iff_cross]
  refine ⟨(chain_iff_cross (β := α) (· < ·)).symm, ?_⟩
  refine Iff.trans ?_ (chain_iff_cross (fun x y : α => y < x)).symm
  exact ⟨fun h a b c d hab hcd => (h b a d c hab hcd).symm,
    fun h a b c d hab hcd => (h b a d c hab hcd).symm⟩

/-- **Fishburn's theorem.** A finite poset $P$, possibly empty, is an interval order if and
only if it has no induced copy of $2+2$, two chains of two elements with no comparisons
between the chains. An interval order assigns a nonempty closed real interval $[l(x), r(x)]$
to each $x \in P$ so that $x < y$ if and only if $r(x) < l(y)$ for all $x,y \in P$.

Source: P. C. Fishburn, *Intransitive indifference with unequal indifference intervals*,
Journal of Mathematical Psychology 7(1) (1970), 144–149. -/
public theorem isIntervalOrder_iff_twoPlusTwo_free [Finite α] :
    IsIntervalOrder α ↔ IsEmpty ((Bool ⊕ Bool) ↪o α) := by
  constructor
  · rintro ⟨l, r, _, h⟩
    apply (noTwoPlusTwo_iff_cross α).mpr
    intro a b c d hab hcd
    rcases le_total (l b) (l d) with hbd | hdb
    · exact Or.inl ((h a d).mpr (((h a b).mp hab).trans_le hbd))
    · exact Or.inr ((h c b).mpr (((h c d).mp hcd).trans_le hdb))
  · intro h
    have chain := (twoPlusTwo_free_iff_isChain α).1.mp h
    -- Take the union of all strict down-sets missing x. It contains D(x) and is
    -- strictly contained in every strict down-set that contains x.
    let R (x : α) : Set α := {z | ∃ t, ¬ x < t ∧ z < t}
    have sub (x y : α) (hxy : ¬ x < y) : Iio y ⊆ R x := fun _ hz => ⟨y, hxy, hz⟩
    refine ⟨fun x => (Iio x).ncard, fun x => (R x).ncard, ?_, ?_⟩
    · intro x
      exact Nat.cast_le.mpr (ncard_le_ncard (sub x x (lt_irrefl x)))
    · intro x y
      rw [Nat.cast_lt]
      constructor
      · intro hxy
        refine ncard_lt_ncard ⟨?_, fun hsub => ?_⟩
        · rintro z ⟨t, hxt, hzt⟩
          rcases chain.total (mem_range_self t) (mem_range_self y) with hty | hyt
          · exact hty hzt
          · exact (hxt (hyt hxy)).elim
        · obtain ⟨t, hxt, hxt'⟩ := hsub hxy
          exact hxt hxt'
      · intro hlt
        by_contra hxy
        exact hlt.not_ge (ncard_le_ncard (sub x y hxy))

end MathlibExt.Order
