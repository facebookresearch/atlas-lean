/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Preference.StrictPref
public import MathlibExt.Order.StrictTotalOrder
import Mathlib.Order.RelClasses

/-!
# Weak orders without ties are strict total orders

## References

* ATLAS, *Weak orders without ties are strict total orders*, statement and proof:
  https://facebookresearch.github.io/atlas-lean/roadmap/Order/ordered-sets/strict-total-orders/weak-orders-without-ties-are-strict-total-orders/
-/

namespace MathlibExt.Economics.Preference

/-- **Weak orders without ties are strict total orders.** On any type $\alpha$, the strict part
of a complete transitive preference $\succsim$ is irreflexive and transitive, where $a \succ b$
means $a \succsim b$ and not $b \succsim a$. If $a \succsim b$ and $b \succsim a$ imply $a = b$,
then $\succ$ is the relation of a strict total order, and $a \succsim b$ holds exactly when
$a = b$ or $a \succ b$. Conversely, for every strict total order $\succ$ on $\alpha$, the relation
given by $a = b$ or $a \succ b$ is a complete transitive preference without ties between distinct
elements, and its strict part is $\succ$.
The strict and weak comparisons have the same orientation; $\alpha$ may be empty.

Source: ATLAS, *Weak orders without ties are strict total orders*, statement and proof. -/
public theorem weak_order_strict_total_order {α : Type*} :
    (∀ P : Preference α, IsStrictOrder α P.StrictPref ∧
      (Std.Antisymm P.R → ∃ S : Order.StrictTotalOrder α, S.lt = P.StrictPref ∧
        ∀ a b, P.R a b ↔ a = b ∨ S.lt a b)) ∧
    (∀ S : Order.StrictTotalOrder α, ∃ P : Preference α,
      (∀ a b, P.R a b ↔ a = b ∨ S.lt a b) ∧ Std.Antisymm P.R ∧ P.StrictPref = S.lt) := by
  constructor
  · intro P
    have hstrict : IsStrictOrder α P.StrictPref :=
      { irrefl := fun _ h => h.2 h.1
        trans := fun _ _ _ hab hbc =>
          ⟨P.trans hab.1 hbc.1, fun hca => hbc.2 (P.trans hca hab.1)⟩ }
    refine ⟨hstrict, fun h => ?_⟩
    let S : Order.StrictTotalOrder α :=
      { lt := P.StrictPref
        irrefl := hstrict.irrefl
        trans := hstrict.trans _ _ _
        total := by
          intro a b hne
          rcases P.complete a b with hab | hba
          · exact Or.inl ((P.strictPref_iff_not_reverse a b).mpr
              fun hba => hne (h.antisymm a b hab hba))
          · exact Or.inr ((P.strictPref_iff_not_reverse b a).mpr
              fun hab => hne (h.antisymm a b hab hba)) }
    refine ⟨S, rfl, fun a b => ⟨fun hab => ?_, ?_⟩⟩
    · by_cases hba : P.R b a
      · exact Or.inl (h.antisymm a b hab hba)
      · exact Or.inr ⟨hab, hba⟩
    · rintro (rfl | hlt)
      · exact (P.complete a a).elim id id
      · change P.StrictPref a b at hlt
        exact hlt.1
  · intro S
    let order : PartialOrder α := partialOrderOfSO S.lt
    let P : Preference α :=
      { R := (· ≤ ·)
        complete := fun a b => by
          rcases trichotomous_of S.lt a b with hab | rfl | hba
          · exact Or.inl (le_of_lt hab)
          · exact Or.inl le_rfl
          · exact Or.inr (le_of_lt hba)
        trans := le_trans }
    refine ⟨P, fun _ _ => Iff.rfl, ⟨fun _ _ => le_antisymm⟩, ?_⟩
    funext a b
    exact propext (lt_iff_le_not_ge (a := a) (b := b)).symm

end MathlibExt.Economics.Preference
