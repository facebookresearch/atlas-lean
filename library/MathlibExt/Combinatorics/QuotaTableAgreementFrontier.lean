/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Per-bucket retention under new table quotas

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, finite dictionary tables, pp. 66–67. Vadhan describes dictionaries indexed by hash
addresses. The quota migration problem and simultaneous retention formula are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.QuotaTableAgreementFrontier
open Finset
variable {I B : Type*} [Fintype I] [DecidableEq B]

/-- **Keys retained at one address.** Compare the original assignment with the
assignment obtained by permuting the slots of a given target table. Retention counts
keys that keep this particular address, regardless of their specific new slot.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, finite dictionary tables, pp. 66–67. Vadhan uses tables of hash addresses. Here the
target table fixes the quota of every bucket and the permutation assigns its slots. -/
def kept (x y : I → B) (σ : Equiv.Perm I) (b : B) :=
  univ.filter (fun i ↦ x i=b ∧ y (σ i)=b)

/-- **Simultaneously sharp retention at every bucket.** For two finite tables on
the same keys, allow the target slots to be assigned by any permutation. Each bucket
can retain at most the lesser of its old and target size. Some permutation reaches
these bounds everywhere at once. It thus minimizes the total address-change penalty
for every assignment of natural-number costs depending on the original bucket.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, finite dictionary tables, pp. 66–67. Vadhan specifies finite address tables for hashing.
The simultaneous migration optimum under revised quotas is proved here. -/
theorem frontier [Fintype B] (x y : I → B) :
    let count := fun (u : I → B) b ↦ (univ.filter (fun i ↦ u i=b)).card
    let top := fun b ↦ min (count x b) (count y b)
    let cost := fun (w : B → ℕ) σ ↦ ∑ b,w b*(count x b-(kept x y σ b).card)
    (∀ σ b,(kept x y σ b).card≤top b) ∧ ∃ σ : Equiv.Perm I,
      (∀ b,(kept x y σ b).card=top b) ∧ ∀ w τ,cost w σ≤cost w τ := by
  classical
  intro count top cost
  let old := fun b ↦ univ.filter (fun i ↦ x i=b)
  let new := fun (σ : Equiv.Perm I) b ↦ univ.filter (fun i ↦ y (σ i)=b)
  have sz σ b : (new σ b).card=count y b := by
    apply card_bij (fun i _ ↦ σ i)
    · intro i hi; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
    · intro _ _ _ _ eq; exact σ.injective eq
    · intro j hj
      exact ⟨σ.symm j,mem_filter.mpr ⟨mem_univ _,by simpa using (mem_filter.mp hj).2⟩,by simp⟩
  have subs σ b : kept x y σ b ⊆ old b ∧ kept x y σ b ⊆ new σ b := by
    constructor <;> intro i hi
    · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩
    · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.2⟩
  have bound σ b : (kept x y σ b).card≤top b := by
    exact le_min (card_le_card (subs σ b).1) ((card_le_card (subs σ b).2).trans_eq (sz σ b))
  let good := fun (σ : Equiv.Perm I) ↦ univ.filter (fun i ↦ x i=y (σ i))
  obtain ⟨σ,_,best⟩ := exists_max_image univ (fun σ ↦ (good σ).card) univ_nonempty
  have all b : (kept x y σ b).card=top b := by
    by_contra bad; have lt := lt_of_le_of_ne (bound σ b) bad
    have missing {S T : Finset I} (lt : S.card<T.card) : ∃ i ∈ T,i ∉ S := by
      by_contra! h; exact lt.not_ge (card_le_card h)
    obtain ⟨i,oi,ki⟩ := missing (T := old b) (S := kept x y σ b)
      (lt_of_lt_of_le lt (min_le_left ..))
    obtain ⟨j,nj,kj⟩ := missing (T := new σ b) (S := kept x y σ b)
      (by rw [sz]; exact lt_of_lt_of_le lt (min_le_right ..))
    have xi : x i=b := (mem_filter.mp oi).2; have yj : y (σ j)=b := (mem_filter.mp nj).2
    have yi : y (σ i)≠b := fun h ↦ ki (mem_filter.mpr ⟨mem_univ _,xi,h⟩)
    have xj : x j≠b := fun h ↦ kj (mem_filter.mpr ⟨mem_univ _,h,yj⟩)
    let τ := (Equiv.swap i j).trans σ
    have keep : good σ ⊆ good τ := by
      intro k hk; have h := (mem_filter.mp hk).2
      have ni : k≠i := by rintro rfl; exact yi (h.symm.trans xi)
      have nj : k≠j := by rintro rfl; exact xj (h.trans yj)
      exact mem_filter.mpr ⟨mem_univ _,by simpa [τ,Equiv.swap_apply_of_ne_of_ne ni nj] using h⟩
    have win : i ∈ good τ := mem_filter.mpr ⟨mem_univ _,by simpa [τ] using xi.trans yj.symm⟩
    have prev : i ∉ good σ := fun hi ↦ yi ((mem_filter.mp hi).2.symm.trans xi)
    exact (not_lt_of_ge (best τ (mem_univ _))) (card_lt_card (lt_of_le_of_ne keep
      (fun eq ↦ prev (eq ▸ win))))
  refine ⟨bound,σ,all,?_⟩; intro w τ; apply sum_le_sum; intro b _
  rw [all]; exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (bound τ b) _)

end MathlibExt.Combinatorics.QuotaTableAgreementFrontier
