/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Truncated eviction audits for anonymous bucket fibers

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, finite dictionary addresses, pp. 66–67. Vadhan describes finite dictionaries stored by
address. The one-bit loss-of-occupancy oracle and its truncated identifiability are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.SmallEvictionBucketInventory
open Finset
variable {I B C : Type*} [Fintype I] [DecidableEq B]

/-- **An eviction detector bit.** Drop all keys in $S$ from the original finite
address table. The detector fires if any previously occupied bucket becomes empty.
Unused addresses never fire the detector; it does not report which bucket emptied.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, finite dictionary addresses, pp. 66–67. Vadhan models finite dictionaries via hash
addresses. This readout reveals only a drop in the number of occupied buckets. -/
def dark (h : I → B) (S : Finset I) := ∃ i : I,∀ j,h j=h i → j ∈ S

private def fiber (h : I → B) (i : I) := univ.filter (fun j ↦ h j=h i)

private theorem minimal (h : I → B) (S : Finset I) :
    (dark h S ∧ ∀ T ⊂ S,¬dark h T) ↔ ∃ i,S=fiber h i := by
  classical
  have hit i : dark h (fiber h i) := ⟨i,fun j eq ↦ mem_filter.mpr ⟨mem_univ _,eq⟩⟩
  constructor
  · rintro ⟨⟨i,all⟩,small⟩; refine ⟨i,?_⟩
    have sub : fiber h i ⊆ S := fun j hj ↦ all j (mem_filter.mp hj).2
    exact (eq_of_le_of_not_lt sub (fun lt ↦ small _ lt (hit i))).symm
  · rintro ⟨i,rfl⟩; refine ⟨hit i,?_⟩; intro T lt ⟨j,hj⟩
    have eq : h j=h i := (mem_filter.mp (lt.subset (hj j rfl))).2
    apply lt.not_ge; intro k hk; exact hj k ((mem_filter.mp hk).2.trans eq.symm)

private theorem rep {A : Type*} [DecidableEq A] (a : I → A) (S : Finset I) :
    (∃ i : I,∀ j,j ∈ S ↔ a j=a i) ↔ ∃ i,S=fiber a i := by
  constructor <;> rintro ⟨i,eq⟩ <;> refine ⟨i,?_⟩
  · ext j; simpa [fiber] using eq j
  · intro j; rw [eq]; simp [fiber]

private theorem inc {A A' : Type*} [DecidableEq A] [DecidableEq A'] (a : I → A) (a' : I → A')
    (S : Finset I) (k : ℕ) (small : S.card ≤ k)
    (ok : ∀ T : Finset I,T.card≤k → (∃ i,T=fiber a i) → ∃ j,T=fiber a' j)
    (yes : dark a S) : dark a' S := by
  obtain ⟨i,hi⟩ := yes; have sub : fiber a i ⊆ S := fun j hj ↦ hi j (mem_filter.mp hj).2
  obtain ⟨j,hj⟩ := ok (fiber a i) ((card_le_card sub).trans small) ⟨i,rfl⟩
  exact ⟨j,fun r hr ↦ sub (hj ▸ mem_filter.mpr ⟨mem_univ _,hr⟩)⟩

omit [Fintype I] [DecidableEq B] in
/-- **What all budget-limited eviction bits disclose.** Compare any two address
tables on the same finite key set; their address alphabets need not coincide. Detector
bits agree on all deletions of at most $k$ keys exactly when the two tables have the same
nonempty key fibers of size at most $k$. Above the budget, repartitioning the remaining
keys into larger fibers is invisible. For distinct unlabeled partitions the least size
of a differing fiber is exactly the least number of deletions in a distinguishing query.
This uses Boolean readings rather than the number or identity of emptied buckets.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, finite dictionary addresses, pp. 66–67. Vadhan uses finite address tables. The minimal
positive deletion queries and exact identifiability threshold are proved here. -/
theorem inventory [Finite I] (h : I → B) (g : I → C) :
    let F := fun S : Finset I ↦ ∃ i : I,∀ j,j ∈ S ↔ h j=h i
    let G := fun S : Finset I ↦ ∃ i : I,∀ j,j ∈ S ↔ g j=g i
    let bad := fun S : Finset I ↦ ¬(dark h S ↔ dark g S)
    let different := fun S : Finset I ↦ ¬(F S ↔ G S)
    (∀ k,(∀ S : Finset I,S.card≤k → (dark h S ↔ dark g S)) ↔
      ∀ S : Finset I,S.card≤k → (F S ↔ G S)) ∧
      ∀ k,(∃ S : Finset I,S.card=k ∧ bad S ∧ ∀ T : Finset I,T.card<k → ¬bad T) ↔
        ∃ S : Finset I,S.card=k ∧ different S ∧ ∀ T : Finset I,T.card<k → ¬different T := by
  classical
  let := Fintype.ofFinite I
  intro F G bad different
  have same k : (∀ S : Finset I,S.card≤k → (dark h S ↔ dark g S)) ↔
      ∀ S : Finset I,S.card≤k → (F S ↔ G S) := by
    constructor
    · intro eq S small; dsimp only [F,G]; rw [rep h S,rep g S,← minimal,← minimal,eq S small]
      have all T (lt : T ⊂ S) : dark h T ↔ dark g T := eq T ((card_lt_card lt).le.trans small)
      grind
    · intro eq S small
      have repEq T (ht : T.card≤k) : (∃ i,T=fiber h i) ↔ ∃ j,T=fiber g j :=
        (rep h T).symm.trans ((eq T ht).trans (rep g T))
      exact ⟨inc h g S k small (fun T ht ↦ (repEq T ht).mp),
        inc g h S k small (fun T ht ↦ (repEq T ht).mpr)⟩
  refine ⟨same,?_⟩; intro k
  have costs (U : Finset I → Prop) :
      (∃ S : Finset I,S.card=k ∧ U S ∧ ∀ T : Finset I,T.card<k → ¬U T) ↔
      (¬∀ S : Finset I,S.card≤k → ¬U S) ∧ ∀ n<k,∀ T : Finset I,T.card≤n → ¬U T := by
    constructor
    · rintro ⟨S,sz,yes,no⟩; exact ⟨fun v ↦ v S sz.le yes,fun n nk T tn ↦ no T (tn.trans_lt nk)⟩
    · rintro ⟨non,no⟩; push Not at non; obtain ⟨S,le,yes⟩ := non
      refine ⟨S,?_,yes,fun T lt ↦ no T.card lt T le_rfl⟩
      apply le_antisymm le; by_contra! lt; exact no S.card lt S le_rfl yes
  rw [costs,costs]
  have equivalence n : (∀ S : Finset I,S.card≤n → ¬bad S) ↔
      ∀ S : Finset I,S.card≤n → ¬different S := by
    simpa [bad,different] using same n
  simp_rw [equivalence]

end MathlibExt.Combinatorics.SmallEvictionBucketInventory
