/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

/-!
# First hits along permutation chains

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.9, p. 77; §4.2, hitting properties, pp. 93–95. Vadhan asks about hitting samplers
and studies walk hitting. The probes here are nested sets along a without-replacement order, not
independent points or an expander walk.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.PermutationChainFirstHit
open Finset
variable {I : Type*} [DecidableEq I]

/-- **Histogram of the earliest marked prefix.** Order all elements of $S$ and inspect
its prefix sets, including the empty set. The result is the first marked set, or none
when all are avoided. If $S$ is empty, its one (empty) order contributes one to `some ∅` if
the empty set is marked and one to `none` otherwise. If $S$ is nonempty, each order has a
unique last element, so the count sums over that element: the answer of the shorter order is
kept if present, and a new hit at $S$ is possible only after a shorter order with no hit.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.9, p. 77; §4.2, hitting properties, pp. 93–95. Vadhan asks about hitting
samplers. This recursion counts hits among the dependent prefix sets of a permutation. -/
def tally (marked : Finset I → Bool) (S : Finset I) (answer : Option (Finset I)) : ℕ :=
  if S=∅ then (if answer=(if marked ∅ then some ∅ else none) then 1 else 0) else
    match answer with
    | none => if marked S then 0 else ∑ i ∈ S.attach,tally marked (S.erase i.val) none
    | some T => (∑ i ∈ S.attach,tally marked (S.erase i.val) (some T))+
        (if T=S ∧ marked S=true then ∑ i ∈ S.attach,tally marked (S.erase i.val) none else 0)
termination_by S.card
decreasing_by all_goals exact card_erase_lt_of_mem (by simp)

/-- **A first hit factors at its exact subset.** For any chosen family of marked sets,
orders of $S$ first hitting at $T$ exist only if $T\subseteq S$. If it is a subset, the
count is the number of orders first hitting at the very top of $T$, times the factorial of
$|S|-|T|$: every remaining element may be appended in arbitrary order. In particular this
separates internal avoidance from suffix multiplicity, with no product-independence claim
about the probes. For a nonempty $T$, its internal count when marked is the sum of the
safe-order counts obtained by deleting each possible last element.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.9, p. 77; §4.2, hitting properties, pp. 93–95. The book discusses hitting
probabilities of finite samplers and walks. The exact first-subset distribution and factorial
suffix factor are derived here. -/
theorem factor (m : Finset I → Bool) (S T : Finset I) : tally m S (some T)=
    if T ⊆ S then tally m T (some T)*(S.card-T.card).factorial else 0 := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases eq : T=S
    · subst T; simp
    by_cases empty : S=∅
    · subst S; have no : ¬T ⊆ ∅ := fun e ↦ eq (subset_empty.mp e)
      rw [tally,ite_eq_right no]; simp [eq]
    rw [tally]; simp only [empty,eq,false_and,ite_false,add_zero]
    by_cases sub : T ⊆ S
    · rw [ite_eq_left sub]
      have gap : 0<S.card-T.card :=
        Nat.sub_pos_of_lt (card_lt_card (ssubset_of_subset_of_ne sub eq))
      have row (i : S) : tally m (S.erase i.val) (some T)=
          if i.val ∈ T then 0 else tally m T (some T)*(S.card-T.card-1).factorial := by
        rw [ih _ (erase_ssubset i.property)]; by_cases t : i.val ∈ T
        · rw [ite_eq_left t,ite_eq_right (fun e ↦ (notMem_erase i.val S) (e t))]
        · rw [ite_eq_right t,ite_eq_left (by
            intro j hj; exact mem_erase.mpr ⟨fun e ↦ t (e ▸ hj),sub hj⟩)]
          rw [card_erase_of_mem i.property]; congr 2; omega
      simp_rw [row]; rw [sum_attach S (fun i ↦ if i ∈ T then 0 else _)]
      rw [sum_ite]; simp only [sum_const_zero,zero_add,sum_const,nsmul_eq_mul];
      have set : S.filter (fun i ↦ i ∉ T)=S \ T := by ext; simp
      rw [set,card_sdiff_of_subset sub]
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero gap.ne'
      rw [hk,Nat.factorial_succ]; simp; ring
    · rw [ite_eq_right sub]; apply sum_eq_zero; intro i _
      rw [ih _ (erase_ssubset i.property),ite_eq_right (fun e ↦ sub (e.trans (erase_subset _ _)))]

end MathlibExt.Combinatorics.PermutationChainFirstHit
