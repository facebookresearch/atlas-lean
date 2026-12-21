/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Data.Finset.Sum
import Mathlib.Tactic

/-!
# Overflow capacity in choice dictionaries

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static dictionary example, pp. 66–67; §4.1.1, Definition 4.1, p. 81. Vadhan analyzes a
collision-free dictionary and gives a neighborhood expansion definition. The exact stash size for
arbitrary key choices follows here from the finite marriage theorem.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.ChoiceTableStashDeficiency
open Finset
variable {K B : Type*} [DecidableEq B]

/-- **Allowed slots with a common stash.** Each key can use one of its prescribed table
slots, or any of the additional spill slots indexed separately. Distinguishing the slot types
prevents an ordinary slot from being counted as extra storage.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static dictionary example, pp. 66–67; §4.1.1, Definition 4.1, p. 81. Vadhan's dictionary
has a single hashed address per key. Multiple choices and a shared stash are introduced here. -/
def slots (A : K → Finset B) (s : ℕ) (i : K) := (A i).disjSum (univ : Finset (Fin s))

/-- **Deficiency of a key set.** Count keys in excess of the size of their collective
neighborhood of table slots, returning zero if they fit. This gives a lower bound on the
number of those keys that any placement must move into the stash.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static dictionary example, pp. 66–67; §4.1.1, Definition 4.1, p. 81. Vadhan defines
vertex expansion using neighborhood size. This additive shortage concerns storage feasibility. -/
def shortage (A : K → Finset B) (T : Finset K) := T.card-(T.biUnion A).card

/-- **A tight key set determines the smallest possible stash.** For finite keys and finite
choice sets of ordinary slots, there exists a witness set whose deficiency equals the minimum
number of shared overflow slots allowing an injective placement. Equivalently, a proposed
stash size works precisely when it covers every subset deficiency. The empty key set has
zero deficiency; empty choice lists and unused ordinary slots are both allowed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static dictionary example, pp. 66–67; §4.1.1, Definition 4.1, p. 81. Vadhan gives an
upper bound for the space of a collision-free static dictionary. This matching characterization
with an attained worst subset uses the finite marriage theorem. -/
theorem minimum [Finite K] (A : K → Finset B) :
    ∃ T : Finset K, (∀ U, shortage A U ≤ shortage A T) ∧ ∀ s : ℕ,
      (∃ f : K → B ⊕ Fin s, Function.Injective f ∧ ∀ i,f i ∈ slots A s i) ↔ shortage A T ≤ s := by
  classical
  let _ := Fintype.ofFinite K
  obtain ⟨T,_,maxim⟩ := (univ : Finset (Finset K)).exists_max_image (shortage A) univ_nonempty
  refine ⟨T,fun U ↦ maxim U (mem_univ _),?_⟩; intro s
  rw [← all_card_le_biUnion_card_iff_exists_injective]
  have count (U : Finset K) (ne : U.Nonempty) :
      (U.biUnion (slots A s)).card = (U.biUnion A).card+s := by
    have union : U.biUnion (slots A s) = (U.biUnion A).disjSum (univ : Finset (Fin s)) := by
      ext z; cases z with
      | inl j => simp [slots]
      | inr j => simpa [slots] using (show ∃ i, i ∈ U from ne)
    rw [union,card_disjSum,card_univ,Fintype.card_fin]
  constructor
  · intro h; by_cases ne : T.Nonempty
    · have z := h T; rw [count T ne] at z; unfold shortage; omega
    · simp [not_nonempty_iff_eq_empty.mp ne,shortage]
  · intro h U; by_cases ne : U.Nonempty
    · rw [count U ne]; have z := (maxim U (mem_univ _)).trans h; unfold shortage at z; omega
    · simp [not_nonempty_iff_eq_empty.mp ne]

end MathlibExt.Combinatorics.ChoiceTableStashDeficiency
