/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! # Counting consistent completions of fixed-state DFA observations -/

@[expose] public section
namespace TraceTables

/-- **Observations are compatible when a named entry never has two different values.**
Repeating a report is allowed. This predicate concerns named coordinates of a fixed table,
not the problem of finding a state assignment for partially observed words.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§2.2, deterministic finite automata and transitions, pp. 23–25,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The text defines
deterministic transition and acceptance tables. Defined here. -/
def Compatible {K V : Type*} (xs : List (K × V)) :=
  ∀ k a b, (k,a) ∈ xs → (k,b) ∈ xs → a=b

/-- **The free coordinates are the keys with no observation.**
The key space is finite; a coordinate named several times is still removed just once.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§2.2, deterministic finite automata and transitions, pp. 23–25,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The text defines
deterministic transition and acceptance tables. Defined here. -/
def free {K V : Type*} [Fintype K] [DecidableEq K] (xs : List (K × V)) :=
  (Finset.univ : Finset K) \ (xs.map Prod.fst).toFinset

/-- **Count the total tables extending a finite list of observations.**
The keys and values belong to finite types. With compatible reports each unobserved key
has an independent choice of value. Incompatible reports have no completion. No ordering
or uniqueness of the reports is required.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§2.2, deterministic finite automata and transitions, pp. 23–25,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The text defines
deterministic transition and acceptance tables. Proved here. -/
theorem extension {K V : Type*} [Fintype K] [Fintype V] [DecidableEq K] (xs : List (K × V)) :
    let Fits := fun f : K → V => ∀ k v, (k,v) ∈ xs → f k=v
    (Compatible xs → Nat.card {f // Fits f}=Fintype.card V^(free xs).card) ∧
    (¬Compatible xs → IsEmpty {f // Fits f}) := by
  classical
  intro Fits
  have unseen (k : K) : k ∈ free xs ↔ ¬∃ a, (k,a) ∈ xs := by simp [free,List.mem_map,Prod.exists]
  constructor
  · intro ok
    let decode (v : free xs → V) (k : K) : V := if h : ∃ a, (k,a) ∈ xs then h.choose else
      v ⟨k,(unseen k).2 h⟩
    have valid (v : free xs → V) : Fits (decode v) := by
      intro k a obs; have has : ∃ z, (k,z) ∈ xs := ⟨a,obs⟩
      simpa only [decode,dite_eq_left has] using ok k has.choose a has.choose_spec obs
    let iso : {f // Fits f} ≃ (free xs → V) := {
      toFun := fun f i => f.val i
      invFun := fun v => ⟨decode v,valid v⟩
      left_inv := by intro f; apply Subtype.ext; funext k; by_cases h : ∃ a, (k,a) ∈ xs
                     · simpa only [decode,dite_eq_left h] using (f.property k _ h.choose_spec).symm
                     · simp [decode,h]
      right_inv := by intro v; funext i; simp [decode,(unseen i).1 i.property] }
    rw [Nat.card_congr iso,Nat.card_eq_fintype_card]; simp
  · intro bad; refine ⟨?_⟩; intro f; apply bad
    intro k a b x y; exact (f.property k a x).symm.trans (f.property k b y)

/-- **Transition and final-label reports contribute independent completion factors.**
For a fixed start on finite named states and input alphabet, the unspecified transitions
have one choice per destination and every unspecified final flag has two choices. If
either report list assigns incompatible values to one key, no machine is consistent.
Two different tables count separately even when they recognize the same language.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§2.2, deterministic finite automata and transitions, pp. 23–25,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The text defines
deterministic transition and acceptance tables. Proved here. -/
theorem machines {Q A : Type*} [Fintype Q] [Fintype A] [DecidableEq Q] [DecidableEq A]
    (steps : List ((Q × A) × Q)) (labels : List (Q × Bool)) :
    let S := {f : Q × A → Q // ∀ k v, (k,v) ∈ steps → f k=v}
    let L := {f : Q → Bool // ∀ q b, (q,b) ∈ labels → f q=b}
    (Compatible steps ∧ Compatible labels → Nat.card (S × L)=
      Fintype.card Q^(free steps).card*2^(free labels).card) ∧
    (¬(Compatible steps ∧ Compatible labels) → IsEmpty (S × L)) := by
  intro S L; constructor
  · rintro ⟨s,l⟩; rw [Nat.card_prod,(extension steps).1 s,(extension labels).1 l,Fintype.card_bool]
  · intro bad; by_cases s : Compatible steps
    · let _ : IsEmpty L := (extension labels).2 (fun l => bad ⟨s,l⟩); infer_instance
    · let _ : IsEmpty S := (extension steps).2 s; infer_instance

end TraceTables
