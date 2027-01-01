/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
public import Mathlib.Data.List.Sublists
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Counting distinct accepted subsequences through first occurrences -/

@[expose] public section
namespace SubseqDfa
open Finset

/-- **After a letter is read, only the suffix following its first occurrence remains.**
If the letter does not occur there is no successor suffix.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, subsequences, pp. 6–7; Lecture 3, deterministic word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source defines
order-preserving subsequences. Defined here. -/
def advance {A : Type*} [DecidableEq A] (a : A) : List A → Option (List A)
  | [] => none | b::s => if a=b then some s else advance a s

/-- **Reading a proposed subsequence greedily returns the unused text or fails.**
The empty word consumes no letters. Each successful step consumes through one occurrence.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, subsequences, pp. 6–7; Lecture 3, deterministic word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
subsequence semantics. Defined here. -/
def replay {A : Type*} [DecidableEq A] : List A → List A → Option (List A)
  | [],s => some s | a::u,s => (advance a s).bind (replay u)

/-- **The census branches once per distinct next symbol and tracks the DFA state.**
At residual length zero only the current acceptance bit matters. Repeated occurrences of
the same symbol give just one next branch.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, subsequences, pp. 6–7; Lecture 3, deterministic word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
specifies deterministic transitions. Defined here. -/
def count {A Q : Type*} [DecidableEq A] (M : DFA A Q) [DecidablePred (· ∈ M.accept)] :
    Nat → List A → Q → Nat
  | 0,_,q => if q ∈ M.accept then 1 else 0
  | k+1,s,q => ∑ a ∈ s.toFinset, (advance a s).elim 0 (fun t => count M k t (M.step q a))

/-- **Greedy replay recognizes subsequences and the recurrence counts accepted spellings exactly.**
The reference text and automaton state are arbitrary. The target is a fixed length, and
multiple deletion masks spelling the same accepted word contribute just one to the count.
The alphabet and DFA state type need not be finite.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, subsequences, pp. 6–7; Lecture 3, deterministic word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
subsequences and DFA evaluation. Proved here. -/
theorem census {A Q : Type*} [DecidableEq A] (M : DFA A Q) [DecidablePred (· ∈ M.accept)]
    (s : List A) (q : Q) (k : Nat) :
    (∀ u,(replay u s).isSome ↔ u.Sublist s) ∧
    count M k s q=
      (s.sublists.toFinset.filter (fun u => u.length=k ∧ M.evalFrom q u ∈ M.accept)).card := by
  have one (a : A) (u t : List A) : (a::u).Sublist t ↔ ∃ r,advance a t=some r ∧ u.Sublist r := by
    induction t with
    | nil => simp [advance]
    | cons b t ih => by_cases e : a=b
                     · subst b; simp [advance]
                     · simpa [advance,e,List.sublist_cons_iff] using ih
  have read (u t : List A) : (replay u t).isSome ↔ u.Sublist t := by
    induction u generalizing t with
    | nil => simp [replay]
    | cons a u ih => rw [one]; cases e : advance a t <;> simp [replay,e,ih]
  let W (s : List A) (q : Q) (j : Nat) := s.sublists.toFinset.filter
    (fun u => u.length=j ∧ M.evalFrom q u ∈ M.accept)
  have mem (s q j u) : u ∈ W s q j ↔ u.Sublist s ∧ u.length=j ∧ M.evalFrom q u ∈ M.accept := by
    simp [W]
  refine ⟨fun u => read u s,?_⟩; change _=(W s q k).card
  induction k generalizing s q with
  | zero =>
    have eq : W s q 0=(if q ∈ M.accept then {[]} else ∅) := by
      ext u; rw [mem]; cases u <;> split_ifs <;> simp_all
    rw [eq,count]; split <;> simp
  | succ k ih =>
    let row (a : A) := (advance a s).elim ∅ (fun t => (W t (M.step q a) k).image (a::·))
    have chars (u : List A) (a : A) : u ∈ row a ↔ ∃ t v,advance a s=some t ∧
        v ∈ W t (M.step q a) k ∧ u=a::v := by
      cases h : advance a s <;> simp [row,h,eq_comm]
    have eq : W s q (k+1)=s.toFinset.biUnion row := by
      ext u; simp only [mem_biUnion,List.mem_toFinset,chars,mem]; cases u with
      | nil => simp
      | cons b u =>
        rw [one]; simp only [List.length_cons,Nat.add_right_cancel_iff,
          DFA.evalFrom_cons,List.cons.injEq]
        constructor
        · rintro ⟨⟨t,e,sub⟩,len,ok⟩; have full := (one b u s).2 ⟨t,e,sub⟩
          exact ⟨b,full.subset List.mem_cons_self,t,u,e,⟨sub,len,ok⟩,rfl,rfl⟩
        · rintro ⟨a,_,t,v,e,⟨sub,len,ok⟩,rfl,rfl⟩; exact ⟨⟨t,e,sub⟩,len,ok⟩
    have dis : (↑s.toFinset : Set A).PairwiseDisjoint row := by
      intro a _ b _ ne; apply disjoint_left.mpr; intro u ha hb
      obtain ⟨_,v,_,_,rfl⟩ := (chars _ _).1 ha; obtain ⟨_,z,_,_,e⟩ := (chars _ _).1 hb
      exact ne (List.cons.inj e).1
    rw [eq,card_biUnion dis,count]; apply sum_congr rfl; intro a _
    cases e : advance a s <;> simp [row,e,ih,card_image_of_injective _ List.cons_injective]

end SubseqDfa
