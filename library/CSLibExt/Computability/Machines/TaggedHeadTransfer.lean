/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Transferring a live head between encoded configuration records -/

@[expose] public section
namespace TaggedHead

/-- **Write marked and unmarked records for one finite tape segment.**
The left list is nearest first, the right list is in forward order, and the current record
alone carries a control tag. Blank cells beyond the last record are implicit.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.8, pp. 14–16,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This represents the
lecture's live-state field by some and its inactive code by none. -/
def records {A Q : Type*} (l : List A) (q : Q) (a : A) (r : List A) : List (Option Q × A) :=
  l.reverse.map (fun b => (none,b)) ++ (some q,a) :: r.map (fun b => (none,b))

/-- **Find the first live record by a left-to-right scan.**
Keep the scanned inactive letters in reverse order. On encountering a live tag, return
those letters, the control and symbol, and the remaining records. An input containing no
live tag yields none. The interpreter correctness theorem starts with a single valid tag.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.8, pp. 14–16,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The head search is
the first pass of the source's interpreter. -/
def locate {A Q : Type*} : List A → List (Option Q × A) →
    Option (List A × Q × A × List (Option Q × A))
  | _,[] => none
  | l,(none,b)::cs => locate (b::l) cs
  | l,(some q,b)::cs => some (l,q,b,cs)

private theorem search {A Q} (l acc : List A) (q : Q) (a : A) (r : List (Option Q × A)) :
    locate acc (l.map (fun b => (none,b)) ++ (some q,a)::r) = some (l.reverse++acc,q,a,r) := by
  induction l generalizing acc with
  | nil => rfl
  | cons b l ih => simpa [locate,List.append_assoc] using ih (b::acc)

private abbrev Table (A Q : Type*) := List ((Q × A) × (Q × A × Bool))

/-- **Simulate a partial transition by lookup and adjacent head transfer.**
Scan from the beginning, look up the state and symbol in the list of instruction records,
and write the table's replacement. For right motion, tag the next record or append a
fresh blank; for left motion, tag the preceding record. Left at the first cell, no head,
and a missing instruction give no successor. The first matching table entry wins.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.8, pp. 14–16,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This verifies the
record-level update described after the encoded table lookup. -/
def update {A Q : Type*} [DecidableEq A] [DecidableEq Q] (b : A)
    (table : List ((Q × A) × (Q × A × Bool))) (cs : List (Option Q × A)) :
    Option (List (Option Q × A)) := do
  let (l,q,a,r) ← locate [] cs
  let (t,v,dir) ← table.lookup (q,a)
  let pre := l.reverse.map (fun h => (none,h))
  if dir then
    match r with
    | [] => return pre ++ [(none,v),(some t,b)]
    | (_,x)::xs => return pre ++ (none,v)::(some t,x)::xs
  else
    match l with
    | [] => none
    | x::xs => return xs.reverse.map (fun h => (none,h)) ++ (some t,x)::(none,v)::r

/-- **Reference transition on a tape zipper.**
The active position is between a nearest-first left list and a forward right list, carrying
its own symbol. A right move past the stored segment observes a blank, and an illegal left
move has no successor. Both semantics use the same tabulated transition lookup.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.8, pp. 14–16,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This reference
machine supplies the source configuration being encoded. -/
def source {A Q : Type*} [DecidableEq A] [DecidableEq Q] (b : A)
    (table : List ((Q × A) × (Q × A × Bool))) (x : List A × Q × A × List A) :
    Option (List A × Q × A × List A) := do
  let (q,v,d) ← table.lookup (x.2.1,x.2.2.1)
  if d then return (v::x.1,q,x.2.2.2.headD b,x.2.2.2.tail)
  else match x.1 with | [] => none | a::l => some (l,q,a,v::x.2.2.2)

/-- **Every interpreter step preserves the single-head encoding, including failures.**
For any blank, finite table, head state, scanned symbol and finite tape sides, updating the
encoded configuration equals encoding the source successor. A missing table entry or left
boundary failure is preserved. On success only one record is tagged again, even when the
right endpoint must be extended.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.8, pp. 14–16,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The equality
verifies the source update before bit-level parsing or timing. -/
theorem simulation {A Q : Type*} [DecidableEq A] [DecidableEq Q] (b : A)
    (tab : List ((Q × A) × (Q × A × Bool))) (l : List A) (q : Q) (a : A) (r : List A) :
    update b tab (records l q a r) =
      (source b tab (l,q,a,r)).map (fun (l',q',a',r') => records l' q' a' r') := by
  simp only [update,records,search,List.reverse_reverse,List.append_nil,source,
    Option.bind_eq_bind,Option.bind_some]
  cases h : tab.lookup (q,a) with
  | none => rfl
  | some z => obtain ⟨t,v,d⟩ := z; cases d <;> cases l <;> cases r <;>
              simp [List.append_assoc]

end TaggedHead
