/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Function.Basic
public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Reading a chronological tape of address/data records -/

@[expose] public section
namespace MemoryRecords

private abbrev Word := List Bool
private abbrev Entries := List (Word × Word)

/-- **Read a chronological sequence of writes.**
Starting with the given default word, retain the data in each successive record whose
address equals the queried bitstring. Addresses compare as words: leading zeros are not
silently stripped. If there is no record for the address, the default is returned.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.7.2, p. 13,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text appends
changed entries to the tape; the default is fixed locally. -/
def lookup (a : List Bool) (initial : List Bool) (log : List (List Bool × List Bool)) : List Bool :=
  log.foldl (fun last p => if p.1 = a then p.2 else last) initial

private def scanCost (log : Entries) := (log.map fun p => p.1.length + p.2.length + 2).sum

/-- **Chronological read/write trace with a scan charge.**
An access consists of an address and either no data (a read) or a word to write. A read
scans all fields including two delimiters per record, then returns the last matching value.
A write appends a framed record and charges its length, assuming a separate end cursor.
Read outputs retain request order; writes produce no read output.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.7.2, p. 13,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This makes the
append-only representation and the charged accesses explicit. -/
@[no_expose] def execute (blank : List Bool) : List (List Bool × Option (List Bool)) →
    List (List Bool × List Bool) → List (List Bool) × List (List Bool × List Bool) × Nat
  | [], l => ([],l,0)
  | (a,none)::ops,l =>
    let z := execute blank ops l
    (lookup a blank l :: z.1,z.2.1,scanCost l+z.2.2)
  | (a, some d)::ops,l =>
    let z := execute blank ops (l++[(a,d)])
    (z.1,z.2.1,a.length + d.length + 2+z.2.2)

/-- **Reference memory with functional overwrite semantics.**
Run the same accesses against a total map of addresses to words, returning the read outputs
and final map. Each update replaces exactly one cell.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.7.2, p. 13,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The map gives the
reference semantics used here to verify the tape representation. -/
def ram : List (List Bool × Option (List Bool)) → (List Bool → List Bool) →
    List (List Bool) × (List Bool → List Bool)
  | [], m => ([],m)
  | (a,none)::ops,m => let z := ram ops m; (m a :: z.1,z.2)
  | (a, some d)::ops,m => ram ops (Function.update m a d)

private theorem appended (blank : Word) (l : Entries) (a d : Word) :
    (fun q => lookup q blank (l++[(a,d)])) = Function.update (fun q => lookup q blank l) a d := by
  funext q; by_cases h : q=a <;> simp [lookup,List.foldl_append,Function.update,h,eq_comm]

/-- **Answers and final cells agree with an ordinary overwrite memory.**
After any finite read/write sequence from any initial record tape, the read outputs agree
with ordinary map updates, and lookup in the final tape gives its final cell at every
address. Never-written addresses use the given default. A write of an empty word is an
actual write, not a read or an absent entry.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.7.2, p. 13,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The representation
invariant, including arbitrarily many writes to one address, is proved here. -/
theorem correct (blank : List Bool) (ops : List (List Bool × Option (List Bool)))
    (l : List (List Bool × List Bool)) :
    let z := execute blank ops l
    (z.1,fun q => lookup q blank z.2.1) = ram ops (fun q => lookup q blank l) := by
  induction ops generalizing l with
  | nil => rfl
  | cons p ops ih =>
    obtain ⟨a,o⟩ := p; cases o with
    | none =>
      simp only [execute,ram]; have h := ih l
      exact congrArg (fun z : List Word × (Word → Word) =>
        (lookup a blank l :: z.1,z.2)) h
    | some d => simpa only [execute,ram,←appended] using ih (l++[(a,d)])

private theorem scan_bound (l : Entries) (B : Nat) (h : ∀ p ∈ l, p.1.length + p.2.length + 2 ≤ B) :
    scanCost l ≤ l.length*B := by
  induction l with
  | nil => simp [scanCost]
  | cons p l ih =>
    have u := h p (by simp); have v := ih (fun p hp => h p (by simp [hp]))
    simp only [scanCost,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *; omega

/-- **Quadratic charge for a bounded-width access trace from empty memory.**
If all appended records have framed length at most $B$, a trace of $t$ operations costs at
most $t^2 B$ under the specified scan-and-append accounting. Width bounds apply to address
and data together, including both delimiters. The comparison assumes the requested address
is already available to the scan; it is not a separate Turing-machine bit-time theorem.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.7.2, p. 13,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
the multitape quadratic bound; this bound is for the explicit charges. -/
theorem cost_bound (blank : List Bool) (ops : List (List Bool × Option (List Bool))) (B : Nat)
    (width : ∀ a d, (a, some d) ∈ ops → a.length + d.length + 2 ≤ B) :
    (execute blank ops []).2.2 ≤ ops.length^2*B := by
  have bound (xs : List (Word × Option Word)) (l : Entries)
      (good : ∀ p ∈ l, p.1.length + p.2.length + 2 ≤ B)
      (ok : ∀ a d, (a, some d) ∈ xs → a.length + d.length + 2 ≤ B) :
      (execute blank xs l).2.2 ≤ xs.length*((l.length+xs.length)*B) := by
    induction xs generalizing l with
    | nil => simp [execute]
    | cons p xs ih =>
      obtain ⟨a,o⟩ := p
      have rest := fun a d h => ok a d (List.mem_cons_of_mem _ h)
      cases o with
      | none =>
        have k := ih l good rest; have j := scan_bound l B good
        simp only [execute,List.length_cons]; nlinarith [Nat.zero_le (xs.length*B)]
      | some d =>
        have w := ok a d (by simp)
        have g : ∀ p ∈ l++[(a,d)], p.1.length + p.2.length + 2 ≤ B := by
          intro p hp; rcases List.mem_append.mp hp with old | new
          · exact good _ old
          · have e := List.mem_singleton.mp new; subst p; exact w
        have k := ih _ g rest; simp only [List.length_append,List.length_singleton] at k
        simp only [execute,List.length_cons]; nlinarith [Nat.zero_le (l.length*B)]
  simpa [pow_two,Nat.mul_assoc] using bound ops [] (by simp) width

end MemoryRecords
