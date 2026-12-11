/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # The output trace of a unary string printer -/

@[expose] public section

namespace UnaryPrinter

/-- **One tick of the unary enumerator.**
The counter is the current target length and the list contains the symbols written so far.
If the target has been met, emit the whole list, clear the tape and increment the target.
Otherwise write one zero and emit nothing. Words in an emitted event are not concatenated.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§5.5, StringsOfZeros program, p. 178,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. Each write and each
visit to the print state counts as one tick here. -/
def tick (s : Nat × List Bool) : (Nat × List Bool) × Option (List Bool) :=
  if s.2.length = s.1 then ((s.1+1,[]),some s.2) else ((s.1,false :: s.2),none)

/-- **Configuration after a finite prefix of execution.**
At time zero the target is zero and the print tape is empty. The configuration at time $t$
precedes the event, if any, of tick $t$.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§5.5, StringsOfZeros program, p. 178,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This clock is for the
displayed enumerator, not for arbitrary printers. -/
def state : Nat → Nat × List Bool
  | 0 => (0,[])
  | t+1 => (tick (state t)).1

private def start : Nat → Nat
  | 0 => 0
  | n+1 => start n + n + 1

private theorem fill (n t : Nat) (h : state t = (n, [])) :
    ∀ j ≤ n, state (t+j) = (n,List.replicate j false) := by
  intro j hj
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have hp := ih (by omega)
    change (tick (state (t+j))).1 = _
    simp [hp,tick,List.replicate_succ,Nat.ne_of_lt (show j < n by omega)]

private theorem atStart (n : Nat) : state (start n) = (n, []) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (tick (state (start n+n))).1 = _
    simp [fill n _ ih n (le_refl n),tick]

private theorem triangular (n : Nat) : 2*start n = n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [start]; nlinarith

/-- **Exact writing and emission times for every output block.**
For a natural target $n$ let $t=n(n+1)/2$. For each offset $j\le n$ the tape before tick
$t+j$ consists of $j$ zeros. That tick emits nothing for $j<n$ and prints all $n$ zeros
for $j=n$. Thus the first output, at tick zero, is the empty word rather than no event.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§5.5, StringsOfZeros program, p. 178,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The program lists all
unary words; the detailed event times are proved here. -/
theorem schedule (n j : Nat) (hj : j ≤ n) :
    let t := n*(n+1)/2 + j
    state t = (n,List.replicate j false) ∧
    (tick (state t)).2 = (if j = n then some (List.replicate n false) else none) := by
  dsimp only
  have h : n*(n+1)/2 = start n := by rw [← triangular]; omega
  rw [h,fill n _ (atStart n) j hj]
  refine ⟨rfl,?_⟩
  by_cases e : j = n
  · subst j; simp [tick]
  · simp [tick,e]

private theorem covers (t : Nat) : ∃ n j, j ≤ n ∧ t = start n + j := by
  induction t with
  | zero => exact ⟨0,0,le_refl _,rfl⟩
  | succ t ih =>
    obtain ⟨n,j,h,rfl⟩ := ih
    by_cases h' : j=n
    · subst j; exact ⟨n+1,0,Nat.zero_le _,by simp [start]⟩
    · exact ⟨n,j+1,by omega,rfl⟩

/-- **A word is printed exactly at the tick determined by its length.**
For any time $t$ and binary word $w$, emission of $w$ occurs exactly when it consists
entirely of zeros and $t=n(n+1)/2+n$ for its length $n$. In particular each output has
one time, even though intermediate configurations may emit nothing.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§5.5, StringsOfZeros program, p. 178,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. Uniqueness of each
print time follows from the clock used here. -/
theorem emits_iff (t : Nat) (w : List Bool) : (tick (state t)).2 = some w ↔
    w = List.replicate w.length false ∧ t = w.length*(w.length+1)/2+w.length := by
  constructor
  · obtain ⟨n,j,hj,rfl⟩ := covers t
    have hn : n*(n+1)/2 = start n := by rw [← triangular]; omega
    have he := (schedule n j hj).2
    rw [hn] at he
    rw [he]; split
    · rintro h; have hw := Option.some.inj h; subst w
      simp_all
    · simp
  · rintro ⟨hw,ht⟩
    rw [ht, (schedule w.length w.length (le_refl _)).2]
    simpa only [ite_true, ↓reduceIte] using congrArg some hw.symm

end UnaryPrinter
