/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.List.Basic

/-! # The three physical outcomes of the one-state parenthesis checker -/

@[expose] public section

namespace ParenthesisStack

/-- **One-state parenthesis table on an unread suffix and stack.**
An opening bit (false) pushes a marker (true) and advances. A closing bit (true) advances
and pops a marker, but on the bottom symbol (false) it pops without advancing. At the blank,
pop the bottom or, if a marker is on top, stay in place without changing it. The stack is top
first. An already empty stack is halted and held fixed for further clock observations.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §3.6.1, pp. 116–117, gives the six one-state instructions with the stack top
written on the right. The unread suffix here records the head position. -/
def step : List Bool × List Bool → List Bool × List Bool
  | (w,[]) => (w,[])
  | (false::w,g::s) => (w,true::g::s)
  | (true::w,true::s) => (w,s)
  | (true::w,false::s) => (true::w,s)
  | ([],false::s) => ([],s)
  | ([],true::s) => ([],true::s)

/-- **All prefixes have enough opening parentheses.**
For a binary word of opens (false) and closes (true), an initial credit $h$ makes a prefix
safe when its close count does not exceed $h$ plus its open count. Require this for every
prefix, including the whole word. The initial machine has credit zero.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §3.6.1, p. 116, characterizes nesting by the prefix condition and equality
of the final counts. The initial credit is a parameter for intermediate stacks here. -/
def Safe (h : ℕ) (w : List Bool) : Prop := ∀ u, u <+: w → u.count true ≤ h + u.count false

private theorem safe_cons (b : Bool) (h : ℕ) (w : List Bool) : Safe h (b::w) ↔
    ∀ u, u <+: w → (b::u).count true ≤ h + (b::u).count false := by
  constructor
  · intro hs u hu
    exact hs _ ((List.cons_prefix_cons).mpr ⟨rfl,hu⟩)
  · intro hs v hv
    rcases List.prefix_cons_iff.mp hv with rfl | ⟨u,rfl,hu⟩
    · simp
    · exact hs u hu

private theorem safe_open (h : ℕ) (w : List Bool) : Safe h (false::w) ↔ Safe (h+1) w := by
  rw [safe_cons]
  unfold Safe
  exact forall_congr' fun u => imp_congr_right fun _ => by simp; omega

private theorem safe_close (h : ℕ) (w : List Bool) : Safe (h+1) (true::w) ↔ Safe h w := by
  rw [safe_cons]
  unfold Safe
  exact forall_congr' fun u => imp_congr_right fun _ => by simp; omega

private theorem unsafe_close (w : List Bool) : ¬ Safe 0 (true::w) := by
  intro h
  have := (safe_cons true 0 w).mp h [] List.nil_prefix
  simp at this

private abbrev stk (h : ℕ) := List.replicate h true ++ [false]

/-- **Exact remaining input and marker stack after a safe prefix.**
Starting with $h$ markers above the bottom and consuming a safe prefix $p$ of a word $ps$,
exactly $|p|$ transitions leave $s$ unread. The resulting marker count is $h$ plus the number
of opens in $p$, minus its close count. Natural subtraction is truncated at zero; the prefix
condition ensures that no underflow occurs. No part of the arbitrary suffix has been touched.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §3.6.1, pp. 116–117, identifies stack height with the excess of opens while
scanning a well-formed prefix. This is the clocked invariant with an arbitrary starting height. -/
theorem prefix_run (h : ℕ) (p s : List Bool) (hs : Safe h p) :
    step^[p.length] (p ++ s, List.replicate h true ++ [false]) =
      (s,List.replicate (h + p.count false - p.count true) true ++ [false]) := by
  induction p generalizing h with
  | nil => simp
  | cons b p ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    cases b with
    | false =>
      have he : step ((false::p) ++ s,stk h) = (p++s,stk (h+1)) := by cases h <;> rfl
      rw [he, ih (h+1) ((safe_open h p).mp hs)]
      simp [Nat.add_comm, Nat.add_left_comm]
    | true =>
      cases h with
      | zero => exact (unsafe_close p hs).elim
      | succ h =>
        have he : step ((true::p) ++ s,stk (h+1)) = (p++s,stk h) := by rfl
        rw [he, ih h ((safe_close h p).mp hs)]
        congr 3
        simp
        omega

private theorem first_bad (h : ℕ) (w : List Bool) (hw : ¬ Safe h w) :
    ∃ p s, w = p ++ true :: s ∧ Safe h p ∧ h + p.count false = p.count true := by
  induction w generalizing h with
  | nil => exact (hw (fun u hu => by have := List.prefix_nil.mp hu; subst u; simp)).elim
  | cons b w ih =>
    cases b with
    | false =>
      obtain ⟨p,s,he,hp,hd⟩ := ih (h+1) (fun hs => hw ((safe_open h w).mpr hs))
      exact ⟨false::p,s,congrArg (false :: ·) he,(safe_open h p).mpr hp,by simp; omega⟩
    | true =>
      cases h with
      | zero => exact ⟨[],w,rfl,fun u hu => by obtain rfl := List.prefix_nil.mp hu; simp,rfl⟩
      | succ h =>
        obtain ⟨p,s,he,hp,hd⟩ := ih h (fun hs => hw ((safe_close h w).mpr hs))
        exact ⟨true::p,s,congrArg (true :: ·) he,(safe_close h p).mpr hp,by simp; omega⟩

/-- **Balanced input, unmatched opening, and first unmatched closing have distinct outcomes.**
Start with just the bottom symbol. If all prefixes are safe, at time $|w|+1$ and thereafter
there is no input left. Equal final counts give an empty stack (acceptance); otherwise the
positive excess of opens remains above the bottom forever (a blank self-loop). Otherwise a
balanced prefix $p$ is followed by an unmatched close. At time $|p|+1$ and later the stack is
empty, but the close and its suffix remain unread: the machine halts without accepting.
In the stack formula the natural difference of the two counts is truncated at zero.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §3.6.1, pp. 116–117, distinguishes popping the bottom before the end, popping
it on the blank, and looping there above a marker. Exact observation times are verified here. -/
theorem outcomes (w : List Bool) :
    (Safe 0 w → ∀ j : ℕ, step^[j + (w.length+1)] (w,[false]) =
      ([], if w.count false = w.count true then [] else
        List.replicate (w.count false - w.count true) true ++ [false])) ∧
    (¬ Safe 0 w → ∃ p s, w = p ++ true :: s ∧ Safe 0 p ∧ p.count false = p.count true ∧
      ∀ j : ℕ, step^[j + (p.length+1)] (w,[false]) = (true::s,[])) := by
  constructor
  · intro h j
    have he := prefix_run 0 w [] h
    simp only [List.append_nil, Nat.zero_add, List.replicate_zero, List.nil_append] at he
    rw [Function.iterate_add_apply, Function.iterate_succ_apply', he]
    have hle := h w (List.prefix_refl _)
    by_cases eq : w.count false = w.count true
    · simp only [eq, Nat.sub_self, List.replicate_zero, List.nil_append, ite_true]
      exact Function.iterate_fixed (f := step) (x := ([],[])) rfl j
    · have hp : 0 < w.count false - w.count true := by omega
      obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
      rw [hd, ite_eq_right eq, List.replicate_succ]
      exact Function.iterate_fixed (f := step) (x := ([],true::stk d)) rfl j
  · intro h
    obtain ⟨p,s,rfl,hp,hd⟩ := first_bad 0 w h
    have he := prefix_run 0 p (true::s) hp
    simp only [Nat.zero_add] at hd he
    rw [hd, Nat.sub_self] at he
    simp only [List.replicate_zero, List.nil_append] at he
    refine ⟨p,s,rfl,hp,hd,fun j => ?_⟩
    rw [Function.iterate_add_apply, Function.iterate_succ_apply', he]
    exact Function.iterate_fixed (f := step) (x := (true::s,[])) rfl j

/-- **The six-instruction checker accepts exactly balanced-parenthesis words.**
Starting from the bottom symbol, the machine reaches empty input and empty stack together if
and only if every prefix has at least as many opens as closes and the totals are equal. Thus
closing too early is rejected even when the final counts agree, while several completed groups
of parentheses may legally be concatenated.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §3.6.1, pp. 116–117, gives this characterization and its one-state pushdown
construction. Both directions here use the displayed head moves and actual stack contents. -/
theorem accepts_iff (w : List Bool) : (∃ k : ℕ, step^[k] (w,[false]) = ([],[])) ↔
    Safe 0 w ∧ w.count false = w.count true := by
  obtain ⟨good,bad⟩ := outcomes w
  constructor
  · rintro ⟨k,hk⟩
    have later (d : ℕ) : step^[k+d] (w,[false]) = ([],[]) := by
      rw [Nat.add_comm, Function.iterate_add_apply, hk]
      exact Function.iterate_fixed (f := step) rfl d
    by_cases h : Safe 0 w
    · refine ⟨h, ?_⟩
      by_contra hn
      have hg := good h k
      rw [later, ite_eq_right hn] at hg
      simpa using congrArg Prod.snd hg
    · obtain ⟨p,s,_,_,_,hb⟩ := bad h
      have he := hb k
      rw [later] at he
      simp at he
  · rintro ⟨hs,he⟩
    exact ⟨w.length+1,by simpa only [Nat.zero_add, he, ite_true] using good hs 0⟩

end ParenthesisStack
