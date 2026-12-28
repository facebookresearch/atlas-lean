/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.NFA
import Mathlib.Tactic

/-! # Nondeterministic branches for a parity-or-exact-count language -/

@[expose] public section
namespace ParityOrTwo

private def next (p : Bool × Fin 4) (a : Bool) : Bool × Fin 4 :=
  if a then (!p.1,p.2) else (p.1,⟨min (p.2.val+1) 3,by omega⟩)
private def verdict (p : Bool × Fin 4) := p.1 || (p.2 == 2)
private def nodes (p : Bool × Fin 4) : List (Fin 6) :=
  [if p.1 then 1 else 0] ++ (if p.2.val < 3 then [⟨p.2.val+2,by omega⟩] else [])
private def arrows (q : Fin 6) (b : Bool) : List (Fin 6) := match q.val with
  | 0 => [if b then 1 else 0]
  | 1 => [if b then 0 else 1]
  | 2 => [if b then 2 else 3]
  | 3 => [if b then 3 else 4]
  | 4 => if b then [4] else []
  | _ => nodes (next (false,0) b)

/-- **Six-state NFA for odd ones or exactly two zeros.**
Start at state five and dispatch on the first bit to both a parity branch and an exact-zero
branch. States zero and one track parity. States two through four count zeros until the
third zero kills that branch. The accepting states are one and four; the start rejects.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Chapter 2, Exercises 2.1(6) and 2.2(3), p. 82,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The exercise requests
a six-state nondeterministic solution; these arcs need no silent move. -/
@[no_expose] def nfa : NFA Bool (Fin 6) := ⟨fun q a => {r | r ∈ arrows q a},{5},{1,4}⟩

/-- **Product DFA with eight memory states.**
One component tracks the one-count modulo two and the other caps the zero-count at three.
The machine accepts when the first component is odd or the second is exactly two.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Chapter 2, Exercises 2.1(6) and 2.2(3), p. 82,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This deterministic
construction solves the companion DFA exercise. -/
@[no_expose] def dfa : DFA Bool (Bool × Fin 4) := ⟨next,(false,0),{p | verdict p = true}⟩

private theorem evolve (w : List Bool) (p : Bool × Fin 4) :
    nfa.evalFrom {q | q ∈ nodes p} w = {q | q ∈ nodes (dfa.evalFrom p w)} := by
  have tbl : ∀ p b (r : Fin 6), (∃ q, q ∈ nodes p ∧ r ∈ arrows q b) ↔
      r ∈ nodes (next p b) := by decide
  induction w generalizing p with
  | nil => rfl
  | cons a w ih =>
    rw [NFA.evalFrom_cons,DFA.evalFrom_cons]; convert ih (next p a) using 2
    · ext r; rw [NFA.mem_stepSet]; exact tbl p a r
    · rfl

private theorem counts (w : List Bool) :
    (dfa.eval w).1 = decide (w.count true % 2 = 1) ∧
      (dfa.eval w).2.val = min (w.count false) 3 := by
  induction w using List.reverseRecOn with
  | nil => decide
  | append_singleton w b ih =>
    rw [DFA.eval_append_singleton]; change (next _ b).1 = _ ∧ (next _ b).2.val = _
    obtain ⟨u,v⟩ := ih; cases b
    · have e : min (min (w.count false) 3 + 1) 3 = min (w.count false + 1) 3 := by omega
      simpa [next,u,v] using e
    · have e : decide (w.count true % 2 = 1) = !decide ((w.count true + 1) % 2 = 1) := by
        apply Bool.eq_iff_iff.mpr; simp; omega
      simpa [next,u,v] using e

/-- **The machines agree, and every product state has a different right language.**
Both machines accept precisely when the input has an odd number of ones or exactly two
zeros. Every product state is reachable from the start, and distinct product states have
distinct right languages (`dfa.acceptsFrom` is injective).

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Chapter 2, Exercises 2.1(6) and 2.2(3), p. 82,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The equivalence, the
reachability of every product state and the distinctness of their right languages are proved
here. -/
theorem classification : nfa.accepts = dfa.accepts ∧
    (∀ w : List Bool, w ∈ dfa.accepts ↔ w.count true % 2 = 1 ∨ w.count false = 2) ∧
    (∀ p, ∃ w, dfa.eval w = p) ∧ Function.Injective dfa.acceptsFrom := by
  have chk : ∀ p, (∃ q : Fin 6, (q = 1 ∨ q = 4) ∧ q ∈ nodes p) ↔ verdict p = true := by decide
  refine ⟨?_,?_,?_,?_⟩
  · ext w; cases w with
    | nil => change (∃ q : Fin 6, (q=1 ∨ q=4) ∧ q=5) ↔ verdict (false,0) = true; decide
    | cons b w =>
      rw [NFA.mem_accepts]; change (∃ q ∈ nfa.accept, q ∈ nfa.evalFrom {5} (b::w)) ↔ _
      rw [NFA.evalFrom_cons,NFA.stepSet_singleton]; exact (by
        change (∃ q ∈ nfa.accept, q ∈ nfa.evalFrom {q | q ∈ nodes (next (false,0) b)} w) ↔ _
        rw [evolve]; exact chk _)
  · intro w; obtain ⟨u,v⟩ := counts w; change verdict (dfa.eval w) = true ↔ _
    simp only [verdict,Bool.or_eq_true,beq_iff_eq,Fin.ext_iff,u,v,decide_eq_true_eq]; omega
  · intro p; refine ⟨List.replicate p.2.val false ++ (if p.1 then [true] else []),?_⟩
    revert p; decide
  · intro p q eq
    let probe (j : Fin 8) := List.replicate (j.val/2) false ++ (if j.val%2=1 then [true] else [])
    have key : ∀ p q, (∀ j, verdict (dfa.evalFrom p (probe j)) =
        verdict (dfa.evalFrom q (probe j))) → p=q := by decide
    apply key; intro j; exact Bool.eq_iff_iff.mpr (Set.ext_iff.mp eq (probe j))

end ParityOrTwo
