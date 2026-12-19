/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Set.Defs

@[expose] public section

set_option autoImplicit false

namespace WantedExt.TheoryOfComputation.AroraBarakPWanted

/-- **Polynomial time in the textbook multitape model.** $\mathsf P_{\mathrm{AB}}$ is the
collection of languages $L \subseteq \{0,1\}^*$ for which some deterministic multitape
machine in the model of Arora and Barak, with positive integers $a$ and $d$, halts on
every raw input word $x$ with the correct single answer bit within $a(|x| + 2)^d$ steps.
A machine has a fixed finite number $k + 2$ of tapes, indexed by $0$ for the read-only
input tape, $1$ for the designated output tape and the rest for work tapes, each with
cells numbered from the left end; a finite set of states with a start state
$q_{\mathrm{start}}$ and a halt state $q_{\mathrm{halt}}$; a finite tape alphabet with
pairwise distinct blank $\sqcup$, start marker $\triangleright$ and bit symbols $0$ and
$1$; and a total transition function $\delta$ assigning to every state and tuple of
scanned symbols a new state, a symbol to write on each tape and a move, left, stay or
right, for each head. Every head starts on cell $0$; cell $0$ of every tape holds the
start marker, cells $1$ through $|x|$ of the input tape hold the bits of $x$, and all
other cells are blank. Each step applies $\delta$ to the scanned symbols, updating the
state, the scanned writable cells and the head positions, with writes to the input tape
ignored and a head moving left from cell $0$ staying; halted configurations are fixed.
The answer is correct when the output tape holds the start marker in cell $0$, the
single bit $1$ if $x \in L$ ($0$ otherwise) in cell $1$, and blanks from cell $2$ on.

Sources: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge
University Press, 2009, [Chapter 1](https://doi.org/10.1017/CBO9780511804090.004), the
Turing-machine model and §1.6; [web draft of
2007-01-08](https://theory.cs.princeton.edu/complexity/book.pdf), §1.2.1, Definitions 1.4
(time) and 1.20 (the class P). -/
public def_wanted aroraBarakP : {C : Set (Set (List Bool)) //
  ∀ L : Set (List Bool), L ∈ C ↔
    ∃ (numWork numStates numSymbols : Nat)
      (qStart qHalt : Fin numStates)
      (blank start zero one : Fin numSymbols),
      (blank ≠ start ∧ blank ≠ zero ∧ blank ≠ one ∧
        start ≠ zero ∧ start ≠ one ∧ zero ≠ one) ∧
      ∃ (transition : Fin numStates → (Fin (numWork + 2) → Fin numSymbols) →
          Fin numStates × (Fin (numWork + 2) → Fin numSymbols) ×
          (Fin (numWork + 2) → Fin 3)),
      ∃ (a d : Nat), 0 < a ∧ 0 < d ∧
      ∀ x : List Bool,
        ∃ run : Nat → (Fin numStates × (Fin (numWork + 2) → Nat) ×
            (Fin (numWork + 2) → Nat → Fin numSymbols)),
          (run 0).1 = qStart ∧
          (∀ j : Fin (numWork + 2), (run 0).2.1 j = 0) ∧
          (∀ (j : Fin (numWork + 2)) (pos : Nat), (run 0).2.2 j pos =
            (if j = 0 then
              if pos = 0 then start
              else match x[pos - 1]? with
                | none => blank
                | some b => if b then one else zero
            else
              if pos = 0 then start else blank)) ∧
          (∀ n : Nat, if (run n).1 = qHalt then run (n + 1) = run n
            else
              let r := fun j : Fin (numWork + 2) => (run n).2.2 j ((run n).2.1 j)
              let (q', w, mv) := transition (run n).1 r
              (run (n + 1)).1 = q' ∧
              (∀ j : Fin (numWork + 2), (run (n + 1)).2.1 j =
                (if (mv j).val = 0 then (run n).2.1 j - 1
                else if (mv j).val = 1 then (run n).2.1 j
                else (run n).2.1 j + 1)) ∧
              ∀ (j : Fin (numWork + 2)) (pos : Nat), (run (n + 1)).2.2 j pos =
                (if j = 0 then (run n).2.2 j pos
                else if pos = (run n).2.1 j then w j
                else (run n).2.2 j pos)) ∧
          ∃ t : Nat, t ≤ a * (x.length + 2) ^ d ∧
            (run t).1 = qHalt ∧
            (run t).2.2 1 0 = start ∧
            ((run t).2.2 1 1 = one ↔ x ∈ L) ∧
            ((run t).2.2 1 1 = zero ∨ (run t).2.2 1 1 = one) ∧
            ∀ pos : Nat, 2 ≤ pos → (run t).2.2 1 pos = blank}

end WantedExt.TheoryOfComputation.AroraBarakPWanted
