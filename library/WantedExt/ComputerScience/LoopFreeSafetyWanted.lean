/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Foundations.Semantics.LTS.LoopFreePaths
public import Mathlib.Logic.Relator
public import Mathlib.SetTheory.Cardinal.Finite

/-! # Safety by induction over loop-free paths -/

public section

namespace Cslib.LTS

/-- **Induction over loop-free paths decides safety.** Consider a finite state space with a
transition relation giving every state a successor, an initial set $I$ and a property $P$.
At each length $i$ starting at zero, answer safe if no loop-free path of that length starts
in $I$ or none ends outside $P$. Otherwise return any path of that length from $I$ to outside
$P$ if one exists, and advance to the next length if not. A path of length $i$ uses the first
$i+1$ states of a sequence. Only the safety test requires distinct states.

A loop-free path visits at most the number of states. The first return occurs by the length
equal to that number, even for an empty state space or initial set. The answer is safe exactly
when every state reachable from $I$ belongs to $P$. Every returned path is a shortest
counterexample. From each state there are unrestricted paths of every length. Dropping both
loop-free restrictions loses completeness: some finite system with a successor at each state
is safe yet has, at every length, a path starting in its initial set and a possibly different
path ending outside its property.

Source: [M. Sheeran, S. Singh and G. Stålmarck, *Checking safety properties using induction
and a SAT-solver* (author's copy, §§2, 2.1 and 2.2, pp. 1–4 for paths and safety; §3,
Algorithm 1 and its analysis, pp. 5–6 for the tests, shortest trace, termination and need
for loop freedom)][sheeran2000safetyAuthor]. Published in FMCAD 2000, LNCS 1954, Springer,
§3, Algorithm 1 (not read; unverified). -/
theorem_wanted loopFree_induction_decides_safety {State : Type*} [hfin : Finite State]
    (T : LTS State Unit) (htotal : Relator.LeftTotal T.UnlabelledTr) (I P : Set State) :
    let safeAt (i : ℕ) :=
      (¬ ∃ s, T.LoopFreePath s i ∧ s 0 ∈ I) ∨ (¬ ∃ s, T.LoopFreePath s i ∧ s i ∉ P)
    let counterexample (i : ℕ) (s : ℕ → State) := T.FiniteRun s i ∧ s 0 ∈ I ∧ s i ∉ P
    let returns (i : ℕ) (result : Option (ℕ → State)) :=
      match result with
      | none => safeAt i
      | some s => ¬ safeAt i ∧ counterexample i s
    (∀ s n, T.LoopFreePath s n → n + 1 ≤ Nat.card State) ∧
    (∃ i ≤ Nat.card State, (∀ j < i, ¬ ∃ result, returns j result) ∧
      (∃ result, returns i result) ∧
      (returns i none ↔ T.IsPSafe I P) ∧
      ∀ s, returns i (some s) → ∀ n t, counterexample n t → i ≤ n) ∧
    (∀ x : State, ∀ n : ℕ, ∃ s, T.FiniteRun s n ∧ s 0 = x) ∧
    ∃ (S : Type) (U : LTS S Unit) (J Q : Set S),
      Finite S ∧ Relator.LeftTotal U.UnlabelledTr ∧ U.IsPSafe J Q ∧
      ∀ n : ℕ, (∃ s, U.FiniteRun s n ∧ s 0 ∈ J) ∧ (∃ t, U.FiniteRun t n ∧ t n ∉ Q)

end Cslib.LTS
