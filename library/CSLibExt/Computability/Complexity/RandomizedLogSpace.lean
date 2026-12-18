/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Classes

@[expose] public section

namespace Cslib.Complexity.Classes

open _root_.Turing
open MetaMathlibExt.ComplexityTheory

/-- **Run selected by a coin sequence.** Start a multitape machine in state $q_0$ on input $x$.
At step $t$ use the transition table selected by the $t$-th coin. Halting freezes the
configuration.

Source: S. Arora and B. Barak, [*Computational Complexity: A Modern
Approach*](https://theory.cs.princeton.edu/complexity/book.pdf), web draft of 8 January 2007,
§7.10 (fair two-transition machines). -/
def coinRun {k : ℕ} {Q : Type} (q₀ : Q)
    (δ : Bool → Q → Option Bool → (Fin k → Option Bool) → Action k Bool Q)
    (x : List Bool) (coins : ℕ → Bool) : ℕ → Cfg k Bool Q x
  | 0 => Cfg.init q₀ x
  | t + 1 => Cslib.Turing.MultiTapeTM.stepWith (δ (coins t)) (coinRun q₀ δ x coins t)

/-- **One-sided-error randomized logarithmic space.** A language lies in $\mathsf{RL}$ if a
finite-control multitape machine with a read-only input tape and two equiprobable transitions
per running configuration halts in polynomial time on every branch and uses $O(\log(n+2))$
work space. Space counts distinct work-tape cells nonblank at some point on that branch. Every
branch on a nonmember rejects; at least two thirds of branches on a member accept. A branch
is sampled by independent fair coin flips.

Source: L. Trevisan, Berkeley CS278, Lecture 8 (2008-02-21),
<https://lucatrevisan.github.io/cs278-08/lecture08.pdf>, §2; S. Arora and B. Barak,
[*Computational Complexity: A Modern
Approach*](https://theory.cs.princeton.edu/complexity/book.pdf), web draft of 8 January 2007,
§7.10, Definition 7.21, pp. 129–130, and Definition 4.1 for the space convention. -/
noncomputable def RL : DecisionComplexityClass :=
  {L | ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (q₀ : Q)
      (δ : Bool → Q → Option Bool → (Fin k → Option Bool) → Action k Bool Q)
      (p : Polynomial ℕ) (c : ℕ), ∀ x,
    let T := p.eval x.length
    let run (r : Fin T → Bool) := coinRun q₀ δ x (fun i => if h : i < T then r ⟨i, h⟩ else false)
    (∀ r, (run r T).Halted ∧ ((run r T).output = [true] ∨ (run r T).output = [false]) ∧
      ({ij : Fin k × ℤ | ∃ t ≤ T, (run r t).workTapes ij.1 ij.2 ≠ none} : Set (Fin k × ℤ)).encard ≤
        (c * (Nat.log 2 (x.length + 2) + 1) : ℕ)) ∧
    (L x = true → 2 * 2 ^ T ≤ 3 * Set.ncard {r : Fin T → Bool | (run r T).output = [true]}) ∧
    (L x = false → ∀ r, (run r T).output = [false])}

end Cslib.Complexity.Classes
