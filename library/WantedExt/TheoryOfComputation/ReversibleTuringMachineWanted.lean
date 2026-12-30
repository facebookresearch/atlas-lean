/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Computability.TuringMachine.Tape
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Set.Basic
public import Mathlib.Logic.Relation

public section

namespace WantedExt.TheoryOfComputation.ReversibleTuringMachineWanted

/-- **Configuration graph of a deterministic Turing machine.** Let $Q$ be a finite state set
with initial state $q_0$ and final states $F\subseteq Q$, and let $\Gamma$ be a finite tape
alphabet with a separate blank $\bot$. A partial transition table sends a nonfinal state and
a scanned symbol to a new state, a symbol of $\Gamma$ to write, and a direction of movement.

Construct the language $C_T$ of words $u(x,q)v$ with $u,v\in\Gamma^*$ and a single marked
letter $(x,q)$, where $x\in\Gamma$ or both $x=\bot$ and $v=\varepsilon$. The initial word is
$c_0=(\bot,q_0)$. An edge $c\to_T d$ writes the prescribed symbol and moves the head one
cell in the prescribed direction, marking that cell with the new state. There are blanks to
the right of the word and no cell to the left of the first cell. The reachable language
consists exactly of the words $c$ such that $c_0\to_T^* c$.

The machine is reversible exactly when every vertex has at most one predecessor. It is
well-founded exactly when it is reversible, $c_0$ has no predecessor, and there is no
infinite sequence of vertices with $c_{n+1}\to_T c_n$ for every $n\geq 0$.

Source: P. Barceló, D. Figueira and R. Morvan, *Separating Automatic Relations*, MFCS 2023,
full version (arXiv:2305.08727v2), §4.1, p. 7. -/
def_wanted configurationGraph (Q : Type*) (Γ : Type*) [Finite Q] [Finite Γ]
    (q₀ : Q) (F : Set Q)
    (δ : {q : Q // q ∉ F} → Option Γ → Option (Q × Γ × Turing.Dir)) :
    let W := List (Γ ⊕ (Option Γ × Q))
    let word : List Γ → Option Γ → Q → List Γ → W := fun u x q v =>
      u.map Sum.inl ++ (Sum.inr (x, q) :: v.map Sum.inl)
    { data : Set W × W × (W → W → Prop) × Set W × Prop × Prop //
      let (C, c₀, step, reach, rev, wf) := data
      (∀ c, c ∈ C ↔
        ∃ (u : List Γ) (x : Option Γ) (q : Q) (v : List Γ),
          c = word u x q v ∧ (x = none → v = [])) ∧
      c₀ = word [] none q₀ [] ∧
      (∀ c d, step c d ↔
        c ∈ C ∧ d ∈ C ∧
        ∃ (q : {s : Q // s ∉ F}) (x : Option Γ) (p : Q) (b : Γ) (u v : List Γ),
          c = word u x q.val v ∧
          ((δ q x = some (p, b, .left) ∧
              ∃ (t : List Γ) (a : Γ),
                u = t ++ [a] ∧ d = word t (some a) p (b :: v)) ∨
           (δ q x = some (p, b, .right) ∧
              d = word (u ++ [b]) v.head? p (v.drop 1)))) ∧
      (∀ c, c ∈ reach ↔ Relation.ReflTransGen step c₀ c) ∧
      (rev ↔ ∀ a b c, step a c → step b c → a = b) ∧
      (wf ↔ rev ∧ (¬ ∃ c, step c c₀) ∧
        ¬ ∃ f : ℕ → W, ∀ n : ℕ, step (f (n + 1)) (f n)) }

end WantedExt.TheoryOfComputation.ReversibleTuringMachineWanted
