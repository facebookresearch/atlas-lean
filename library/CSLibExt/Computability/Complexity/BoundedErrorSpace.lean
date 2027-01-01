/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.CatalyticLogspace
public import CSLibExt.Computability.Complexity.RandomizedLogSpace

/-!
# Bounded-error randomized space and catalytic space up to constant factors

* `Cslib.Complexity.Classes.BPSPACE S`: the decision problems decided with two-sided bounded
  error in space $O(S)$ by randomized machines, the fair two-transition machines of
  `Cslib.Complexity.Classes.coinRun` (the machine model of `Cslib.Complexity.Classes.RL`).
* `Cslib.Complexity.Catalytic.CSPACEBigO S C`: the decision problems decided by catalytic
  machines with $O(S)$ work cells and $O(C)$ catalytic cells, from
  `Cslib.Complexity.Catalytic.CSPACE`.
-/

@[expose] public section

set_option autoImplicit false

open _root_.Turing MetaMathlibExt.ComplexityTheory

namespace Cslib.Complexity.Classes

/-- **Bounded-error randomized space.** For $S : \mathbb{N} \to \mathbb{N}$, $\mathsf{BPSPACE}[S]$
is the class of decision problems $L$ for which there are $k \in \mathbb{N}$, a finite type $Q$ of
states, a start state $q_0 \in Q$, two transition tables of a multi-tape machine over the binary
alphabet with a read-only input tape, $k$ work tapes and an output tape, one of which a fair coin
selects at each step (`Cslib.Complexity.Classes.coinRun`), and $c \in \mathbb{N}$ such that, on
every input $x$ of length $n$, with $T = 2^{c S(n) + c}$:

* for every sequence of $T$ coins, the machine is halted after $T$ steps with output
  $[\mathrm{true}]$ or $[\mathrm{false}]$, and within these steps its work-tape heads visit at
  most $c S(n) + c$ cells, counted over all work tapes;
* the output is $[L(x)]$ for at least two thirds of the $2^T$ sequences of $T$ coins.

This definition is introduced here; the page uses $\mathsf{BPSPACE}[S]$ without defining it. The
work space counts the cells that the work-tape heads visit, as for
`Cslib.Turing.MultiTapeTM.DSPACE`, and the requirement that every coin sequence halts within
$2^{c S(n) + c}$ steps is the convention introduced here for space-bounded randomized machines
that halt on every coin sequence.

Source: the repository page
`graph/roadmap/TheoryOfComputation/complexity-classes/catalytic-space-and-tree-evaluation/`
`catalytic-randomness-and-time/pyne-bpspace-in-small-catalytic-space.md`. -/
noncomputable def BPSPACE (S : ℕ → ℕ) : DecisionComplexityClass :=
  {L | ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (q₀ : Q)
      (δ : Bool → Q → Option Bool → (Fin k → Option Bool) → Action k Bool Q) (c : ℕ), ∀ x,
    let T := 2 ^ (c * S x.length + c)
    let run (r : Fin T → Bool) := coinRun q₀ δ x (fun i => if h : i < T then r ⟨i, h⟩ else false)
    (∀ r, (run r T).Halted ∧ ((run r T).output = [true] ∨ (run r T).output = [false]) ∧
      ({ij : Fin k × ℤ | ∃ t ≤ T, (run r t).workTapePos ij.1 = ij.2} : Set (Fin k × ℤ)).encard ≤
        (c * S x.length + c : ℕ)) ∧
    2 * 2 ^ T ≤ 3 * Set.ncard {r : Fin T → Bool | (run r T).output = [L x]}}

end Cslib.Complexity.Classes

namespace Cslib.Complexity.Catalytic

/-- **Catalytic space classes up to constant factors.** For $S, C : \mathbb{N} \to \mathbb{N}$,
$\mathsf{CSPACE}[S, C]$ is the class of decision problems decided by catalytic algorithms using
$O(S)$ work cells and $O(C)$ catalytic cells: the union over $d \in \mathbb{N}$ of the classes
`Cslib.Complexity.Catalytic.CSPACE` with work space $d S(n) + d$ and catalytic space
$d C(n) + d$ on inputs of length $n$.

Source: as defined on the repository page
`graph/roadmap/TheoryOfComputation/complexity-classes/catalytic-space-and-tree-evaluation/`
`catalytic-randomness-and-time/pyne-bpspace-in-small-catalytic-space.md`,
which credits, with no full reference (no DOI or public link), Edward Pyne, *Derandomizing
Logspace with a Small Shared Hard Drive*, CCC (2024), LIPIcs 300, 4:1-4:20 (not read;
unverified).

The page also credits, with no full reference (no DOI or public link), Michal Koucký, Ian Mertz,
Edward Pyne and Sasha Sami, *Collapsing Catalytic Classes*, FOCS (2025), arXiv:2504.08444, ECCC
TR25-019 (not read; unverified). -/
def CSPACEBigO (S C : ℕ → ℕ) : DecisionComplexityClass :=
  ⋃ d : ℕ, CSPACE (fun n ↦ d * S n + d) fun n ↦ d * C n + d

end Cslib.Complexity.Catalytic
