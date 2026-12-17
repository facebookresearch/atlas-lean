/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.Basic
public import Cslib.Computability.Automata.TwoWayNA.Basic
public import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Defs

/-!
# Emptiness of two-way nondeterministic Parikh automata

## Proof outline

The source reduces from solvability in $\mathbb N$ of systems of polynomial equations $p_1=p_2$
with natural coefficients (Hilbert's tenth problem). For each polynomial $p$, words over an
alphabet with letters $0_x$ for the variables and $1_{p'}$ for the subpolynomials $p'$ of $p$
encode a valuation $\nu$ by the number of $0_x$'s and a value by the number of $1_p$'s. By
induction on $p$, a two-way Parikh automaton accepts exactly the correct encodings: for a sum it
checks the two summands in separate passes and then counts letters in fresh dimensions with a
linear constraint, and for a product it makes a nondeterministically chosen number $k$ of passes,
adding the number of $1_{p_2}$'s to a counter on each pass, and requires $k$ to equal the number
of $1_{p_1}$'s and the counter to equal the number of $1_{p_1\times p_2}$'s. Combining the
automata for both sides of each equation gives one accepting a word iff the system has a solution.

The proof also needs the Davis–Putnam–Robinson–Matiyasevich theorem and a multi-stack machine with
an undecidable halting set.
-/

set_option autoImplicit false

namespace WantedExt.TheoryOfComputation.TwoWayParikhEmptinessWanted

open Cslib.Automata
open scoped Pointwise

private abbrev TransitionCode := ℕ × ℕ × ℕ × Bool × List ℤ

private abbrev ConstraintCode := List (List ℤ × List (List ℤ))

private abbrev AutomatonCode :=
  ℕ × ℕ × ℕ × ℕ × List ℕ × List TransitionCode × ConstraintCode

private def vector (d : ℕ) (v : List ℤ) : Fin d → ℤ :=
  fun i => v.getD i.val 0

private def constraint (d : ℕ) (C : ConstraintCode) : Set (Fin d → ℤ) :=
  ⋃ c ∈ C, vector d c.1 +ᵥ
    (AddSubmonoid.closure ((vector d) '' {v | v ∈ c.2}) : Set (Fin d → ℤ))

private def WellFormed (P : AutomatonCode) : Prop :=
  let (a, n, d, q₀, F, Δ, C) := P
  q₀ < n ∧ (∀ q ∈ F, q < n) ∧
    (∀ t ∈ Δ,
      let (q, x, q', _, v) := t
      q < n ∧ q' < n ∧ x < a + 2 ∧ v.length = d) ∧
    (∀ c ∈ C, c.1.length = d ∧ ∀ v ∈ c.2, v.length = d)

private def automaton (P : AutomatonCode) :
    TwoWayNA (ℕ × (Fin P.2.2.1 → ℤ)) ℕ where
  Tr s x m s' :=
    let (_, _, d, _, _, Δ, _) := P
    ∃ t ∈ Δ,
      let (q, y, q', right, v) := t
      s.1 = q ∧ x = y ∧ s'.1 = q' ∧
        m = (if right then 1 else -1) ∧ s'.2 = s.2 + vector d v
  start := {s | s.1 = P.2.2.2.1 ∧ s.2 = 0}
  accept := {s | s.1 ∈ P.2.2.2.2.1 ∧ s.2 ∈ constraint P.2.2.1 P.2.2.2.2.2.2}

private def Accepts (P : AutomatonCode) (w : List ℕ) : Prop :=
  (∀ x ∈ w, x < P.1) ∧
    Acceptor.Accepts (automaton P) (0 :: (w.map (fun x => x + 2) ++ [1]))

/-- **Undecidability of emptiness for two-way nondeterministic Parikh automata.**
There is no predicate decidable by a multi-stack machine that, on every well-formed finite
code of a two-way nondeterministic Parikh automaton, holds exactly when no word is accepted.
A code lists an alphabet size $a$, state count $n$, dimension $d$, initial state, final states,
transitions $(q,x,q',r,v)$, and finitely many bases and finite lists of periods in $\mathbb Z^d$.
Well-formed codes have initial, final and transition states below $n$, transition symbols
below $a+2$, and all vectors of length $d$.
Symbols $0$ and $1$ are the left and right end-markers; letter $x<a$ is stored as $x+2$.
The head starts at the left marker, moves right for $r=\mathrm{true}$ and left otherwise,
and cannot move left of the left marker. An accepting finite run ends in a final state
just beyond the right marker, with the sum of its transition vectors in
$\bigcup_{(b,B)}(b+\langle B\rangle_{\mathbb N})$. The existential Presburger acceptance
constraint is supplied in this finite semilinear form: membership means
$z=b+\sum_{p\in B}k_p p$ for some listed $(b,B)$ and nonnegative integers $k_p$.
Codes use the primitive-recursive encodings of numbers, products and lists.

Source: E. Filiot, S. Guha and N. Mazzocchi, *Two-Way Parikh Automata*, Theorem 4.1,
arXiv:1907.09362v1; FSTTCS 2019, LIPIcs 150, 40:1–40:14,
[doi:10.4230/LIPIcs.FSTTCS.2019.40](https://doi.org/10.4230/LIPIcs.FSTTCS.2019.40). -/
public theorem_wanted twoWayParikh_emptiness_undecidable :
  ¬ ∃ E : AutomatonCode → Prop, Cslib.Decidability.TM2Decidable E ∧
    ∀ P, WellFormed P → (E P ↔ ∀ w, ¬Accepts P w)

end WantedExt.TheoryOfComputation.TwoWayParikhEmptinessWanted
