/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.Basic
public import CSLibExt.TheoryOfComputation.MeasureOnceQFA
public import Mathlib.Computability.Primrec.List

/-!
# Threshold problems for measure-once quantum finite automata

The target statement says which comparisons of the value of some word with a threshold can be
decided, for the measure-once quantum finite automata with rational entries of
`Cslib.Automata.MeasureOnceQFA`.

These automata follow the Moore–Crutchfield model with any initial unit vector and any accepting
projection, and read the word without end-markers. The automata of
`Cslib.Automata.OneWayQuantumFiniteAutomataWanted.OneWayQFA` start in a basis state, accept on a
set of basis states and read end-markers, so with rational entries they are another class of
inputs.
-/

@[expose] public section

namespace Cslib.Automata.MeasureOnceQFA

open Cslib.Decidability (TM2Decidable)

/-- **Non-strict thresholds for measure-once quantum automata are undecidable, strict ones are
decidable.** Consider measure-once quantum finite automata $A$ with rational entries: a finite
alphabet $\{0, \dots, k-1\}$, a number $n$ of states, a unitary $n \times n$ matrix $X_a$ for each
letter $a$, a row vector $s$ of Euclidean norm one and an $n \times n$ orthogonal projection $P$.
The value of a word $w = w_1 \cdots w_m$, possibly empty, is
$\mathrm{Val}_A(w) = \lVert s X_{w_1} \cdots X_{w_m} P \rVert^2$. An input is the code of $A$, the
finite list of the numerators and denominators of the entries of its matrices $X_a$, of $s$ and of
$P$, and algorithms are multi-stack Turing machines, required to answer correctly on the codes of
the automata considered and to give some answer on every other input. Then:

1. no algorithm decides, for a given $A$, whether $\mathrm{Val}_A(w) \ge 1$ for some word $w$;
2. no algorithm decides, for a given $A$, whether $\mathrm{Val}_A(w) \le 0$ for some word $w$;
3. both problems remain undecidable for the automata given by $7$ matrices of dimension $6$, that
   is, for $k = 7$ and $n = 6$, and for those given by $2$ matrices of dimension $42$, that is, for
   $k = 2$ and $n = 42$;
4. some algorithm decides, for a given $A$ and a given rational number $\lambda$, whether
   $\mathrm{Val}_A(w) > \lambda$ for some word $w$;
5. some algorithm decides, for a given $A$ and a given rational number $\lambda$, whether
   $\mathrm{Val}_A(w) < \lambda$ for some word $w$.

Source: V. D. Blondel, E. Jeandel, P. Koiran and N. Portier, "Decidable and Undecidable Problems
about Quantum Automata", *SIAM Journal on Computing* 34(6), 2005, pp. 1464–1473,
doi:10.1137/S0097539703425861; numbering of arXiv:quant-ph/0304082v1, Section 1 (the automata and
their values), Theorem 2.1 with the bounds stated with it (items 1 to 3) and Theorem 3.2 (items 4
and 5) (not read; unverified). The source cites without proof the two results that its bounds in
item 3 use, the undecidability of the Post correspondence problem for $7$ pairs and the reduction
of finitely many matrices to two (not read; unverified). The encoding of the inputs is introduced
here. -/
theorem_wanted nonstrict_undecidable_and_strict_decidable :
    (¬∃ p : Code → Prop, TM2Decidable p ∧
      ∀ (k n : ℕ) (A : MeasureOnceQFA k n), p A.code ↔ ∃ w, 1 ≤ A.value w) ∧
    (¬∃ p : Code → Prop, TM2Decidable p ∧
      ∀ (k n : ℕ) (A : MeasureOnceQFA k n), p A.code ↔ ∃ w, A.value w ≤ 0) ∧
    (∀ k n : ℕ, (k = 7 ∧ n = 6) ∨ (k = 2 ∧ n = 42) →
      (¬∃ p : Code → Prop, TM2Decidable p ∧
        ∀ A : MeasureOnceQFA k n, p A.code ↔ ∃ w, 1 ≤ A.value w) ∧
      ¬∃ p : Code → Prop, TM2Decidable p ∧
        ∀ A : MeasureOnceQFA k n, p A.code ↔ ∃ w, A.value w ≤ 0) ∧
    (∃ p : Code × ℤ × ℕ → Prop, TM2Decidable p ∧
      ∀ (k n : ℕ) (A : MeasureOnceQFA k n) (r : ℚ),
        p (A.code, r.num, r.den) ↔ ∃ w, r < A.value w) ∧
    ∃ p : Code × ℤ × ℕ → Prop, TM2Decidable p ∧
      ∀ (k n : ℕ) (A : MeasureOnceQFA k n) (r : ℚ),
        p (A.code, r.num, r.den) ↔ ∃ w, A.value w < r

end Cslib.Automata.MeasureOnceQFA
