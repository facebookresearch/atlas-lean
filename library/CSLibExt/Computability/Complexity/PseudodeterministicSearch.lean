/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.SearchProblems
public import CSLibExt.Computability.Machines.Turing.MultiTape.RandomTape

/-!
# Pseudodeterministic search

`IsPseudodeterministic` tests output distributions without assuming they are computable.
`IsPseudodeterministicPolyTime` requires the distributions to come from the given machine.

Source: ATLAS, *Pseudodeterministic algorithms for search problems (Gat–Goldwasser)*,
opening definition and polynomial-time case.
-/

@[expose] public section

namespace Cslib.Complexity

open Cslib.SearchProblemsWanted

/-- **Pseudodeterministic search.** Let $R$ be a relation on bitstrings and let $A(x)$ be
an algorithm's output distribution on bitstrings for input $x$. The algorithm is
pseudodeterministic for $R$ if, for every $x$ admitting a solution, there is a canonical
solution $y$ with $R(x,y)$ and probability at least $2/3$ under $A(x)$. The choice of $y$ may
depend on $x$ but not on the random bits. There is no condition on inputs without solutions. -/
def IsPseudodeterministic (R : SearchRel) (A : List Bool → PMF (List Bool)) : Prop :=
  ∀ x, (∃ y, R x y = true) → ∃ y, R x y = true ∧ 2 / 3 ≤ (A x y).toReal

/-- **Pseudodeterministic polynomial-time search.** A finite random-tape machine $M$ with
$k$ work tapes and $s$ states solves the bitstring relation $R$ pseudodeterministically in
polynomial time if a single polynomial in input length with natural coefficients bounds its
running time on every input and tape, and on each solvable input $x$ there is a solution $y$
that $M$ outputs with probability at least $2/3$ over independent fair tape bits. On unsolvable
inputs only the time bound is required. -/
def IsPseudodeterministicPolyTime {k s : ℕ} (R : SearchRel)
    (M : Cslib.Turing.RandomTapeTM k s) : Prop :=
  ∃ h : M.IsPPT, IsPseudodeterministic R (M.outputLaw h)

end Cslib.Complexity
