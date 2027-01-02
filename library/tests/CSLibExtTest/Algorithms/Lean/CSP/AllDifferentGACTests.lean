/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.CSP.AC3
public import CSLibExt.Algorithms.Lean.CSP.AllDifferentGAC
public import Mathlib.Data.Fin.VecNotation

/-!
# Tests for generalized arc consistency of ALLDIFFERENT

Régin's three variables have the domains $\{0, 1\}$, $\{0, 1\}$ and $\{0, 1, 2\}$. The binary
decomposition of the constraint, one constraint $x_u \ne x_v$ for every ordered pair of different
variables, is arc consistent, while the GAC closure of the constraint keeps only $2$ for the third
variable. The value $0$ of the third variable lies in no covering matching, and the maximum matching
has three edges. No example assumes a hypothesis.
-/

@[expose] public section

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.AllDifferent

namespace CSLibExtTest.Algorithms.Lean.CSP.AllDifferentGAC

/-- The domains $\{0, 1\}$, $\{0, 1\}$ and $\{0, 1, 2\}$. -/
def regin : Fin 3 → List (Fin 3) := ![[0, 1], [0, 1], [0, 1, 2]]

/-- The binary decomposition of the constraint: the arc of every ordered pair of different
variables, allowing the pairs of different values. -/
def disequalities : ArcConsistency.BinaryCSP (Fin 3) (Fin 3) where
  arcs := [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)]
  allowed _ _ a b := decide (a ≠ b)

/-- Every arc of the binary decomposition is consistent within the domains: it prunes nothing. -/
example : ∀ e ∈ disequalities.arcs, ArcConsistency.ArcConsistent disequalities
    (domainSets regin) e := by
  unfold ArcConsistency.ArcConsistent
  decide

/-- The GAC closure of the third domain is $\{2\}$. -/
example : ArcConsistency.gacClosure (fun t : Fin 3 → Fin 3 => Function.Injective t)
    (domainSets regin) 2 = {2} := by
  decide

/-- The value $0$ of the third variable lies in no covering matching. -/
example : ¬ ∃ M, IsCoveringMatching regin M ∧ ((2 : Fin 3), (0 : Fin 3)) ∈ M := by
  rw [← mem_gacClosure_iff]
  decide

/-- The maximum matching covers the three variables. -/
example : (BipartiteMatching.pairs (BipartiteMatching.maxMatching regin)).card = 3 := by
  decide

end CSLibExtTest.Algorithms.Lean.CSP.AllDifferentGAC
