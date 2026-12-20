/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/58.lean` (google-deepmind/formal-conjectures, commit
b82b08faa9006484021c12005ab41287fb2ffb69):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

/-
# Erdős Problem 58
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Circumference
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Set.Card
public import Batteries.Util.ProofWanted

@[expose] public section

open SimpleGraph

namespace MathlibExt.GraphTheory.ErdosProblem58Wanted

/-! Source record `FC-ErdosProblem58`, ported from FormalConjectures
`ErdosProblems/58.lean` (`theorem erdos_58`) and checked against
erdosproblems.com/58. `oddCycleLengths` is MathlibExt's (ported from FC's
`FormalConjecturesForMathlib`); `chromaticNumber` is Mathlib's. The statement
is given as stated. Status: resolved true (Bollobás–Erdős conjecture, proved
by Gyárfás [Gy92]). -/

/-- Few odd cycle lengths bound the chromatic number, tightly at cliques. -/
def conjecture : Prop :=
  ∀ {V : Type*} (G : SimpleGraph V) (k : ℕ),
    G.oddCycleLengths.Finite →
    G.oddCycleLengths.ncard ≤ k →
      G.chromaticNumber ≤ (2 * k + 2 : ℕ∞) ∧
      (G.chromaticNumber = (2 * k + 2 : ℕ∞) ↔
        (completeGraph (Fin (2 * k + 2))).IsContained G)

/--
Resolved true: Holds. Gyarfas (1992) proved chi <= 2k+2 for graphs with at most k odd cycle
lengths, with equality iff G contains K_{2k+2}. The equality case follows from his 2-connected
result applied to a (2k+2)-critical subgraph. The Lean statement is over arbitrary (possibly
infinite) vertex types; it follows by de Bruijn-Erdos compactness, because finite subgraphs
inherit a subset of the odd cycle lengths. The ncard <= k form is fine: with fewer lengths both
sides of the iff are false, since K_{2k+2} has k odd cycle lengths. Identical to upstream, which
links a Lean proof. This records external mathematics; no external Lean proof was replayed or
imported by this migration. Source: Erdos Problems #58, https://www.erdosproblems.com/58; A.
Gyarfas, Graphs with k odd cycle lengths, Discrete Math. 103 (1992) 41-48,
https://www.erdosproblems.com/latex/58; formal-conjectures erdos_58,
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/58.lean.
Moved from `OpenConjectures/GraphTheory/ErdosProblem58`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.GraphTheory.ErdosProblem58Wanted
