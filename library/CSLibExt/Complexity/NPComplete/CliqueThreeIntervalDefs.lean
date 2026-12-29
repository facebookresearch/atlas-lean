/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IntervalNumberAtMostKDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.Color
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

/-!
# CLIQUE on 3-interval graphs: definitions

These definitions are used by the membership proof in
`CSLibExt.Complexity.NPComplete.CliqueThreeIntervalMemNP` and the remaining wanted statement in
`WantedExt.Complexity.NPComplete.CliqueThreeIntervalWanted`.

Encoding: an instance `(n, es, K)` is decoded from a bitstring with the repository's canonical
`MetaMathlibExt.BitstringEncoding`; undecodable bitstrings and malformed instances are
no-instances.

## References

- [A. Butman, D. Hermelin, M. Lewenstein and D. Rawitz, *Optimization problems in
  multiple-interval graphs*][butman2010multiple] (not read; unverified): cited for NP-completeness
  of maximum clique on `t`-interval graphs for `t ≥ 3`.
- [M. C. Francis, D. Gonçalves and P. Ochem, *The maximum clique problem in multiple interval
  graphs*][francis2015clique] (not read; unverified): cited as recording NP-completeness for
  `t`-interval graphs when `t ≥ 3`.
- [Garey and Johnson, *Computers and Intractability* (problem GT19)][garey1979computers]
  (not read; unverified): cited for problem `[GT19]` CLIQUE.
- [W. T. Trotter and F. Harary, *On double and multiple interval graphs*][trotter1979multiple]
  (not read; unverified): cited for the definition of `t`-interval graphs.
- [D. B. West and D. B. Shmoys, *Recognizing graphs with fixed interval number is
  NP-complete*][west1984interval] (not read; unverified): cited for NP-completeness of recognizing
  `t`-interval graphs for `t ≥ 2`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CliqueThreeInterval

open MetaMathlibExt.Complexity.NPComplete.IntervalNumberAtMostK (IsMultipleIntervalGraph)

/-- An instance: vertex count `n` (vertices `Fin n`), edge list, bound `K`. -/
abbrev CliqueThreeIntervalInstance := ℕ × List (ℕ × ℕ) × ℕ

/-- The graph of the instance as a `SimpleGraph (Fin n)`. -/
def Graph (i : CliqueThreeIntervalInstance) : SimpleGraph (Fin i.1) :=
  Cslib.Complexity.Karp.edgeGraph i.1 i.2.1

/-- Well-formedness of an instance: the edge list describes a simple graph on `Fin n` (no
duplicate edges in either orientation, no self-loops, endpoints in range), `0 < K ≤ n`, and the
graph is a `3`-interval graph. -/
def WellFormed (i : CliqueThreeIntervalInstance) : Prop :=
  (i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
    0 < i.2.2 ∧ i.2.2 ≤ i.1 ∧ IsMultipleIntervalGraph 3 (Graph i)

/-- The graph has a clique of size `K` or more. -/
def CliqueThreeIntervalFeasible (i : CliqueThreeIntervalInstance) : Prop :=
  ∃ S : Finset (Fin i.1), i.2.2 ≤ S.card ∧ (Graph i).IsClique (S : Set (Fin i.1))

open Classical in
/-- CLIQUE on 3-interval graphs as a decision problem over bitstrings. -/
noncomputable def cliqueThreeIntervalDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := CliqueThreeIntervalInstance) x with
  | some i => decide (WellFormed i ∧ CliqueThreeIntervalFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.CliqueThreeInterval
