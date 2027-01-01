/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.HardTruthTables
public import CSLibExt.Computability.Complexity.RelativizedAPEPP
public import CSLibExt.Computability.Complexity.TotalAvoid

/-!
# Constructing hard truth tables is complete for APEPP

A target statement: constructing truth tables of high circuit complexity is complete for the
explicit-construction class APEPP under polynomial-time reductions with an NP oracle, also relative
to the levels of the polynomial hierarchy.
-/

public section

namespace Cslib.HardTruthTables

open Cslib.Complexity Cslib.Complexity.Classes
open Cslib.RangeAvoidanceWanted Cslib.RelativizedAPEPP

/-- **Korten: constructing hard truth tables is APEPP-complete under $\mathrm{P}^{\mathrm{NP}}$
reductions.** Let $0 < \varepsilon < 1$ be a real number. For $s : \mathbb{N} \to \mathbb{R}$, let
$\mathrm{HardTT}[s]$ (`hardTruthTables`) be the search problem: given $1^{2^n}$, output a truth
table of length $2^n$ of circuit complexity at least $s(n)$, where circuit complexity is the least
number of gates of a circuit with binary conjunctions and disjunctions, negations and constants.
Where no such table exists, and on every input that is not $1^{2^n}$ for any $n$, the only answer
is the one-bit string $1$.

1. $\mathrm{HardTT}[2^{\varepsilon n}]$ belongs to $\mathrm{APEPP}$.
2. Every $R \in \mathrm{APEPP}$ reduces to $\mathrm{HardTT}[2^{\varepsilon n}]$ by a deterministic
   polynomial-time reduction with an oracle in $\mathrm{NP}$ (`SearchRedWithOracle`).
3. $\mathrm{HardTT}[2^n / (2n)]$ belongs to $\mathrm{APEPP}$, where $2^n / (2n)$ is read as $0$ for
   $n = 0$.
4. Let $i \ge 0$ and let $L$ be a language that is complete for $\Sigma_i^{\mathrm{P}}$ under
   polynomial-time many-one reductions. Let $\mathrm{HardTT}^L[2^{\varepsilon n}]$
   (`hardTruthTablesWithOracle`) be the same search problem for circuits that also have oracle gates
   of any fan-in for $L$, where the size of a circuit is its number of gates plus its number of
   wires and input variables count as gates. Then $\mathrm{HardTT}^L[2^{\varepsilon n}]$ belongs to
   $\mathrm{APEPP}_{\Sigma_i^{\mathrm{P}}}$ (`APEPPSigma`), and every
   $R \in \mathrm{APEPP}_{\Sigma_i^{\mathrm{P}}}$ reduces to it by a deterministic polynomial-time
   reduction with an oracle in $\Sigma_{i+1}^{\mathrm{P}}$, that is, by a
   $\Delta_{i+2}^{\mathrm{P}}$ reduction.

Here $\mathrm{APEPP}$ is the class of total bitstring relations that reduce in polynomial time to
finding a missing output of a circuit with one more output than inputs, and
$\mathrm{APEPP}_{\Sigma_i^{\mathrm{P}}}$ is the same class for circuits with oracle gates for a
language in $\Sigma_i^{\mathrm{P}}$.

Source: [O. Korten, *The Hardest Explicit Construction*][korten2021hardest]
(not read; unverified). The gate basis, the size of oracle circuits, the encodings and the answers
outside the instances with a solution are fixed here.

Source: E. Jeřábek, "Dual weak pigeonhole principle, Boolean complexity, and derandomization",
Annals of Pure and Applied Logic 129 (2004) (not read; unverified), for the equivalence in bounded
arithmetic between the dual weak pigeonhole principle and the existence of hard functions. -/
public theorem_wanted hardTruthTables_apepp_complete (ε : ℝ) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    hardTruthTables (fun n => 2 ^ (ε * n)) ∈ APEPP ∧
    (∀ R ∈ APEPP, ∃ O ∈ NP,
      SearchRedWithOracle O R (hardTruthTables fun n => 2 ^ (ε * n))) ∧
    hardTruthTables (fun n => 2 ^ n / (2 * n)) ∈ APEPP ∧
    ∀ (i : ℕ), ∀ L ∈ SigmaK i, (∀ K ∈ SigmaK i, PolyManyOneRed K L) →
      hardTruthTablesWithOracle L (fun n => 2 ^ (ε * n)) ∈ APEPPSigma i ∧
      ∀ R ∈ APEPPSigma i, ∃ O ∈ SigmaK (i + 1),
        SearchRedWithOracle O R (hardTruthTablesWithOracle L fun n => 2 ^ (ε * n))

end Cslib.HardTruthTables
