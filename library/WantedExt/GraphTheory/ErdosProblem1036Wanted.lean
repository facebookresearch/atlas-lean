/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1036.lean` (google-deepmind/formal-conjectures, commit
62f56e8e4dab933a720f649721875c478b0ecf1c):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

/-
# Erdős Problem 1036
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

open Filter

namespace MathlibExt.GraphTheory.ErdosProblem1036Wanted

/-! Source record `FC-ErdosProblem1036`, ported from FormalConjectures
`ErdosProblems/1036.lean` (`def HasManyNonIsomorphicInducedSubgraphs`,
`def NoLargeBiclique`, `theorem erdos_1036`, `alon_hajnal`,
`erdos_hajnal`) and checked against erdosproblems.com/1036. A question
of Erdős and Rényi (`completeBipartiteGraph` is root-named here).
Status: resolved true (Shelah [Sh98]; Alon–Hajnal [AlHa91];
Erdős–Hajnal [ErHa89b]; formalized in Lean). The three established
claims are separate targets. -/

/-- `G` contains at least `k` many induced subgraphs which are not pairwise
isomorphic. -/
def HasManyNonIsomorphicInducedSubgraphs {V : Type*} (G : SimpleGraph V)
    (k : ℝ) : Prop :=
  ∃ 𝒮 : Set (Set V), (𝒮.Pairwise fun s t => IsEmpty (G.induce s ≃g G.induce t)) ∧
    k ≤ (𝒮.ncard : ℝ)

/-- Neither `G` nor its complement contains a balanced complete bipartite
graph on more than `m` vertices as a (not necessarily induced) subgraph. -/
def NoLargeBiclique {V : Type*} (G : SimpleGraph V) (m : ℝ) : Prop :=
  ∀ k : ℕ, ((completeBipartiteGraph (Fin k) (Fin k)).IsContained G ∨
    (completeBipartiteGraph (Fin k) (Fin k)).IsContained Gᶜ) → (2 * k : ℝ) ≤ m

/-- Shelah's theorem (established): graphs with no large trivial subgraph
contain `2 ^ (δn)` many non-isomorphic induced subgraphs. -/
def mainClaim : Prop :=
  ∀ c : ℝ, 0 < c → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ G : SimpleGraph (Fin n),
      (G.cliqueNum : ℝ) ≤ c * Real.log (n : ℝ) →
      (G.indepNum : ℝ) ≤ c * Real.log (n : ℝ) →
        HasManyNonIsomorphicInducedSubgraphs G ((2 : ℝ) ^ (δ * (n : ℝ)))

/-- Alon–Hajnal bound (established). -/
def alonHajnal : Prop :=
  ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ G : SimpleGraph (Fin n),
      (G.cliqueNum : ℝ) ≤ c * Real.log (n : ℝ) →
      (G.indepNum : ℝ) ≤ c * Real.log (n : ℝ) →
        HasManyNonIsomorphicInducedSubgraphs G
          (Real.exp ((n : ℝ) * Real.log (n : ℝ) ^
            (-(C * Real.log (Real.log (n : ℝ))))))

/-- Erdős–Hajnal biclique-free form (established). -/
def erdosHajnal : Prop :=
  ∀ c : ℝ, 0 < c → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ G : SimpleGraph (Fin n),
      NoLargeBiclique G (c * Real.log (n : ℝ)) →
        HasManyNonIsomorphicInducedSubgraphs G ((2 : ℝ) ^ (δ * (n : ℝ)))

/--
Resolved true: Shelah proved the Erdos-Renyi question: an n-vertex graph with no clique or
independent set larger than c log n has 2^{Omega_c(n)} pairwise non-isomorphic induced
subgraphs. mainClaim matches, with natural log since the constant absorbs the base. alonHajnal
is the weaker exp(n (log n)^{-O(log log n)}) bound and is also implied by mainClaim. erdosHajnal
assumes no balanced biclique K_{k,k} with 2k > c log n in G or its complement. A clique on 2k
vertices contains K_{k,k}, so that hypothesis bounds clique and independence numbers by c log n
+ 2, and mainClaim (with a larger c) implies erdosHajnal as well. This records external
mathematics; no external Lean proof was replayed or imported by this migration. This target
holds: Shelah [Sh98] (S. Shelah, Erdos and Renyi conjecture, J. Combin. Theory Ser. A 82 (1998)
179-185). Source: Erdos Problems #1036, https://www.erdosproblems.com/1036; formal-conjectures
ErdosProblems/1036.lean,
https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/ErdosProblems/1036.lean.
Moved from `OpenConjectures/GraphTheory/ErdosProblem1036`.
-/
public theorem_wanted mainClaim_holds : mainClaim

/--
Resolved true: Shelah proved the Erdos-Renyi question: an n-vertex graph with no clique or
independent set larger than c log n has 2^{Omega_c(n)} pairwise non-isomorphic induced
subgraphs. mainClaim matches, with natural log since the constant absorbs the base. alonHajnal
is the weaker exp(n (log n)^{-O(log log n)}) bound and is also implied by mainClaim. erdosHajnal
assumes no balanced biclique K_{k,k} with 2k > c log n in G or its complement. A clique on 2k
vertices contains K_{k,k}, so that hypothesis bounds clique and independence numbers by c log n
+ 2, and mainClaim (with a larger c) implies erdosHajnal as well. This records external
mathematics; no external Lean proof was replayed or imported by this migration. This target
holds: Alon-Hajnal [AlHa91]; also a corollary of mainClaim. Source: Erdos Problems #1036,
https://www.erdosproblems.com/1036; formal-conjectures ErdosProblems/1036.lean,
https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/ErdosProblems/1036.lean.
Moved from `OpenConjectures/GraphTheory/ErdosProblem1036`.
-/
public theorem_wanted alonHajnal_holds : alonHajnal

/--
Resolved true: Shelah proved the Erdos-Renyi question: an n-vertex graph with no clique or
independent set larger than c log n has 2^{Omega_c(n)} pairwise non-isomorphic induced
subgraphs. mainClaim matches, with natural log since the constant absorbs the base. alonHajnal
is the weaker exp(n (log n)^{-O(log log n)}) bound and is also implied by mainClaim. erdosHajnal
assumes no balanced biclique K_{k,k} with 2k > c log n in G or its complement. A clique on 2k
vertices contains K_{k,k}, so that hypothesis bounds clique and independence numbers by c log n
+ 2, and mainClaim (with a larger c) implies erdosHajnal as well. This records external
mathematics; no external Lean proof was replayed or imported by this migration. This target
holds: Erdos-Hajnal [ErHa89b]; also a corollary of mainClaim via the clique-contains-biclique
argument. Source: Erdos Problems #1036, https://www.erdosproblems.com/1036; formal-conjectures
ErdosProblems/1036.lean,
https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/ErdosProblems/1036.lean.
Moved from `OpenConjectures/GraphTheory/ErdosProblem1036`.
-/
public theorem_wanted erdosHajnal_holds : erdosHajnal

end MathlibExt.GraphTheory.ErdosProblem1036Wanted
