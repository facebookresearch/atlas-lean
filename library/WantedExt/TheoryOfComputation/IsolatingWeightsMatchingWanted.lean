/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.CatalyticLogspace
public import CSLibExt.Computability.Complexity.IsolatingWeightsMatching
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# Isolating weights let CLP extend a minimum-weight matching one edge at a time

The target statement that, for weights isolating a matching size $k$ in a bipartite graph,
functions in $\mathsf{FCLP}$ compute the unique minimum-weight matching of size $k$ and decide
how size $k + 1$ behaves, with witnesses when it is not isolated.
-/

public section

namespace Cslib.Complexity.Catalytic.Matching

open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding

/-- **Isolating weights given in the input let FCLP functions extend a minimum-weight matching by
one edge.** Let $p$ be a polynomial with natural-number coefficients. There are functions $f$ and
$g$ in $\mathsf{FCLP}$ (`Cslib.Complexity.Catalytic.FCLP`) such that, for every $n \times n$
bipartite graph $G$ with weights $W : E \to \{0, \dots, p(n)\}$ and every size $k$ such that $W$
isolates size $k$, on the input of $(G, k)$:

1. $f$ computes the unique minimum-weight matching $M^k$ of size $k$;
2. $g$ decides which of three cases holds: $G$ has no matching of size $k + 1$; $W$ isolates size
   $k + 1$; or there are at least two minimum-weight matchings of size $k + 1$, in which case it
   outputs an edge $e$ lying in some but not all of them, together with minimum-weight matchings
   $M_1 \not\ni e$ and $M_2 \ni e$ of size $k + 1$
   (`Cslib.Complexity.Catalytic.Matching.WeightedBipartiteCode.IsExtensionAnswer`).

Inputs and outputs are bitstring encodings (`MetaMathlibExt.BitstringEncoding.bitDecode`): the
input of $(G, k)$ is its padded encoding
(`Cslib.Complexity.Catalytic.Matching.WeightedBipartiteCode.input`), $n$ ones and a zero before
the encoding of $(G, k)$, so that it is longer than $n$ for every graph; the output of $f$ encodes
a list of the edges of $M^k$, and the output of $g$ a tuple $(c, e, M_1, M_2)$ whose tag
$c \in \{0, 1, 2\}$ names the case. The weights are part of the input: the page's case of weights
stored on the catalytic tape is not stated, nor is the method of computation (determinants and
minimum-weight paths in the residual graph).

Source: as stated on the repository page
`graph/roadmap/TheoryOfComputation/complexity-classes/catalytic-space-and-tree-evaluation/`
`catalytic-randomness-and-time/isolating-weights-extend-matching-in-clp.md`,
which credits [A. Agarwala and I. Mertz, *Bipartite Matching is in Catalytic
Logspace*][agarwala2025matching] (not read; unverified).

The page also credits, with no full reference (no DOI or public link), Ketan Mulmuley,
Umesh V. Vazirani and Vijay V. Vazirani, *Matching is as Easy as Matrix Inversion*, Combinatorica
7(1) (1987) (not read; unverified). -/
public theorem_wanted isolating_weights_extend_matching (p : Polynomial ℕ) :
    ∃ f ∈ FCLP, ∃ g ∈ FCLP, ∀ (G : WeightedBipartiteCode) (k : ℕ), G.IsValid p → G.Isolates k →
      (∃ l : List (ℕ × ℕ), bitDecode (f (G.input k)) = some l ∧
          G.IsMinWeightMatching k l.toFinset) ∧
        ∃ a, bitDecode (g (G.input k)) = some a ∧ G.IsExtensionAnswer k a

end Cslib.Complexity.Catalytic.Matching
