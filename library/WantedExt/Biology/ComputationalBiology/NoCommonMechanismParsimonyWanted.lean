/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Maximum likelihood under no common mechanism equals maximum parsimony

A phylogenetic tree (Tuffley and Steel 1997) is a tree with no vertex of degree two
whose leaves (degree one) carry distinct labels from the taxon set `X`, every leaf labelled; for
a rooted tree the root, and only the root, may have degree two, and it may be a leaf. An `r`-state
character is a map `χ : X → S` with `|S| = r ≥ 2`; an extension `χ̂` is a state at every vertex
agreeing with `χ` at the leaves; its changing number `ch(χ̂)` counts the edges whose endpoints get
different states, and the length `l(χ, T)` is the least changing number of an extension.

In the fully symmetric model the root state is uniform, a net change across an edge `e`
has probability `p_e`, with each of the other `r - 1` states then equally likely, changes on
different edges are independent, and `0 ≤ p_e ≤ (r - 1) / r` (the endpoints are included for
compactness). So
`P[χ̂ | T, p] = (1 / r) ∏_{e unchanged} (1 - p_e) ∏_{e changed} p_e / (r - 1)` and
`P[χ | T, p] = ∑_{χ̂ extends χ} P[χ̂ | T, p]`. The value does not depend on the root (stationarity
and reversibility), so the same formula serves unrooted and rooted trees. Under *no common
mechanism* each character has its own parameter vector over the whole box, and characters are
independent, so the likelihood of `χ₁, …, χ_k` is `∏ᵢ P[χᵢ | T, pᵢ]`.

The single-character maximum `max_p P[χ | T, p] = r ^ (-(l(χ, T) + 1))` is proved for rooted
and unrooted trees in, respectively,
`Domains.Biology.ComputationalBiology.NoCommonMechanismParsimonyIsGreatestCharProbRooted` and
`Domains.Biology.ComputationalBiology.NoCommonMechanismParsimonyIsGreatestCharProbUnrooted`.
These modules define `RootedPhyloTree` and `UnrootedPhyloTree`, respectively. The rooted module
also defines the single-character model used by both. The root-state comparison is proved in
`Domains.Biology.ComputationalBiology.NoCommonMechanismParsimonyRootStates`.

Recorded here: the joint maximum (which is `r ^ (-(l(X, T) + k))`, `l(X, T)` the total length)
and the tree comparison (over any finite family of candidate trees, the maximum-likelihood trees
under no common mechanism are exactly the maximum-parsimony trees).
The parsimony module `CSLibExt.Bioinformatics.Phylogenetics.Parsimony` concerns rooted strictly
binary trees.

Sources: C. Tuffley and M. Steel, "Links between maximum likelihood and maximum parsimony under a
simple model of site substitution", Bulletin of Mathematical Biology 59 (1997) 581–607,
doi:10.1007/BF02459467.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Domains.Biology.ComputationalBiology.NoCommonMechanismParsimonyRootStates
public import Domains.Biology.ComputationalBiology.NoCommonMechanismParsimonyIsGreatestCharProbUnrooted

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted

variable {X S : Type} [Fintype S]

open Classical in
/-- The set of joint likelihoods of `k` characters on `T` under no common mechanism: one
parameter vector per character, each in the box. -/
def ncmLikelihoods {k : ℕ} (T : UnrootedPhyloTree X) (χ : Fin k → X → S) : Set ℝ :=
  {L | ∃ p : Fin k → Sym2 T.V → ℝ, (∀ i, InBox (S := S) T.G (p i)) ∧
    L = ∏ i, charProb T.G T.label (p i) (χ i)}

open Classical in
/-- The total length (parsimony score) `l(X, T) = ∑ᵢ l(χᵢ, T)`. -/
noncomputable def totalLength {k : ℕ} (T : UnrootedPhyloTree X) (χ : Fin k → X → S) : ℕ :=
  ∑ i, charLength T.G T.label (χ i)

/-- **The joint maximum under no common mechanism** (Tuffley and Steel 1997): for
`k` characters on an unrooted phylogenetic tree `T`, the largest joint likelihood with one
parameter vector per character is `r ^ (-(l(X, T) + k))`.

Source: Tuffley and Steel (1997). -/
public theorem_wanted isGreatest_ncmLikelihoods (hS : 2 ≤ Fintype.card S) {k : ℕ}
    (T : UnrootedPhyloTree X) (χ : Fin k → X → S) :
    IsGreatest (ncmLikelihoods T χ) (((Fintype.card S : ℝ) ^ (totalLength T χ + k))⁻¹)

/-- **Maximum-likelihood trees are the maximum-parsimony trees** (Tuffley and Steel 1997): for any
finite family `F` of candidate unrooted phylogenetic trees and characters `χ₁, …, χ_k`, a tree of
the family maximizes the likelihood under no common mechanism exactly when it minimizes the
parsimony score: maximum likelihood and maximum parsimony choose the same tree or trees.

Source: Tuffley and Steel (1997). -/
public theorem_wanted ncm_ml_iff_mp (hS : 2 ≤ Fintype.card S) {m k : ℕ}
    (F : Fin m → UnrootedPhyloTree X) (χ : Fin k → X → S) (j : Fin m) :
    (∀ j', sSup (ncmLikelihoods (F j') χ) ≤ sSup (ncmLikelihoods (F j) χ)) ↔
      ∀ j', totalLength (F j) χ ≤ totalLength (F j') χ

end WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted
