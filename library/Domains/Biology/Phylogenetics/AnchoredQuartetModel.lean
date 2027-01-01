/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.AnchoredQuartet
public import Domains.Biology.PopulationGenetics.Coalescent.CompactCoalescentHistories
public import Domains.Biology.PopulationGenetics.InternodeDistanceVarianceModel
public import MathlibExt.Combinatorics.SimpleGraph.TreeMetric

/-!
# Tree representation and sampling model for anchored quartet distances

Definitions of the restricted topology, anchored matrix operations, gene quartet probabilities
and empirical frequencies, and the consistency criterion for a distance method.
-/

public section

namespace Domains.Biology.Phylogenetics.AnchoredQuartet

open Finset Filter Topology Phylogenetics.Supertree
open MathlibExt.Biology.Phylogenetics.Buneman
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open Domains.Biology.PopulationGenetics.CompactCoalescentHistories
open WantedExt.Biology.InternodeDistanceVarianceWanted (geneSampleProb)

noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}

/-- Both sides of each positive internal split of the weighted tree `T`. Each side has at
least two leaves. Pendant lengths, including zero lengths, do not affect this topology. -/
def internalSides (T : SplitTree X) : Finset (Finset X) :=
  univ.filter fun A => 2 ≤ A.card ∧ 2 ≤ Aᶜ.card ∧ 0 < T.val A

/-- On the retained leaves `L`, the matrix `d` is additive and is realized by a weighted
tree with exactly the positive internal splits of the restriction of `T`. With fewer than
four retained leaves only additivity and path-length realization remain. -/
def RepresentsRestriction (T : SplitTree X) (L : Finset X) (d : X → X → ℝ) : Prop :=
  IsTreeMetric (fun a b : L => d a b) ∧
    ∃ S : SplitTree L, (∀ a b : L, S.pathLength a b = d a b) ∧
      internalSides S = internalSides (T.restrict L)

/-- Require `P` of each retained leaf set and corresponding operation on a table indexed
by `u,v,a,b`: fixing two distinct anchors, fixing one and summing over the other, or
summing over all ordered anchor pairs. -/
def ForEachAnchor (P : Finset X → ((X → X → X → X → ℝ) → X → X → ℝ) → Prop) : Prop :=
  (∀ u v : X, u ≠ v → P (univ \ {u, v}) (fun D => D u v)) ∧
    (∀ v : X, P (univ.erase v) (fun D => anchorSum D v)) ∧ P univ allAnchorSum

/-- Length of split `A | Aᶜ` after forgetting the root of a species tree. Add the lengths
of all nonroot branches with this split, using zero for the unrecorded pendant lengths.
A degree-two root can contribute both of its child branches to a single split. -/
def speciesSplitLength (σ : SpeciesTree n) (A : Finset (Fin n)) : ℝ :=
  ∑ C ∈ σ.clusters.erase univ, if C = A ∨ C = Aᶜ then branchLength σ 0 C else 0

/-- On distinct leaves, the gene tree with clusters `G` displays `ab|uv` after restriction.
The four positions in the restricted cluster sets are labelled in order `a,b,u,v`. -/
def geneQuartet (u v a b : Fin n) (G : Finset (Finset (Fin n))) : Prop :=
  let label : Fin 4 → Fin n := ![a, b, u, v]
  DisplaysSplit 0 1 (G.image fun C => univ.filter fun i => label i ∈ C)

open scoped Classical in
/-- For an admissible species tree `σ` and four distinct labels, the multispecies
coalescent probability of observing the unrooted gene quartet `ab|uv`.

Source: Sayyari and Mirarab, Lemma 1 (not read; unverified). -/
def quartetProbability (σ : SpeciesTree n) (u v a b : Fin n) : ℝ :=
  geneTreeProb σ (geneQuartet u v a b)

open scoped Classical in
/-- Empirical frequency of `ab|uv` among `k` gene trees recorded by their clusters.
The empty sample has frequency zero. -/
def quartetFrequency {k : ℕ} (sample : Fin k → Finset (Finset (Fin n))) (u v a b : Fin n) : ℝ :=
  (#{i | geneQuartet u v a b (sample i)} : ℝ) / k

/-- Negative log entries from quartet probabilities or frequencies `p`, with zero diagonal.
At zero frequency the total real logarithm gives zero.

Source: Sayyari and Mirarab, Lemma 1 and Theorem 3 (not read; unverified). -/
def logAnchor (p : X → X → X → X → ℝ) (u v a b : X) : ℝ :=
  if a = b then 0 else -Real.log (p u v a b)

/-- Consistency predicate for a species tree `σ` with unrooted tree `T`, a retained set `L`
and aggregation `A`. It requires recovery with probability tending to one from frequencies
in `k` independent genes for every method that returns both sides of the true internal splits
throughout some positive uniform radius of the population matrix. The radius is tested on
symmetric nonnegative matrices with zero diagonal. The sample weights are products of
multispecies coalescent weights, interpreted as probabilities for admissible species trees.

Source: Sayyari and Mirarab, Theorem 3 (not read; unverified). -/
def RecoversAnchored (σ : SpeciesTree n) (T : SplitTree (Fin n)) (L : Finset (Fin n))
    (A : (Fin n → Fin n → Fin n → Fin n → ℝ) → Fin n → Fin n → ℝ) : Prop :=
  let truth := internalSides (T.restrict L)
  let d := A (logAnchor (quartetProbability σ))
  ∀ method : (L → L → ℝ) → Finset (Finset L),
    (∃ r : ℝ, 0 < r ∧ ∀ δ : L → L → ℝ, (∀ x, δ x x = 0) →
      (∀ x y, δ x y = δ y x) → (∀ x y, 0 ≤ δ x y) →
      (∀ x y : L, |δ x y - d x y| < r) → method δ = truth) →
    Tendsto (fun k : ℕ => ∑ sample : Fin k → Finset (Finset (Fin n)),
      geneSampleProb σ sample *
        if method (fun x y : L => A (logAnchor (quartetFrequency sample)) x y) = truth then 1
        else 0) atTop (𝓝 1)

end

end Domains.Biology.Phylogenetics.AnchoredQuartet
