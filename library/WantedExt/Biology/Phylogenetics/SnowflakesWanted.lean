/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.CherryDistribution
public import Domains.Biology.PopulationGenetics.RankedGeneTree
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Snowflakes in random binary phylogenetic trees

We sample a Yule–Harding tree by taking a uniform ranked labelled history. Indeed, growing
an ordered tree by uniform leaf splits and then labelling its leaves uniformly gives each
ordered ranked labelled tree probability $1/((n-1)!n!)$. Forgetting the order identifies
exactly $2^{n-1}$ drawings of each ranked labelled tree, since the two children at every
split have disjoint nonempty label sets.
-/

@[expose] public section

namespace WantedExt.Biology.Phylogenetics.Snowflakes

open Filter MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open MathlibExt.Biology.PopulationGenetics.Coalescent
open Domains.Biology.PopulationGenetics.RankedGeneTree (topology)
open WantedExt.Biology.ComputationalBiology.CherryDistributionWanted (TreeClass)
open scoped Topology

def HasSnowflake {V : Type} (G : SimpleGraph V) [G.LocallyFinite] : Prop :=
  ∃ v, G.degree v = 3 ∧ ∀ w, G.degree w = 1 → 3 ≤ G.dist v w

-- The proper clades retain their parent-child edges. The two maximal ones were the root's
-- children, so suppressing the root adds the edge between them.
def suppressedGraph {n : ℕ} (h : RankedHistory n) :
    SimpleGraph ↥((topology h).erase Finset.univ) :=
  SimpleGraph.hasse _ ⊔ SimpleGraph.fromRel fun A B => IsMax A ∧ IsMax B

open Classical in
/-- For an unrooted binary phylogenetic tree with $n$ labelled leaves, a snowflake centre is a
degree-three vertex at graph distance at least three from every leaf. As $n$ tends to infinity,
the probability of having no such vertex tends to zero under each of two laws:

* the uniform law on unrooted binary trees up to label-preserving isomorphism;
* the Yule–Harding law, taking a uniformly random ranked labelled tree, forgetting ranks
  and suppressing its degree-two root.

The uniform fraction uses real division, so it is zero for the empty tree spaces at $n<2$;
these indices do not affect the limits.

Source: [F. Bienvenu and M. Steel, *0–1 laws for pattern occurrences in phylogenetic trees
and networks* (§2, Theorem 4 and Proposition 5) (not read; unverified)][bienvenu2024patterns]. -/
theorem_wanted tendsto_noSnowflake :
    Tendsto (fun n =>
      (Nat.card {q : TreeClass n // ∃ T : UnrootedBinaryTree (Fin n),
        Quot.mk _ T = q ∧ ¬ HasSnowflake T.G} : ℝ) / Nat.card (TreeClass n)) atTop (𝓝 0) ∧
    Tendsto (fun n => (randomJoining n {h | ¬ HasSnowflake (suppressedGraph h)}).toReal)
      atTop (𝓝 0)

end WantedExt.Biology.Phylogenetics.Snowflakes
