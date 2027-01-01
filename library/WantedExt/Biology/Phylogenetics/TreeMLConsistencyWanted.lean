/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.GTRMLE
public import Domains.Biology.Phylogenetics.JukesCantor
public import Domains.Biology.Phylogenetics.WeightedSplitRestriction
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Instances

/-!
# Maximum likelihood on ungapped alignments

Uniform separation and strong consistency for the Jukes–Cantor model on unrooted trees.
-/

open Filter MeasureTheory ProbabilityTheory Topology
open Phylogenetics.Supertree
open MathlibExt.Biology.Phylogenetics.GTRInference (empiricalFreq)
open MathlibExt.Biology.Phylogenetics.GTRMLE (logLik)
open MathlibExt.Biology.Phylogenetics.JukesCantor (jcProb)

namespace WantedExt.Biology.Phylogenetics.TreeMLConsistencyWanted

/-- **Uniform separation and consistency of maximum-likelihood tree estimation.** On a nonempty
finite set of taxa, use unrooted trees with positive edge lengths, including nonbinary trees.
In split coordinates, zero denotes an absent edge. All singleton splits are present when there
are at least two taxa; the one-taxon tree has no edges. The leaf path-length matrix determines
the tree, and `D` is the sup metric on these matrices.

The columns are independent with the same Jukes–Cantor law on the true tree. The state at
taxon zero is uniform. Orient each split by its side away from zero. On a side of length `t`
the increment modulo four has law `jcProb 1 t 0`, independently across sides and of the root.
The state at each taxon is the root state plus the increments on the sides containing it.

For every positive radius, the probability that the supremum of the mean log-likelihood
outside the closed ball reaches or exceeds the true tree's score tends to zero. The empty
supremum is minus infinity. Almost surely, for every positive radius, all maximizers lie
inside the open ball for all sufficiently long prefixes. No finite-sample existence or
uniqueness is assumed. The empty prefix has score zero.

Source: [J. Truszkowski and N. Goldman, *Maximum likelihood phylogenetic inference is consistent
on multiple sequence alignments, with or without gaps* (Preliminaries, Lemma 1 and
Theorem 1) (not read; unverified)][truszkowski2016maximum]. -/
public theorem_wanted ungappedML_consistency (n : ℕ) [NeZero n] :
    let trees : Set (SplitTree (Fin n)) := {T | 1 < n → ∀ i : Fin n, 0 < T.val {i}}
    let D := fun T U : SplitTree (Fin n) => dist (SplitTree.pathLength T) (SplitTree.pathLength U)
    let Side := {A : Finset (Fin n) // 0 ∉ A}
    let law := fun (T : SplitTree (Fin n)) (x : Fin n → Fin 4) =>
      (1 / 4 : ℝ) * ∑ z : Side → Fin 4,
        if ∀ i, x i = x 0 + ∑ A : Side, if i ∈ A.val then z A else 0 then
          ∏ A : Side, jcProb 1 (T.val A.val) 0 (z A)
        else 0
    Set.InjOn SplitTree.pathLength trees ∧
      ∀ T₀ ∈ trees, ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : ℕ → Ω → Fin n → Fin 4), (∀ i, Measurable (X i)) → iIndepFun X μ →
        (∀ i x, μ.real {ω | X i ω = x} = law T₀ x) →
        let L := fun m ω => logLik law (empiricalFreq X m ω)
        (∀ ε : ℝ, 0 < ε → Tendsto (fun m => μ {ω | (L m ω T₀ : EReal) ≤
          ⨆ T ∈ trees, ⨆ (_ : ε < D T T₀), (L m ω T : EReal)}) atTop (𝓝 0)) ∧
        ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
          ∀ T ∈ trees, IsMaxOn (L m ω) trees T → D T T₀ < ε

end WantedExt.Biology.Phylogenetics.TreeMLConsistencyWanted
