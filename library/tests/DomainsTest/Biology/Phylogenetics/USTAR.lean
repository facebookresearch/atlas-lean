/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.USTAR

open Finset Filter
open Cslib.Bioinformatics.Phylogenetics.NeighborJoining
open Domains.Biology.Phylogenetics.USTAR
open Domains.Biology.PopulationGenetics.CompactCoalescentHistories
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open Phylogenetics.Supertree
open WantedExt.Biology.InternodeDistanceVarianceWanted

-- The unused root length is negative. Only positive internal edges give clades below it.
example (t : ℝ) : ({0, 1} : Finset (Fin 4)) ∈ contractedClusters
    (.node (.node (.leaf 0) (.leaf 1) t) (.node (.leaf 2) (.leaf 3) 0) (-1)) ↔ 0 < t := by
  have ha : ({0, 1} : Finset (Fin 4)) ≠ univ := by decide
  have hu : ({0, 1} : Finset (Fin 4)) ∪ {2, 3} = univ := by decide
  simp [contractedClusters, SpeciesTree.clusters, SpeciesTree.taxa, ha, hu, branchLength, subtreeOf]

-- One taxon has no splits and the zero matrix fits its topology.
example : FitsTopology (fun _ _ : Fin 1 => 0) {{0}} := by
  refine ⟨⟨fun _ => 0, by simp⟩, ?_, ?_⟩
  · funext x y
    simp [SplitTree.pathLength]
  · simp [show unrootedSplits (n := 1) {{0}} = ∅ by decide]

-- At two taxa the suppressed root leaves a single edge, not two pendant contributions.
example : expectedInternodeDistance (n := 2)
    (fun G => if G = {{0}, {1}, univ} then 1 else 0) 0 1 = 1 := by
  have h : internodeDistance (n := 2) {{0}, {1}, univ} 0 1 = 1 := by decide +kernel
  simp [expectedInternodeDistance, ite_mul, h]

example : splitMarginals (n := 2) (fun G => if G = {{0}, {1}, univ} then 1 else 0) {0} = 1 := by
  let H : Finset (Finset (Fin 2)) := {{0}, {1}, univ}
  have hs : {({0} : Finset (Fin 2)), univ \ {0}} ∈ unrootedSplits H := by decide
  unfold splitMarginals
  rw [Fintype.sum_eq_single H]
  · simp [hs, H] at *
  · intro G h
    simp [show G ≠ {{0}, {1}, univ} from h]

-- No join is allowed, yet the output still needs its pendant split.
example (d : Fin 2 → Fin 2 → ℝ) : NJRecovers {{0}, {1}, univ} d := by
  have stop : ∀ S D C, NJRun d S D C → S.card ≤ 3 ∧ C = ∅ := by
    intro S D C h
    induction h with
    | init => exact ⟨by decide, rfl⟩
    | join _ hS _ _ _ _ ih => exact (Nat.not_le_of_lt (Nat.lt_succ_of_le ih.1) hS).elim
  refine ⟨⟨_, _, _, .init, by decide⟩, ?_⟩
  intro S D C h _
  rw [(stop S D C h).2]
  decide

example {n : ℕ} (σ : SpeciesTree n) : ¬ConsistentAt σ (fun _ => False) := by
  simp [ConsistentAt, tendsto_const_nhds_iff]
