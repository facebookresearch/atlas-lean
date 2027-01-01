/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.SoftwiredParsimony.Real

/-!
# One displayed tree per block

For a fixed tree the minimizing column assignments can be combined into a sequence assignment.
When the tree may vary across blocks, the minimum is taken outside each block's sum.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Phylogenetics.Parsimony

open Finset Relation

variable {V X A : Type} [Fintype V] [DecidableEq V]
  (G : Digraph V) [DecidableRel G.Adj] (r : V) (hd : G.IsAcyclic)
  (hr : ∀ v, ReflTransGen G.Adj r v) (leaf : X ≃ ↥G.leaves) (W : A → A → ℝ)
  {k : ℕ} (obs : Fin k → X → A)

/-- A sequence labeling agrees with the observed alignment at every original leaf. -/
def Extends (f : V → Fin k → A) := ∀ i, Fits leaf (obs i) (fun v => f v i)

include r hd in
omit [DecidableEq V] in
/-- For a finite acyclic digraph, a vertex `r`, a bijection with its leaves and a finite
alphabet, the sum of site minima for a fixed arc set is the attained minimum of the sequence
score on any block, even empty, over all extensions of the alignment. -/
theorem tree_block [Finite A] (T : Display V) (b : Finset (Fin k)) :
    IsLeast {c | ∃ f, Extends G leaf obs f ∧ sequenceCost W T b f = c}
      (∑ i ∈ b, treeCost leaf W (obs i) T) := by
  have h (i) := treeCost_least leaf r hd W (obs i) T
  choose f hf hc using fun i => (h i).1
  constructor
  · refine ⟨fun v i => f i v, hf, ?_⟩
    rw [sequenceCost_eq]
    exact sum_congr rfl fun i _ => hc i
  · rintro _ ⟨g, hg, rfl⟩
    rw [sequenceCost_eq]
    exact sum_le_sum fun i _ => (h i).2 ⟨_, hg i, rfl⟩

/-- The `sInf` of summed site costs over distinct displayed trees. Reachability from `r`
ensures there is a display. For a finite alphabet, see `block_least` for attainment. -/
noncomputable def blockCost (b : Finset (Fin k)) : ℝ :=
  sInf {c | ∃ T ∈ displays r G hd, (∑ i ∈ b, treeCost leaf W (obs i) T) = c}

include hr in
/-- For a finite reachable DAG, leaf bijection and finite alphabet the block cost is attained
on one displayed tree and one extension of the alignment and bounds every such cost below. -/
theorem block_least [Finite A] (b : Finset (Fin k)) :
    IsLeast {c | ∃ T ∈ displays r G hd, ∃ f, Extends G leaf obs f ∧ sequenceCost W T b f = c}
      (blockCost G r hd leaf W obs b) := by
  obtain ⟨s⟩ := switch_nonempty G r hr
  have h : (displays r G hd).Nonempty := ⟨_, mem_image.mpr ⟨s, mem_univ _, rfl⟩⟩
  let cost := fun T => ∑ i ∈ b, treeCost leaf W (obs i) T
  obtain ⟨T, ht, hm⟩ := (displays r G hd).exists_min_image cost h
  have he : IsLeast {c | ∃ U ∈ displays r G hd, cost U = c} (cost T) := by
    refine ⟨⟨T, ht, rfl⟩, ?_⟩
    rintro _ ⟨U, hu, rfl⟩
    exact hm U hu
  have hcost : blockCost G r hd leaf W obs b = cost T := he.csInf_eq
  rw [hcost]
  refine ⟨⟨T, ht, (tree_block G r hd leaf W obs T b).1⟩, ?_⟩
  rintro _ ⟨U, hu, f, hf, rfl⟩
  exact (hm U hu).trans ((tree_block G r hd leaf W obs U b).2 ⟨f, hf, rfl⟩)

/-- For nonnegative costs on a finite alphabet and a finite reachable DAG with bijectively
labelled leaves, minimizing over switchings gives the block minimum over displayed trees. -/
theorem compiled_block [Fintype A] [DecidableEq A] (hw : ∀ a b, 0 ≤ W a b)
    (b : Finset (Fin k)) :
    sInf (Set.range fun s : Switch G r => ∑ i ∈ b, site (compile G r hd hr leaf W (obs i) s)) =
      blockCost G r hd leaf W obs b := by
  simp only [site_eq G r hd hr leaf W hw, blockCost]
  congr 1
  ext c
  simp only [Set.mem_range, Set.mem_ofPred_eq, displays, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨_, ⟨s, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    exact ⟨s, rfl⟩

end Cslib.Bioinformatics.Phylogenetics.Parsimony
