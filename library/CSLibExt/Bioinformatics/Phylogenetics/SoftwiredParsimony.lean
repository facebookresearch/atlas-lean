/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.SoftwiredParsimony.Blocks

/-!
# Softwired parsimony on a rooted acyclic network

Each block chooses a displayed tree independently. Sites in that block must share the same
tree, but their internal states need not agree. The ordinary score uses singleton blocks.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Phylogenetics.Parsimony

open Finset Relation

/-- Softwired parsimony score of a finite rooted acyclic digraph whose original leaves are in
bijection with the taxa. The finite alphabet has nonnegative directed costs with zero diagonal.
For each block of sites, minimize the sum of site costs over choices of one incoming arc per
nonroot, suppressing unary nonroots and leaving new leaves unpinned. Sum the block minima.
Disjoint blocks give the block score, and all singleton blocks give the ordinary score.
For other families this formula still counts every supplied block once. The cost hypotheses
specify the model. The formula does not use their proofs, but `site_eq` needs nonnegativity
to recover the real cost. A zero diagonal is not needed for that equality. -/
noncomputable def softwiredScore {V X A : Type} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] (G : Digraph V) [DecidableRel G.Adj] (r : V)
    (hd : G.IsAcyclic) (hr : ∀ v, ReflTransGen G.Adj r v)
    (leaf : X ≃ ↥G.leaves) (W : A → A → ℝ) (_hw : ∀ a b, 0 ≤ W a b) (_hz : ∀ a, W a a = 0)
    {k : ℕ} (obs : Fin k → X → A) (blocks : Finset (Finset (Fin k))) : ℝ :=
  ∑ b ∈ blocks, sInf (Set.range fun s : Switch G r =>
    ∑ i ∈ b, site (compile G r hd hr leaf W (obs i) s))

variable {V X A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
  (G : Digraph V) [DecidableRel G.Adj] (r : V) (hd : G.IsAcyclic)
  (hr : ∀ v, ReflTransGen G.Adj r v) (leaf : X ≃ ↥G.leaves)
  (W : A → A → ℝ) (hw : ∀ a b, 0 ≤ W a b) (hz : ∀ a, W a a = 0)
  {k : ℕ} (obs : Fin k → X → A)

/-- For any finite family of blocks on a reachable finite DAG with bijectively labelled
leaves, a finite alphabet and nonnegative costs with zero diagonal, the score is the sum of
the minima over displayed trees, with the same tree at all sites of a block. -/
theorem softwiredScore_blocks (blocks : Finset (Finset (Fin k))) :
    softwiredScore G r hd hr leaf W hw hz obs blocks =
      ∑ b ∈ blocks, blockCost G r hd leaf W obs b := by
  exact sum_congr rfl fun b _ => compiled_block G r hd hr leaf W obs hw b

/-- On a reachable finite DAG with bijectively labelled leaves, a finite alphabet and
nonnegative costs with zero diagonal, one block per column gives the sum of the individual
site minima over displayed trees. -/
theorem softwiredScore_singletons :
    softwiredScore G r hd hr leaf W hw hz obs (univ.image fun i => {i}) =
      ∑ i, sInf {c | ∃ T ∈ displays r G hd, treeCost leaf W (obs i) T = c} := by
  rw [softwiredScore_blocks, Finset.sum_image (by intro i _ j _ h; simpa using h)]
  simp [blockCost]

/-- For a reachable finite acyclic digraph with its original leaves labelled bijectively,
a finite alphabet, and nonnegative directed costs with zero diagonal, the score is the
least total cost attained by choosing a displayed tree and an extending sequence labeling
independently for each block. This holds for any finite family, including disjoint blocks. -/
theorem softwiredScore_least (blocks : Finset (Finset (Fin k))) :
    IsLeast {c | ∃ (T : Finset (Fin k) → Display V) (f : Finset (Fin k) → V → Fin k → A),
      (∀ b ∈ blocks, T b ∈ displays r G hd ∧ Extends G leaf obs (f b)) ∧
      (∑ b ∈ blocks, sequenceCost W (T b) b (f b)) = c}
      (softwiredScore G r hd hr leaf W hw hz obs blocks) := by
  rw [softwiredScore_blocks]
  have h (b) := block_least G r hd hr leaf W obs b
  constructor
  · have ex (b) : ∃ T f, (T ∈ displays r G hd ∧ Extends G leaf obs f) ∧
        sequenceCost W T b f = blockCost G r hd leaf W obs b := by
      obtain ⟨T, ht, f, hf, hc⟩ := (h b).1
      exact ⟨T, f, ⟨ht, hf⟩, hc⟩
    choose T f hf he using ex
    exact ⟨T, f, fun b _ => hf b, sum_congr rfl fun b _ => he b⟩
  · rintro _ ⟨T, f, hf, rfl⟩
    exact sum_le_sum fun b hb => (h b).2 ⟨_, (hf b hb).1, _, (hf b hb).2, rfl⟩

/-- Grouping sites into disjoint blocks that cover all columns cannot lower the ordinary
score on a finite reachable acyclic network with bijectively labelled leaves, finite states and
nonnegative costs with zero diagonal. -/
theorem softwiredScore_le_blocks (blocks : Finset (Finset (Fin k)))
    (disj : (blocks : Set (Finset (Fin k))).PairwiseDisjoint id)
    (cover : blocks.biUnion id = univ) :
    softwiredScore G r hd hr leaf W hw hz obs (univ.image fun i => {i}) ≤
      softwiredScore G r hd hr leaf W hw hz obs blocks := by
  rw [softwiredScore_blocks, softwiredScore_blocks, sum_image (by intro i _ j _ h; simpa using h)]
  let cost := fun i => blockCost G r hd leaf W obs {i}
  have he : ∑ i, cost i = ∑ b ∈ blocks, ∑ i ∈ b, cost i := by
    rw [← cover]
    exact sum_biUnion disj
  refine he.trans_le (sum_le_sum fun b _ => ?_)
  obtain ⟨T, ht, f, hf, hc⟩ := (block_least G r hd hr leaf W obs b).1
  rw [← hc, sequenceCost_eq]
  apply sum_le_sum
  intro i _
  have h := (block_least G r hd hr leaf W obs {i}).2
    (show sequenceCost W T {i} f ∈ {c | ∃ U ∈ displays r G hd, ∃ g, Extends G leaf obs g ∧
      sequenceCost W U {i} g = c} from ⟨T, ht, f, hf, rfl⟩)
  simpa [sequenceCost_eq, cost] using h

end Cslib.Bioinformatics.Phylogenetics.Parsimony
