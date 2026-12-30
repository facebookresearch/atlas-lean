/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Rearrangement.GreedyDCJRun

/-!
# Tests for greedy double-cut-and-join runs

Each run below is given with its visiting orders and its whole output. Together they cover joining
two telomeres, an adjacency that is already present, splitting an adjacency, extending an
adjacency to a telomere, recombining two adjacencies, a visit that an earlier replacement made
unnecessary, and a genome without genes.
-/

namespace Cslib.Bioinformatics.Rearrangement.GreedyDCJ.Tests

open MetaMathlibExt.Complexity.NPComplete.DCJMedian (IsGenome)

/-- The graph on the extremities of `N` genes with the listed adjacencies. -/
private def graph (N : ℕ) (l : List (Fin (2 * N) × Fin (2 * N))) : SimpleGraph (Fin (2 * N)) where
  Adj p q := p ≠ q ∧ ((p, q) ∈ l ∨ (q, p) ∈ l)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance (N : ℕ) (l : List (Fin (2 * N) × Fin (2 * N))) :
    DecidableRel (graph N l).Adj :=
  fun p q => inferInstanceAs (Decidable (p ≠ q ∧ ((p, q) ∈ l ∨ (q, p) ∈ l)))

private instance (N : ℕ) (l : List (Fin (2 * N) × Fin (2 * N))) : Decidable (IsGenome (graph N l)) :=
  inferInstanceAs (Decidable (∀ _ _ _, _ → _ → _))

/-- A run between two listed genomes, from its orders and its output. -/
private def run {N : ℕ} (a b : List (Fin (2 * N) × Fin (2 * N))) (t : List (Fin (2 * N)))
    (o : List (Replacement (Fin (2 * N))))
    (hA : IsGenome (graph N a)) (hB : IsGenome (graph N b))
    (h₁ : (b.map fun e => s(e.1, e.2)).Nodup)
    (h₂ : ∀ e, e ∈ b.map (fun e => s(e.1, e.2)) ↔ e ∈ (graph N b).edgeSet)
    (h₃ : t.Nodup) (h₄ : ∀ p, p ∈ t ↔ ∀ x, ¬ (graph N b).Adj p x)
    (h₅ : o = record visitAdjacency (elements (graph N a)) b ++
      record visitTelomere
        ((record visitAdjacency (elements (graph N a)) b).foldl Replacement.apply
          (elements (graph N a))) t) :
    Run (graph N a) (graph N b) :=
  ⟨hA, hB, b, h₁, h₂, t, h₃, h₄, o, h₅⟩

/-- Joining the two telomeres of one gene inserts only the pair. -/
private def join : Run (graph 1 []) (graph 1 [(0, 1)]) :=
  run _ _ [] [⟨{{0}, {1}}, {{0, 1}}⟩]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- An adjacency already present is left alone. -/
private def present : Run (graph 1 [(0, 1)]) (graph 1 [(1, 0)]) :=
  run _ _ [] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The adjacency is split at the visit to `0`, and the visit to `1` then does nothing. -/
private def split : Run (graph 1 [(0, 1)]) (graph 1 []) :=
  run _ _ [0, 1] [⟨{{0, 1}}, {{0}, {1}}⟩]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- An adjacency and a telomere: the partner `0` of `1` becomes a telomere. -/
private def exchange : Run (graph 2 [(0, 1)]) (graph 2 [(1, 2)]) :=
  run _ _ [3, 0] [⟨{{0, 1}, {2}}, {{1, 2}, {0}}⟩]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Two adjacencies: the first replacement also creates the second target adjacency. -/
private def recombine : Run (graph 2 [(0, 1), (2, 3)]) (graph 2 [(1, 2), (3, 0)]) :=
  run _ _ [] [⟨{{0, 1}, {2, 3}}, {{1, 2}, {0, 3}}⟩]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Both passes record a replacement, the join before the split. -/
private def bothPasses : Run (graph 2 [(2, 3)]) (graph 2 [(0, 1)]) :=
  run _ _ [3, 2] [⟨{{0}, {1}}, {{0, 1}}⟩, ⟨{{2, 3}}, {{3}, {2}}⟩]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Replaying the output of `bothPasses` turns the elements of the source into those of the
target. -/
example : bothPasses.output.foldl Replacement.apply (elements (graph 2 [(2, 3)])) =
    elements (graph 2 [(0, 1)]) := by decide

/-- With no genes there is a run, and its output is empty. -/
example : ∃ R : Run (graph 0 []) (graph 0 []), R.output = [] := by
  obtain ⟨R⟩ := Run.nonempty (A := graph 0 []) (B := graph 0 []) (by decide) (by decide)
  exact ⟨R, R.eq_nil_of_no_genes.2.2⟩

/-- A graph in which an extremity has two neighbours is no genome, so no run starts from it. -/
example : IsEmpty (Run (graph 2 [(0, 1), (0, 2)]) (graph 2 [])) :=
  ⟨fun R => absurd R.source_isGenome (by decide)⟩

end Cslib.Bioinformatics.Rearrangement.GreedyDCJ.Tests
