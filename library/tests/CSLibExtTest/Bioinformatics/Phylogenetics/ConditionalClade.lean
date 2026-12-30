/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Phylogenetics.ConditionalClade

/-! # Tests for the conditional clade estimate -/

namespace CSLibExtTest.Bioinformatics.Phylogenetics.ConditionalClade

open Finset Cslib.Bioinformatics.Phylogenetics
open SubsplitDAGPruning SubsplitDAGPruning.Topology ConditionalClade

private def triple (a : ℕ) (b : Bool) : Topology ℕ :=
  if b then node (leaf a) (node (leaf (a + 1)) (leaf (a + 2)))
  else node (node (leaf a) (leaf (a + 1))) (leaf (a + 2))

private def sample (i : Fin 3) : {t // t ∈ topologies (range 3)} :=
  ⟨triple 0 (i == 0), by
    rw [mem_topologies]
    unfold triple
    split <;> simp only [IsCanonical, taxa] <;> decide⟩

-- A sample with two copies of the same tree. The cherry occurs only twice, with one split.
example : frequency sample {0, 1} ({0}, {1}) = 1 := by
  unfold frequency
  rw [show (univ.filter fun i => splitAt {0, 1} (sample i).val = some ({0}, {1})).card = 2
        by decide,
      show (univ.filter fun i => (splitAt {0, 1} (sample i).val).isSome).card = 2 by decide]
  norm_num

example : frequency sample (range 3) ({0, 1}, {2}) = 2 / 3 := by
  unfold frequency
  congr 1

example : frequency sample {0, 2} ({0}, {2}) = 0 := frequency_eq_zero sample (by decide)

example : splitAt {1, 2} (triple 0 true) = some ({1}, {2}) := by decide

example : estimate sample (leaf 0) = 1 := rfl

private def joined (b : Bool × Bool × Bool) : Topology ℕ :=
  node (triple 0 b.1) (node (triple 3 b.2.1) (triple 6 b.2.2))

private theorem joined_mem (b : Bool × Bool × Bool) : joined b ∈ topologies (range 9) := by
  rw [mem_topologies]
  rcases b with ⟨_ | _, _ | _, _ | _⟩ <;>
    simp only [joined, triple, Bool.false_eq_true, ↓reduceIte, IsCanonical, taxa] <;> decide

private def pairSample (i : Fin 2) : {t // t ∈ topologies (range 9)} :=
  ⟨joined (i == 0, i == 0, i == 0), joined_mem _⟩

-- Two trees support eight distinct recombinations across three disjoint clades.
example : 8 ≤ ((topologies (range 9)).filter fun t => amalgamable pairSample t).card := by
  have h : (univ.image joined).card = 8 := by decide
  rw [← h]
  apply card_le_card
  intro t ht
  obtain ⟨b, -, rfl⟩ := mem_image.mp ht
  refine mem_filter.mpr ⟨joined_mem b, ?_⟩
  rcases b with ⟨_ | _, _ | _, _ | _⟩ <;> decide

-- A recombination not equal to either input has positive estimated mass.
example : estimate pairSample (joined (true, false, true)) = 1 / 8 := by
  let one : ℝ := ↑(1 : ℕ)
  let two : ℝ := ↑(2 : ℕ)
  change two / two * (one / two * 1 * (one / one * 1 * 1)) *
    (two / two * (one / two * (one / one * 1 * 1) * 1) * (one / two * 1 * (one / one * 1 * 1))) = _
  norm_num [one, two]

end CSLibExtTest.Bioinformatics.Phylogenetics.ConditionalClade
