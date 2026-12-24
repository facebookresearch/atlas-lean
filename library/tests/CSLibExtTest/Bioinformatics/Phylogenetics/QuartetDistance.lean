/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Phylogenetics.QuartetDistance

/-! Tests for quartet distance and the degenerate caterpillar spine. -/

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits

namespace CSLibExtTest.Bioinformatics.Phylogenetics.QuartetDistance

variable {X : Type} [Fintype X] [DecidableEq X]

open Classical in
example (S T : UnrootedBinaryTree X) :
    quartetDistance S T = (Fintype.card X).choose 4 -
      (quartets.filter fun q => ∃ ρ ∈ resolutions q, Induces S q ρ ∧ Induces T q ρ).card := by
  have h := Finset.card_filter_add_card_filter_not (s := quartets)
    (fun q => ∃ ρ ∈ resolutions q, Induces S q ρ ∧ Induces T q ρ)
  rw [show (quartets (X := X)).card = (Fintype.card X).choose 4 by
    rw [quartets, Finset.card_powersetCard, Finset.card_univ]] at h
  rw [← h, Nat.add_sub_cancel_left]
  rfl

example (T : UnrootedBinaryTree X) : quartetDistance T T = 0 := by
  simp only [quartetDistance, Finset.card_eq_zero, Finset.filter_eq_empty_iff, not_not]
  intro q hq
  obtain ⟨ρ, hρ, hT⟩ := exists_induces T hq
  exact ⟨ρ, hρ, hT, hT⟩

-- There is just one four-taxon subset, and some pair of trees disagrees on it.
example : ∃ S T : UnrootedBinaryTree (Fin 4), quartetDistance S T = 1 := by
  let Q := Quot (UnrootedBinaryTree.Iso (X := Fin 4))
  have hc : Nat.card Q = 3 := by
    unfold Q
    rw [nat_card_unrootedBinaryTree 4 (by decide)]
    decide
  have : Finite Q := Nat.finite_of_card_ne_zero (by omega)
  have : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨s, t, hne⟩ := exists_pair_ne Q
  obtain ⟨S, rfl⟩ := Quot.exists_rep s
  obtain ⟨T, rfl⟩ := Quot.exists_rep t
  refine ⟨S, T, ?_⟩
  have hle : quartetDistance S T ≤ 1 := by
    calc
      quartetDistance S T ≤ (quartets (X := Fin 4)).card := by
        apply Finset.card_le_card
        simp only [Finset.subset_iff, Finset.mem_filter]
        exact fun _ h => h.1
      _ = 1 := by rw [quartets, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
  suffices quartetDistance S T ≠ 0 by omega
  intro h
  simp only [quartetDistance, Finset.card_eq_zero, Finset.filter_eq_empty_iff, not_not] at h
  apply hne
  apply Quot.sound
  apply iso_of_induces_iff
  intro q hq ρ hρ
  obtain ⟨σ, hσ, hS, hT⟩ := h hq
  exact ⟨fun hs => (induces_unique S hq hρ hσ hs hS).symm ▸ hT,
    fun ht => (induces_unique T hq hρ hσ ht hT).symm ▸ hS⟩

-- A single internal vertex needs only the length-zero path.
example (T : UnrootedBinaryTree (Fin 3)) (c : T.V)
    (hc : ∀ v, T.G.degree v = 3 → v = c) : IsCaterpillar T := by
  refine ⟨c, c, .nil, .nil, fun v hv => ?_⟩
  simp [hc v hv]

end CSLibExtTest.Bioinformatics.Phylogenetics.QuartetDistance
