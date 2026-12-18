/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Alignment.SensitiveBucketing
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.EditDistance.Algorithm
meta import Mathlib.Data.Fintype.Pi
meta import Mathlib.Data.Fintype.Prod

/-!
# Tests for labelled substitution stars
-/

public section

namespace Cslib.Bioinformatics.Alignment.SensitiveBucketingTests

open Cslib.Algorithms.Lean Cslib.Bioinformatics.Alignment.SensitiveBucketing

-- With one coordinate, all three letters share the same (empty-context) label.
example : (stars (fun _ : Fin 1 ↦ (0 : Fin 3)) ∩ stars (fun _ : Fin 1 ↦ (2 : Fin 3))).Nonempty :=
  ⟨(0, Fin.elim0), funext (fun i ↦ i.elim0), funext (fun i ↦ i.elim0)⟩

private def up (i : Fin 2) : Bool := decide (i = 1)

private def down (i : Fin 2) : Bool := decide (i = 0)

-- Losing the position gives a false positive on a transposition.
example : Fin.removeNth 0 up = Fin.removeNth 1 down := by decide +kernel

/-- A transposition of two distinct letters is not a unit-cost Levenshtein edit. -/
theorem transposition_not_near :
    ¬ (stars (fun i : Fin 2 ↦ decide (i = 1)) ∩ stars (fun i ↦ decide (i = 0))).Nonempty := by
  change ¬ (stars up ∩ stars down).Nonempty
  rw [stars_inter_iff, editDistance_ofFn_le_one_iff]
  exact fun h ↦ (by decide : (0 : Fin 2) ≠ 1)
    (h (by decide +kernel : up 0 ≠ down 0) (by decide +kernel : up 1 ≠ down 1))

-- Outside the hypotheses: no coordinate is available at length zero, even for a self-pair.
example : ¬ IsSensitive 1 2 (fun _ : Fin 0 → Bool ↦ (∅ : Set Unit)) := by
  intro h
  obtain ⟨_, hb, _⟩ := h.near_inter Fin.elim0 Fin.elim0 (by rw [editDistance_self]; decide)
  exact hb

-- A singleton alphabet admits a one-label assignment even at length two.
example : ∃ f : (Fin 2 → Unit) → Set Unit, IsSensitive 1 2 f ∧
    ∀ x, (f x).encard < 2 := by
  refine ⟨fun _ ↦ Set.univ, ⟨by decide, fun _ _ _ ↦ ⟨(), trivial, trivial⟩, ?_⟩, ?_⟩
  · intro x y h
    rw [Subsingleton.elim x y, editDistance_self] at h
    omega
  · intro x
    simp

-- Six labels for ternary pairs, two memberships per word and three members in a fiber.
example (x : Fin 2 → Fin 3) (b : Fin 2 × (Fin 1 → Fin 3)) :
    Fintype.card (Fin 2 × (Fin 1 → Fin 3)) = 6 ∧ (stars x).encard = 2 ∧
      {y | b ∈ stars y}.encard = 3 := by
  exact ⟨by simp, encard_stars x, (encard_star_fiber b).trans (by simp)⟩

-- Exhaust both word and label spaces; evaluate the actual assignment and the tabulated algorithm.
private meta instance {k q : ℕ} (x : Fin (k + 1) → Fin q) (b : Fin (k + 1) × (Fin k → Fin q)) :
    Decidable (b ∈ stars x) := inferInstanceAs (Decidable (b.1.removeNth x = b.2))

private meta def checkPairs (k q : ℕ) : Bool := decide <|
  ∀ x y : Fin (k + 1) → Fin q,
    (∃ b, b ∈ stars x ∧ b ∈ stars y) ↔ (editDistance (List.ofFn x) (List.ofFn y)).ret.distance ≤ 1

run_cmd
  for (k, q) in [(0, 3), (1, 2), (1, 3), (2, 2)] do
    unless checkPairs k q do throwError "bucketing disagrees with edit distance: k={k}, q={q}"

end Cslib.Bioinformatics.Alignment.SensitiveBucketingTests
