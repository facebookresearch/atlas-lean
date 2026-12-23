/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.CompetitionInducedDormancyBranching.TraitCoordinates
import Mathlib.Tactic.Linarith

/-!
# Tracking a monomorphic witness and the width of a resident pair

A segment starts at a singleton and consists of local one- or two-trait states with nondecreasing
width. A local pair may extend the segment if its width is at least the previous width. If the
interval between the two recorded endpoints meets `[-η/4, η/4]` and has width at most `η/2`,
both endpoints lie in `[-3η/4, 3η/4]`.
-/

@[expose] public section

namespace WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.BranchingWitness
open Set TraitInterval

/-- Through index `n`, inclusive, no recorded width on path `z` exceeds `η/2`. -/
def unfinished (η : ℝ) (n : ℕ) (z : ℕ → List ℝ) := ∀ j ≤ n, width (z j) ≤ η / 2
/-- A singleton at `i` and, on the closed index interval `[i, n]`, only one- or two-trait
lists supported in `[-η, η]`, with nondecreasing width. -/
def segmentOK (η : ℝ) (z : ℕ → List ℝ) (i n : ℕ) := (z i).length = 1 ∧
  (∀ j ∈ Icc i n, ((z j).length = 1 ∨ (z j).length = 2) ∧ ∀ y ∈ z j, y ∈ Icc (-η) η) ∧
  MonotoneOn (fun j => width (z j)) (Icc i n)


/-- The first two padded coordinates of any trait list lie between their minimum and maximum. -/
theorem endpoint_bounds (s : List ℝ) :
    lo s ≤ fstT s ∧ fstT s ≤ hi s ∧ lo s ≤ sndT s ∧ sndT s ≤ hi s :=
  ⟨min_le_left _ _, le_max_left _ _, min_le_right _ _, le_max_right _ _⟩

/-- If `lo s ≤ η/4`, `hi s ≥ -η/4`, and `width s ≤ η/2`, then `lo s ≥ -3η/4` and
`hi s ≤ 3η/4`. The endpoint bounds are non-strict. -/
theorem anchored_bounds {η : ℝ} {s : List ℝ} (hl : lo s ≤ η / 4) (hr : -η / 4 ≤ hi s) (hw :
    width s ≤ η / 2) :
    -(3 * η / 4) ≤ lo s ∧ hi s ≤ 3 * η / 4 := by
  unfold width at hw
  constructor <;> linarith


/-- For a two-trait list, `-η ≤ lo s` and `hi s ≤ η` imply every listed trait lies in
`[-η, η]`. -/
lemma pair_range {s : List ℝ} {η : ℝ} (hs : s.length = 2) (hl : -η ≤ lo s) (hr : hi s ≤ η) :
    ∀ y ∈ s, y ∈ Icc (-η) η := by
  intro y hy
  have hp := as_pair hs
  rw [hp] at hy
  obtain ⟨f1, f2, g1, g2⟩ := endpoint_bounds s
  rcases List.mem_cons.mp hy with hy | hy
  · rw [hy]; exact ⟨hl.trans f1, f2.trans hr⟩
  · rw [List.mem_singleton.mp hy]; exact ⟨hl.trans g1, g2.trans hr⟩

/-- A singleton at time `n` followed by a pair at `n + 1` forms a segment on `[n, n+1]`
if both lists lie in `[-η, η]`. -/
lemma start_segment {η : ℝ} {z : ℕ → List ℝ} {n : ℕ} (hs : (z n).length = 1)
    (ht : (z (n + 1)).length = 2) (hfirst : ∀ y ∈ z n, y ∈ Icc (-η) η)
    (hnext : ∀ y ∈ z (n + 1), y ∈ Icc (-η) η) : segmentOK η z n (n + 1) := by
  have hw0 : width (z n) = 0 := (congrArg width (as_single hs)).trans (width_single _)
  have hw1 : 0 ≤ width (z (n + 1)) := sub_nonneg.mpr (min_le_max : lo _ ≤ hi _)
  refine ⟨hs, fun j hj => ?_, fun i hi j hj hij => ?_⟩
  · obtain ⟨h1, h2⟩ := hj
    rcases (show j = n ∨ j = n + 1 by omega) with rfl | rfl
    · exact ⟨Or.inl hs, hfirst⟩
    · exact ⟨Or.inr ht, hnext⟩
  · obtain ⟨h1, h2⟩ := hi
    obtain ⟨h3, h4⟩ := hj
    rcases (show i = j ∨ (i = n ∧ j = n + 1) by omega) with h | ⟨rfl, rfl⟩
    · exact h ▸ le_rfl
    · exact hw0.le.trans hw1

/-- A segment through `n` extends to `n + 1` when the next state is a pair in `[-η, η]`
whose width is at least that at `n`; the initial singleton index does not change. -/
lemma extend_segment {η : ℝ} {z : ℕ → List ℝ} {i n : ℕ} (h : segmentOK η z i n)
    (ht : (z (n + 1)).length = 2) (hr : ∀ y ∈ z (n + 1), y ∈ Icc (-η) η)
    (hw : width (z n) ≤ width (z (n + 1))) : segmentOK η z i (n + 1) := by
  refine ⟨h.1, fun j hj => ?_, fun j hj k hk hjk => ?_⟩
  · rcases le_or_gt j n with hl | hl
    · exact h.2.1 _ ⟨hj.1, hl⟩
    · have he : j = n + 1 := by have hjn := hj.2; omega
      subst j; exact ⟨Or.inr ht, hr⟩
  · by_cases hl : k ≤ n
    · exact h.2.2 ⟨hj.1, hjk.trans hl⟩ ⟨hk.1, hl⟩ hjk
    · have he : k = n + 1 := by have hkn := hk.2; omega
      subst k
      by_cases hle : j ≤ n
      · exact (h.2.2 ⟨hj.1, hle⟩ ⟨hj.1.trans hle, le_rfl⟩ hle).trans hw
      · have he : j = n + 1 := by omega
        subst j; rfl

end WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.BranchingWitness
