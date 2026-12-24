/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.StrongBlackwellDominance
import Mathlib.MeasureTheory.Measure.Real

/-!
# Tests for strong Blackwell dominance and reveal-or-refine

On the two states of `Bool`:

* for any positive weights, every signal strongly Blackwell dominates the trivial signal, as
  each of its realizations lies in the trivial signal's only realization;
* for the uniform prior, the signal that reveals the state strongly dominates every signal in
  value over every discriminating class, as each of its realizations reveals the state;
* for the uniform prior, the trivial signal does not strongly dominate the revealing signal in
  value, neither over all decision problems nor in the single problem of guessing the state,
  which is discriminating on its own: the trivial signal's only realization has positive
  probability in both states and lies in no realization of the revealing signal up to a null
  set. A signal refining the trivial one then makes the revealing signal strictly valuable.
-/

namespace DomainsTest.Economics.StrongBlackwellDominance

open Domains.Economics.SignalStrengthening
open MathlibExt.Economics.StrongBlackwellDominanceWanted

/-- The uniform prior on two states. -/
private noncomputable def uniform : Bool → ℝ := fun _ => 1 / 2

private theorem uniform_pos : ∀ ω, 0 < uniform ω := fun _ => by norm_num [uniform]

private theorem uniform_sum : ∑ ω, uniform ω = 1 := by
  norm_num [uniform, Fintype.sum_bool]

/-- The realization of the revealing signal at the state `ω`. -/
private def cell (ω : Bool) : Set (Bool × ℝ) :=
  {x | x.1 = ω ∧ x.2 ∈ Set.Icc (0 : ℝ) 1}

/-- The signal that reveals the state: its realizations are the two state fibers. -/
private noncomputable def revealing : Signal Bool where
  realizations := Finset.univ.image cell
  nonempty := ⟨cell false, Finset.mem_image.mpr ⟨false, Finset.mem_univ _, rfl⟩⟩
  mem_subset := by
    rintro s hs x hx
    obtain ⟨ω, _, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨Set.mem_univ _, hx.2⟩
  mem_nonempty := by
    intro s hs
    obtain ⟨ω, _, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨(ω, 0), rfl, le_rfl, zero_le_one⟩
  mem_measurable := by
    intro s hs ω
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hs
    change MeasureTheory.NullMeasurableSet
      {x : ℝ | ω = a ∧ x ∈ Set.Icc (0 : ℝ) 1} MeasureTheory.volume
    by_cases h : ω = a
    · simpa only [h, true_and, Set.ofPred_mem_eq] using measurableSet_Icc.nullMeasurableSet
    · simpa only [h, false_and, Set.ofPred_false] using
        (MeasureTheory.nullMeasurableSet_empty :
          MeasureTheory.NullMeasurableSet (∅ : Set ℝ) MeasureTheory.volume)
  pairwise_disjoint := by
    intro s hs t ht hne
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ht
    rw [Set.disjoint_left]
    intro x hx hy
    exact hne (congrArg cell (hx.1.symm.trans hy.1))
  covers := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨s, hs, hx⟩
      obtain ⟨ω, _, rfl⟩ := Finset.mem_image.mp hs
      exact ⟨Set.mem_univ _, hx.2⟩
    · intro hx
      exact ⟨cell x.1, Finset.mem_image.mpr ⟨x.1, Finset.mem_univ _, rfl⟩, rfl, hx.2⟩

private theorem sectionProbability_full (ω : Bool) :
    sectionProbability Bool (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) ω = 1 := by
  have h : {x : ℝ | (ω, x) ∈ Set.univ ×ˢ Set.Icc (0 : ℝ) 1} = Set.Icc 0 1 := by
    ext x
    simp
  rw [sectionProbability, h, Real.volume_real_Icc_of_le zero_le_one, sub_zero]

private theorem sectionProbability_cell_of_ne {ω a : Bool} (h : ω ≠ a) :
    sectionProbability Bool (cell a) ω = 0 := by
  have hs : {x : ℝ | (ω, x) ∈ cell a} = ∅ := by
    ext x
    simp [cell, h]
  rw [sectionProbability, hs, MeasureTheory.measureReal_empty]

private theorem sectionProbability_full_diff_cell (a : Bool) :
    sectionProbability Bool (Set.univ ×ˢ Set.Icc (0 : ℝ) 1 \ cell a) (!a) = 1 := by
  have hs : {x : ℝ | (!a, x) ∈ Set.univ ×ˢ Set.Icc (0 : ℝ) 1 \ cell a} = Set.Icc 0 1 := by
    ext x
    cases a <;> simp [cell]
  rw [sectionProbability, hs, Real.volume_real_Icc_of_le zero_le_one, sub_zero]

/-- Every signal strongly Blackwell dominates the trivial signal, for any positive weights. -/
example (μ : Bool → ℝ) (hμ : ∀ ω, 0 < μ ω) (π : Signal Bool) :
    strengthening Bool (blackwellDominates Bool μ) π (Signal.trivial Bool) := by
  rw [(strongBlackwellDominance_iff_revealOrRefine_of_pos Bool μ hμ).2]
  intro s hs _
  refine Or.inr ⟨_, Finset.mem_singleton_self _, ?_⟩
  rw [Set.sdiff_eq_empty.mpr (π.mem_subset s hs)]
  simp [eventProbability, sectionProbability]

/-- The revealing signal strongly dominates every signal in value over every discriminating
class. -/
example (𝒟 : Set (DecisionProblem Bool)) (h𝒟 : IsDiscriminating Bool 𝒟) (π' : Signal Bool) :
    strengthening Bool (valueDominates Bool uniform 𝒟) revealing π' := by
  rw [((strongBlackwellDominance_iff_revealOrRefine Bool uniform uniform_pos uniform_sum).1
    𝒟 h𝒟).1]
  intro s hs _
  left
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hs
  have key : ∀ ω, 0 < sectionProbability Bool (cell a) ω → ω = a := by
    intro ω hω
    by_contra hne
    rw [sectionProbability_cell_of_ne hne] at hω
    exact lt_irrefl 0 hω
  intro ω₁ h₁ ω₂ h₂
  rw [key ω₁ h₁, key ω₂ h₂]

/-- The trivial signal's only realization neither reveals the state nor lies in a realization
of the revealing signal up to a null set. -/
private theorem not_revealOrRefine_trivial_revealing :
    ¬ revealOrRefine Bool uniform (Signal.trivial Bool) revealing := by
  intro h
  have hpos : 0 < eventProbability Bool uniform (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) := by
    simp only [eventProbability, sectionProbability_full, uniform]
    norm_num
  rcases h _ (Finset.mem_singleton_self _) hpos with hsing | ⟨s', hs', hzero⟩
  · have h₁ : 0 < sectionProbability Bool (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) true := by
      rw [sectionProbability_full]
      exact one_pos
    have h₂ : 0 < sectionProbability Bool (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) false := by
      rw [sectionProbability_full]
      exact one_pos
    exact absurd (hsing h₁ h₂) (by decide)
  · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hs'
    have hsum : eventProbability Bool uniform (Set.univ ×ˢ Set.Icc (0 : ℝ) 1 \ cell a) =
        ∑ ω, uniform ω * sectionProbability Bool (Set.univ ×ˢ Set.Icc (0 : ℝ) 1 \ cell a) ω :=
      rfl
    have hle : uniform (!a) *
        sectionProbability Bool (Set.univ ×ˢ Set.Icc (0 : ℝ) 1 \ cell a) (!a) ≤
        ∑ ω, uniform ω * sectionProbability Bool (Set.univ ×ˢ Set.Icc (0 : ℝ) 1 \ cell a) ω :=
      Finset.single_le_sum
        (f := fun ω =>
          uniform ω * sectionProbability Bool (Set.univ ×ˢ Set.Icc (0 : ℝ) 1 \ cell a) ω)
        (fun ω _ => mul_nonneg (uniform_pos ω).le MeasureTheory.measureReal_nonneg)
        (Finset.mem_univ _)
    rw [← hsum, hzero, sectionProbability_full_diff_cell] at hle
    norm_num [uniform] at hle

/-- The trivial signal does not strongly Blackwell dominate the revealing signal. -/
example : ¬ strengthening Bool (blackwellDominates Bool uniform) (Signal.trivial Bool)
    revealing := by
  rw [(strongBlackwellDominance_iff_revealOrRefine Bool uniform uniform_pos uniform_sum).2]
  exact not_revealOrRefine_trivial_revealing

/-- The decision problem of guessing the state: action `ω` pays `1` in state `ω` and `0` in the
other state. -/
private noncomputable def guess : DecisionProblem Bool :=
  ⟨{Pi.single true 1, Pi.single false 1}, ⟨_, Set.mem_insert _ _⟩, (Set.toFinite _).isCompact⟩

/-- No action of the guessing problem is optimal in both states. -/
private theorem isDiscriminating_guess : IsDiscriminating Bool {guess} := by
  intro ω₁ ω₂ hne
  refine ⟨guess, Set.mem_singleton _, ?_⟩
  rintro ⟨a, ha, h₁, h₂⟩
  have h₁' := isMaxOn_iff.mp h₁ (Pi.single ω₁ 1)
  have h₂' := isMaxOn_iff.mp h₂ (Pi.single ω₂ 1)
  have hmem : ∀ ω : Bool, Pi.single ω (1 : ℝ) ∈ guess.val := by
    intro ω
    cases ω
    · exact Set.mem_insert_of_mem _ rfl
    · exact Set.mem_insert _ _
  replace h₁' := h₁' (hmem ω₁)
  replace h₂' := h₂' (hmem ω₂)
  simp only [guess, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl <;> cases ω₁ <;> cases ω₂ <;> simp_all <;> linarith

/-- In the guessing problem alone, the trivial signal does not strongly dominate the revealing
signal in value. -/
example : ¬ strengthening Bool (valueDominates Bool uniform {guess}) (Signal.trivial Bool)
    revealing := by
  rw [((strongBlackwellDominance_iff_revealOrRefine Bool uniform uniform_pos uniform_sum).1
    _ isDiscriminating_guess).1]
  exact not_revealOrRefine_trivial_revealing

/-- A signal refining the trivial signal makes the revealing signal strictly valuable in the
guessing problem. -/
example : ∃ πh : Signal Bool, Signal.join Bool (Signal.trivial Bool) πh = πh ∧
    signalValue Bool uniform guess πh <
      signalValue Bool uniform guess (Signal.join Bool revealing πh) := by
  obtain ⟨πh, hjoin, ⟨D, hD, hlt⟩, -⟩ :=
    ((strongBlackwellDominance_iff_revealOrRefine Bool uniform uniform_pos uniform_sum).1
      _ isDiscriminating_guess).2 _ _ not_revealOrRefine_trivial_revealing
  rw [Set.mem_singleton_iff] at hD
  subst hD
  exact ⟨πh, hjoin, hlt⟩

end DomainsTest.Economics.StrongBlackwellDominance
