/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.DetectableIBD

/-! # Rectangular approximations of the spanning threshold

For mesh width `d ≥ 0`, the union at level `m` contains every spanning hit at threshold
`(m+1)*d` and is contained in the spanning event at threshold `m*d`. For a finite measure
and measurable left and right reaches, if rectangle `(i, j)` has mass `p (i + j)`, the union
has mass `(m+1)*p m - m*p (m+1)`.
-/

@[expose] public noncomputable section

open MeasureTheory Finset

namespace Domains.Biology.PopulationGenetics.Coalescent.DetectableIBD.Grid

variable {Ω : Type*} (l r : Ω → ENNReal) (d : ℝ)

/-- Mesh coordinate, expressed in the same type as the two reaches. -/
def step (i : ℕ) := ENNReal.ofReal (i * d)

private theorem step_mono {d : ℝ} (hd : 0 ≤ d) : Monotone (step d) := by
  intro i j hij
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hd)

private theorem step_add {d : ℝ} (hd : 0 ≤ d) (i j : ℕ) : step d i + step d j = step d (i + j) := by
  simp only [step, Nat.cast_add, add_mul]
  exact (ENNReal.ofReal_add (by positivity) (by positivity)).symm

/-- Both extents are at least their respective lower mesh coordinates. -/
def rect (i j : ℕ) : Set Ω := {u | step d i ≤ l u ∧ step d j ≤ r u}

/-- First `k+1` rectangles on the diagonal of level `m`. -/
def cover (m k : ℕ) : Set Ω := {u | ∃ i ≤ k, u ∈ rect l r d i (m - i)}

/-- Every rectangle on the diagonal guarantees the inclusive spanning threshold. -/
theorem cover_subset {m : ℕ} (hd : 0 ≤ d) :
    cover l r d m m ⊆ {u | step d m ≤ l u + r u} := by
  rintro u ⟨i, hi, hl, hr⟩
  change step d m ≤ l u + r u
  simpa only [step_add hd, Nat.add_sub_of_le hi] using add_le_add hl hr

/-- The diagonal one step below the spanning threshold covers all hits,
including infinite reaches. -/
theorem subset_cover {m : ℕ} (hd : 0 ≤ d) :
    {u | step d (m + 1) ≤ l u + r u} ⊆ cover l r d m m := by
  intro u hu
  let I := (range (m + 1)).filter (fun i => step d i ≤ l u)
  have h0 : 0 ∈ I := by simp [I, step]
  let i := I.max' ⟨0, h0⟩
  obtain ⟨him, hl⟩ := mem_filter.mp (I.max'_mem ⟨0, h0⟩)
  have hi : i ≤ m := Nat.le_of_lt_succ (mem_range.mp him)
  refine ⟨i, hi, hl, ?_⟩
  rcases eq_or_lt_of_le hi with he | hlt
  · simp [he, step]
  · have hn : ¬ step d (i + 1) ≤ l u := fun hh => Nat.not_succ_le_self i
      (I.le_max' (i + 1) (mem_filter.mpr ⟨mem_range.mpr (by omega), hh⟩))
    by_contra! hr
    have hsum := ENNReal.add_lt_add (lt_of_not_ge hn) hr
    rw [step_add hd, show i + 1 + (m - i) = m + 1 by omega] at hsum
    exact hsum.not_ge hu

private theorem cover_succ_eq (m k : ℕ) : cover l r d m (k + 1) =
    cover l r d m k ∪ rect l r d (k + 1) (m - (k + 1)) := by
  ext u
  constructor
  · rintro ⟨i, hi, hr⟩; rcases Nat.lt_or_eq_of_le hi with h | rfl
    · exact Or.inl ⟨i, by omega, hr⟩
    · exact Or.inr hr
  · rintro (⟨i, hi, hr⟩ | hr)
    · exact ⟨i, by omega, hr⟩
    · exact ⟨k + 1, le_rfl, hr⟩

private theorem cover_inter (m k : ℕ) (hd : 0 ≤ d) :
    cover l r d m k ∩ rect l r d (k + 1) (m - (k + 1)) = rect l r d (k + 1) (m - k) := by
  ext u
  constructor
  · rintro ⟨⟨i, hi, _, hr⟩, hl, _⟩
    exact ⟨hl, (step_mono hd (Nat.sub_le_sub_left hi m)).trans hr⟩
  · rintro ⟨hl, hr⟩
    exact ⟨⟨k, le_rfl, (step_mono hd k.le_succ).trans hl, hr⟩, hl,
      (step_mono hd (Nat.sub_le_sub_left k.le_succ m)).trans hr⟩

/-- If the mass of a rectangle depends only on the sum of its lower coordinates, the mass
of the spanning mesh is the difference of two adjacent rectangle masses with their counts. -/
theorem cover_mass [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hd : 0 ≤ d)
    (hl : Measurable l) (hr : Measurable r) (p : ℕ → ℝ)
    (hrect : ∀ i j, μ.real (rect l r d i j) = p (i + j)) (m : ℕ) :
    μ.real (cover l r d m m) = (m + 1 : ℝ) * p m - m * p (m + 1) := by
  suffices h : ∀ k ≤ m, μ.real (cover l r d m k) = (k + 1 : ℝ) * p m - k * p (m + 1) from h m le_rfl
  intro k hk
  induction k with
  | zero =>
    have he : cover l r d m 0 = rect l r d 0 m := by ext u; simp [cover]
    simp [he, hrect]
  | succ k ih =>
    have hmeas : MeasurableSet (rect l r d (k + 1) (m - (k + 1))) :=
      (measurableSet_le measurable_const hl).inter (measurableSet_le measurable_const hr)
    have h := measureReal_union_add_inter (μ := μ) (s := cover l r d m k) hmeas
    rw [← cover_succ_eq, cover_inter l r d m k hd, hrect, hrect, ih (by omega),
      show k + 1 + (m - k) = m + 1 by omega, show k + 1 + (m - (k + 1)) = m by omega] at h
    push_cast
    linarith

end Domains.Biology.PopulationGenetics.Coalescent.DetectableIBD.Grid
