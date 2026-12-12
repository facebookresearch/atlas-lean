/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ContinuousTuranProjection
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.NormNum

open MetaMathlibExt Set MeasureTheory

-- Compute the full cube volume from the avoidance definition (Geneson, Section 5, p. 24).
-- Only this test helper opens the extremal-number and containment definitions.
private theorem opxD_eq_pow_of_lt_sub {d : ℕ} {n : ℝ} (hn : 0 ≤ n) {P : Set (Fin d → ℝ)}
    {p q : Fin d → ℝ} (hp : p ∈ P) (hq : q ∈ P) (i : Fin d) (hgap : n < p i - q i) :
    opxD d n P = n ^ d := by
  let B := Icc (0 : Fin d → ℝ) (fun _ => n)
  let S := univ.pi fun _ : Fin d => Ioo 0 n
  have hB : volume.real B = n ^ d := by
    simpa [B, Measure.real] using
      (Real.volume_Icc_pi_toReal (a := (0 : Fin d → ℝ)) (b := fun _ => n) (fun _ => hn))
  refine le_antisymm ?_ ?_
  · unfold opxD
    apply Real.sSup_le _ (pow_nonneg hn d)
    rintro _ ⟨T, ⟨_, hT, _⟩, rfl⟩
    exact (measureReal_mono hT isCompact_Icc.measure_ne_top).trans_eq hB
  have hS : IsOpen S := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hSB : S ⊆ B := fun x hx =>
    ⟨fun j => (hx j (mem_univ j)).1.le, fun j => (hx j (mem_univ j)).2.le⟩
  have hvol : volume.real S = n ^ d := by
    simpa [S, Measure.real] using
      (Real.volume_pi_Ioo_toReal (a := fun _ : Fin d => 0) (b := fun _ => n) (fun _ => hn))
  rw [← hvol]
  apply volumeReal_le_opxD hS hSB
  unfold ContainsPatternD
  rintro ⟨f, hf, hmem⟩
  have hpq : q i < p i := sub_pos.mp (hn.trans_lt hgap)
  have hlo : 0 ≤ f i (q i) := (hSB (hmem q hq)).1 i
  have hhi : f i (p i) ≤ n := (hSB (hmem p hp)).2 i
  exact hgap.not_ge ((hf i p hp q hq hpq).trans ((sub_le_self _ hlo).trans hhi))

-- An empty pattern and its projection have no avoiding competitors.
example : 2 * opxD 1 2 (Fin.init '' (∅ : Set (Fin 2 → ℝ))) ≤ opxD 2 2 ∅ := by
  simp only [image_empty, opxD_empty, mul_zero, le_rfl]

-- The gap from (0, 0) to (3, 3) is wider than either side-length-two cube.
-- Compute both extremal values without using the projection inequality.
example :
    let p : Fin 2 → ℝ := fun _ => 3
    let q : Fin 2 → ℝ := fun _ => 0
    let P : Set (Fin 2 → ℝ) := {p, q}
    opxD 1 2 (Fin.init '' P) = 2 ∧ opxD 2 2 P = 4 := by
  intro p q P
  have hp : p ∈ P := by simp [P]
  have hq : q ∈ P := by simp [P]
  have hproj : (2 : ℝ) < Fin.init p (0 : Fin 1) - Fin.init q 0 := by
    change (2 : ℝ) < 3 - 0
    norm_num
  have hgap : (2 : ℝ) < p (0 : Fin 2) - q 0 := by
    change (2 : ℝ) < 3 - 0
    norm_num
  have h₁ := opxD_eq_pow_of_lt_sub (by norm_num)
    (mem_image_of_mem Fin.init hp) (mem_image_of_mem Fin.init hq) 0 hproj
  have h₂ := opxD_eq_pow_of_lt_sub (by norm_num) hp hq 0 hgap
  norm_num at h₁ h₂
  exact ⟨h₁, h₂⟩

-- At negative side length the left side is nonpositive, independently of the pattern.
example (P : Set (Fin 2 → ℝ)) : (-2 : ℝ) * opxD 1 (-2) (Fin.init '' P) ≤ opxD 2 (-2) P :=
  (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (opxD_nonneg ..)).trans (opxD_nonneg ..)

-- The cylinder with base length one and last-coordinate length two has area two.
example : volume.real (univ.pi fun i : Fin 2 => Ioo 0 (if i = 0 then (1 : ℝ) else 2)) = 2 := by
  rw [measureReal_def, Real.volume_pi_Ioo_toReal]
  · norm_num [Fin.prod_univ_two]
  · intro i
    by_cases hi : i = 0 <;> norm_num [hi]

example (P : Set (Fin 2 → ℝ)) : 2 * opxD 1 2 (Fin.init '' P) ≤ opxD 2 2 P :=
  mul_opxD_init_le 2 P

-- Projection from one dimension to zero dimensions is also in the public API.
example (P : Set (Fin 1 → ℝ)) : 2 * opxD 0 2 (Fin.init '' P) ≤ opxD 1 2 P :=
  mul_opxD_init_le 2 P

-- The equality applies to the empty pattern at any side length and dimension.
example {d : ℕ} (n : ℝ) :
    opxD (d + 1) n ∅ = n * opxD d n (Fin.init '' (∅ : Set (Fin (d + 1) → ℝ))) :=
  opxD_eq_mul_opxD_init n ⟨0, by simp⟩

-- A negative side length still permits a zero-dimensional projected ambient cube.
example (p : Fin 1 → ℝ) :
    opxD 1 (-2) {p} = (-2 : ℝ) * opxD 0 (-2) (Fin.init '' ({p} : Set (Fin 1 → ℝ))) :=
  opxD_eq_mul_opxD_init (d := 0) (-2) (P := {p}) ⟨p (Fin.last 0), by simp⟩

example {P : Set (Fin 2 → ℝ)} (hP : ∃ z, ∀ p ∈ P, p (Fin.last 1) = z) :
    opxD 2 (-2) P = (-2 : ℝ) * opxD 1 (-2) (Fin.init '' P) :=
  opxD_eq_mul_opxD_init (-2) hP

example (p : Fin 1 → ℝ) : opxD 1 0 {p} = 0 := by
  rw [opxD_eq_mul_opxD_init (d := 0) 0 (P := {p}) ⟨p (Fin.last 0), by simp⟩, zero_mul]

example {P : Set (Fin 2 → ℝ)} (hP : ∃ z, ∀ p ∈ P, p (Fin.last 1) = z) : opxD 2 0 P = 0 := by
  rw [opxD_eq_mul_opxD_init 0 hP, zero_mul]

-- At height seven, the two points have a gap of three in the retained coordinate.
-- The projected extremal number in the length-two interval is two, so the area is four.
example :
    let p := Fin.snoc (fun _ : Fin 1 => (3 : ℝ)) 7
    let q := Fin.snoc (fun _ : Fin 1 => (0 : ℝ)) 7
    opxD 2 2 {p, q} = 4 := by
  intro p q
  have hp : p ∈ ({p, q} : Set (Fin 2 → ℝ)) := by simp
  have hq : q ∈ ({p, q} : Set (Fin 2 → ℝ)) := by simp
  have hP : ∃ z, ∀ x ∈ ({p, q} : Set (Fin 2 → ℝ)), x (Fin.last 1) = z := by
    refine ⟨7, ?_⟩
    intro x hx
    rcases (show x = p ∨ x = q by simpa only [mem_insert_iff, mem_singleton_iff] using hx) with
      rfl | rfl <;> simp only [p, q, Fin.snoc_last]
  have hgap : (2 : ℝ) < Fin.init p (0 : Fin 1) - Fin.init q 0 := by
    simp only [p, q, Fin.init, Fin.snoc_castSucc]
    norm_num
  have h := opxD_eq_pow_of_lt_sub (by norm_num)
    (mem_image_of_mem Fin.init hp) (mem_image_of_mem Fin.init hq) 0 hgap
  rw [opxD_eq_mul_opxD_init 2 hP, h]
  norm_num
