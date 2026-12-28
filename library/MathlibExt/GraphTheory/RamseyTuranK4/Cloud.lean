/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.RamseyTuranK4.Surface
import MathlibExt.GraphTheory.RamseyTuranK4.Cap
import MathlibExt.GraphTheory.RamseyTuranK4.Cells
import MathlibExt.GraphTheory.RamseyTuranK4.Sampling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Discrete spherical point sets

A single list of points approximates all near-hemispherical caps from below while bounding
all small-diameter subsets from above. Repeated points are counted with their multiplicities.
-/

open Metric MeasureTheory Finset Set

namespace MathlibExt.GraphTheory.RamseyTuranK4

open Classical in
/-- **Spherical samples for the two-class construction.** Let $h>0$, $4/h\le\mu\le1/4$, and
$M=(2h^2+1)^h\le N$. There are $N$ unit vectors, counted with multiplicity, such that every
open cap of radius $\sqrt2-\mu$ contains at least $(1/2-4\mu\sqrt h)N-M$ of them, and every
sublist with pairwise distances at most $2-\mu$ has size at most $2N\exp(-\mu h/4)$. -/
public theorem exists_spherical_sample {h N : ℕ} (hh : 0 < h) {μ : ℝ} (hlo : 4 / h ≤ μ)
    (hhi : μ ≤ 1 / 4) (hN : (2 * h ^ 2 + 1) ^ h ≤ N) :
    ∃ p : Fin N → sphere (0 : EuclideanSpace ℝ (Fin h)) 1,
      (∀ u : sphere (0 : EuclideanSpace ℝ (Fin h)) 1,
        (1 / 2 - 4 * μ * √h) * N - (↑((2 * h ^ 2 + 1) ^ h : ℕ) : ℝ) ≤
        #{j | dist u (p j) < √2 - μ}) ∧
      ∀ I : Finset (Fin N), (∀ i ∈ I, ∀ j ∈ I, dist (p i) (p j) ≤ 2 - μ) →
        (#I : ℝ) ≤ 2 * N * Real.exp (-μ * h / 4) := by
  let M := (2 * h ^ 2 + 1) ^ h
  let ν := (volume : Measure (EuclideanSpace ℝ (Fin h))).toSphere
  let A := ν.real Set.univ
  have hA : 0 < A := by
    dsimp only [A, ν]
    rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]
    apply mul_pos (Nat.cast_pos.mpr hh)
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hh' : (0 : ℝ) < h := Nat.cast_pos.mpr hh
  have hμ : 0 < μ := (div_pos (by norm_num : (0 : ℝ) < 4) hh').trans_le hlo
  have hfour : 4 * (1 / (h : ℝ)) ≤ μ := by simpa only [mul_one_div] using hlo
  have hmesh : 1 / (h : ℝ) < μ := (div_lt_div_of_pos_right (by norm_num) hh').trans_le hlo
  obtain ⟨q, center, hq, hclose⟩ := exists_sphere_labels hh
  obtain ⟨f, hf⟩ := exists_label_sample ν hA q hq hN
  refine ⟨center ∘ f, ?_, ?_⟩
  · intro u
    let J := (Finset.univ : Finset (Fin M)).filter fun i ↦ dist u (center i) < √2 - μ
    have hsub : closedBall u (√2 - 2 * μ) ⊆ q ⁻¹' (J : Set _) := by
      intro x hx
      change q x ∈ J
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have hd := dist_triangle u x (center (q x))
      have hx' : dist u x ≤ √2 - 2 * μ := (dist_comm x u) ▸ hx
      linarith only [hd, hx', hclose x, hmesh]
    have hc := cap_area_lower hh u (b := 2 * μ) (by positivity) (by linarith)
    have hrel : 1 / 2 - 4 * μ * √h ≤ ν.real (q ⁻¹' (J : Set _)) / A := by
      apply (le_div_iff₀ hA).mpr
      apply le_trans _ (measureReal_mono (μ := ν) hsub (measure_ne_top _ _))
      change _ * A ≤ ν.real _ at hc
      linarith only [hc]
    have hj := (hf J).1
    have hcount : Finset.univ.filter (fun j ↦ f j ∈ J) =
        Finset.univ.filter (fun j ↦ dist u ((center ∘ f) j) < √2 - μ) := by ext; simp [J]
    rw [hcount] at hj
    change _ * (_ / A) - _ ≤ _ at hj
    linarith only [mul_le_mul_of_nonneg_left hrel (Nat.cast_nonneg (α := ℝ) N), hj]
  · intro I hd
    let J := I.image f
    let D := q ⁻¹' (J : Set _)
    have hD : MeasurableSet D := hq J.measurableSet
    have hdiam : ∀ x ∈ D, ∀ y ∈ D, dist x y ≤ 2 - μ / 2 := by
      intro x hx y hy
      obtain ⟨i, hi, hix⟩ := mem_image.mp hx
      obtain ⟨j, hj, hjy⟩ := mem_image.mp hy
      have hij := hd i hi j hj
      change dist (center (f i)) (center (f j)) ≤ _ at hij
      rw [hix, hjy] at hij
      have h₁ := dist_triangle x (center (q x)) y
      have h₂ := dist_triangle (center (q x)) (center (q y)) y
      rw [dist_comm (center (q y)) y] at h₂
      linarith only [h₁, h₂, hij, hclose x, hclose y, hfour]
    have hc := area_le_of_diameter hD (a := μ / 2) (by linarith) hdiam
    have he : -(μ / 2) * h / 2 = -μ * h / 4 := by ring
    rw [he] at hc
    have hrel : ν.real D / A ≤ Real.exp (-μ * h / 4) := (div_le_iff₀ hA).mpr hc
    have hsub : I ⊆ Finset.univ.filter (fun j ↦ f j ∈ J) := fun j hj ↦
      mem_filter.mpr ⟨mem_univ _, Finset.mem_image_of_mem _ hj⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans <| (hf J).2.trans <|
      mul_le_mul_of_nonneg_left hrel (by positivity)

end MathlibExt.GraphTheory.RamseyTuranK4
