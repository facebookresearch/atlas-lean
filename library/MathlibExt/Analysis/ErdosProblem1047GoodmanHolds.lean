/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1047.lean` (google-deepmind/formal-conjectures, commit
1743add1b050bbae87257794a29f68ad2d7d6df8):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import MathlibExt.Analysis.ErdosProblem1047Defs

import MathlibExt.Analysis.Complex.LemniscateComponentZero
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Goodman's sublevel set has a non-convex component

This module proves `MathlibExt.Analysis.ErdosProblem1047Wanted.goodman_holds`.
-/

@[expose] public section

open Polynomial Set Complex

namespace MathlibExt.Analysis.ErdosProblem1047Wanted

noncomputable section

section Helpers

private def goodmanPolynomial : ℂ[X] := (X ^ 2 + 1) * (X - C 2) ^ 2

private abbrev goodmanLevel : ℝ := (5 : ℝ) ^ ((3 : ℝ) / 2) / 4

private abbrev goodmanLocus : Set ℂ := strictSublevelSet goodmanPolynomial goodmanLevel

private def valueSq (x y : ℝ) : ℝ :=
  (x ^ 2 + (y - 1) ^ 2) * (x ^ 2 + (y + 1) ^ 2) * ((x - 2) ^ 2 + y ^ 2) ^ 2

private lemma level_sq : goodmanLevel ^ 2 = 125 / 16 := by
  rw [div_pow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 5)]
  norm_num

private lemma mem_locus_iff (z : ℂ) : z ∈ goodmanLocus ↔ valueSq z.re z.im < 125 / 16 := by
  have hp : 0 ≤ goodmanLevel := by positivity
  change ‖goodmanPolynomial.eval z‖ < goodmanLevel ↔ _
  rw [← sq_lt_sq₀ (norm_nonneg _) hp, level_sq, Complex.sq_norm]
  simp only [goodmanPolynomial, eval_mul, eval_pow, eval_add, eval_X, eval_one,
    eval_sub, eval_C, map_mul, map_pow]
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.re_ofNat, Complex.im_ofNat, pow_two]
  unfold valueSq
  ring_nf

private lemma avoids_vertical {z : ℂ} (hz : z ∈ goodmanLocus) : z.re ≠ 1 / 2 := by
  intro he
  have h := (mem_locus_iff z).mp hz
  rw [he] at h
  have hid : valueSq (1 / 2) z.im - 125 / 16 =
      (z.im ^ 2 - 1 / 4) ^ 2 * (z.im ^ 4 + 7 / 2 * z.im ^ 2 + 25 / 16) := by
    unfold valueSq
    ring
  have hnon : 0 ≤ (z.im ^ 2 - 1 / 4) ^ 2 *
      (z.im ^ 4 + 7 / 2 * z.im ^ 2 + 25 / 16) := by positivity
  linarith

private lemma avoids_left_axis {z : ℂ} (hz : z ∈ goodmanLocus) (hx : z.re < 1 / 2) :
    z.im ≠ 0 := by
  intro he
  have h := (mem_locus_iff z).mp hz
  rw [he] at h
  let t : ℝ := 1 / 2 - z.re
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hid : valueSq z.re 0 - 125 / 16 =
      t ^ 8 + 4 * t ^ 7 + 5 * t ^ 6 + 5 * t ^ 5 + 95 / 8 * t ^ 4 +
        51 / 4 * t ^ 3 + 81 / 16 * t ^ 2 + 135 / 16 * t + 25 / 256 := by
    dsimp [t, valueSq]
    ring
  have hnon : 0 ≤ t ^ 8 + 4 * t ^ 7 + 5 * t ^ 6 + 5 * t ^ 5 + 95 / 8 * t ^ 4 +
      51 / 4 * t ^ 3 + 81 / 16 * t ^ 2 + 135 / 16 * t + 25 / 256 := by positivity
  linarith

private lemma re_separated {z w : ℂ} (hz : z ∈ goodmanLocus) (hw : w ∈ goodmanLocus)
    (hl : z.re < 1 / 2) (hr : 1 / 2 < w.re) :
    connectedComponentIn goodmanLocus z ≠ connectedComponentIn goodmanLocus w := by
  intro he
  have hw' : w ∈ connectedComponentIn goodmanLocus z := he ▸ mem_connectedComponentIn hw
  obtain ⟨u, hu, huval⟩ := isPreconnected_connectedComponentIn.intermediate_value
    (mem_connectedComponentIn hz) hw' Complex.continuous_re.continuousOn ⟨hl.le, hr.le⟩
  exact avoids_vertical (connectedComponentIn_subset _ _ hu) huval

private lemma component_left {z w : ℂ} (hz : z ∈ goodmanLocus) (hl : z.re < 1 / 2)
    (hw : w ∈ connectedComponentIn goodmanLocus z) : w.re < 1 / 2 := by
  have hwS := connectedComponentIn_subset _ _ hw
  rcases lt_or_gt_of_ne (avoids_vertical hwS) with h | h
  · exact h
  · exact False.elim (re_separated hz hwS hl h (connectedComponentIn_eq hw))

private lemma im_separated {z w : ℂ} (hz : z ∈ goodmanLocus) (hw : w ∈ goodmanLocus)
    (hl : z.re < 1 / 2) (hu : 0 < z.im) (hd : w.im < 0) :
    connectedComponentIn goodmanLocus z ≠ connectedComponentIn goodmanLocus w := by
  intro he
  have hw' : w ∈ connectedComponentIn goodmanLocus z := he ▸ mem_connectedComponentIn hw
  obtain ⟨u, huT, huval⟩ := isPreconnected_connectedComponentIn.intermediate_value
    hw' (mem_connectedComponentIn hz) Complex.continuous_im.continuousOn ⟨hd.le, hu.le⟩
  exact avoids_left_axis (connectedComponentIn_subset _ _ huT) (component_left hz hl huT) huval

private lemma root_classification {z : ℂ} (hz : goodmanPolynomial.eval z = 0) :
    z = I ∨ z = -I ∨ z = 2 := by
  have hf : z ^ 2 + 1 = (z - I) * (z + I) := by
    calc
      z ^ 2 + 1 = z ^ 2 - I ^ 2 := by rw [I_sq]; ring
      _ = (z - I) * (z + I) := by ring
  simp only [goodmanPolynomial, eval_mul, eval_pow, eval_add, eval_X, eval_one,
    eval_sub, eval_C, hf, mul_eq_zero, pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0),
    sub_eq_zero, add_eq_zero_iff_eq_neg] at hz
  tauto

private lemma roots_mem : (I : ℂ) ∈ goodmanLocus ∧ (-I : ℂ) ∈ goodmanLocus ∧
    (2 : ℂ) ∈ goodmanLocus := by
  norm_num [mem_locus_iff, valueSq]

private lemma component_at_root {T : Set ℂ} (hT : T ∈ componentsIn goodmanLocus) :
    T = connectedComponentIn goodmanLocus I ∨
      T = connectedComponentIn goodmanLocus (-I) ∨
      T = connectedComponentIn goodmanLocus 2 := by
  have hdeg : 0 < goodmanPolynomial.natDegree := by
    have h₁ : (X ^ 2 + 1 : ℂ[X]).Monic := (monic_X.pow 2).add_of_left (by norm_num)
    have hd : (X ^ 2 + 1 : ℂ[X]).natDegree = 2 := by
      simp
    rw [goodmanPolynomial, h₁.natDegree_mul ((monic_X_sub_C 2).pow 2), hd,
      (monic_X_sub_C 2).natDegree_pow, natDegree_X_sub_C]
    norm_num
  obtain ⟨r, hrT, hr⟩ := Polynomial.exists_eval_eq_zero_of_mem_componentsIn hdeg hT
  obtain ⟨z, hz, rfl⟩ := hT
  have he := connectedComponentIn_eq hrT
  rcases root_classification hr with h | h | h
  · exact Or.inl (h ▸ he)
  · exact Or.inr (Or.inl (h ▸ he))
  · exact Or.inr (Or.inr (h ▸ he))

private lemma right_component {z : ℂ} (hz : z ∈ goodmanLocus) (hr : 1 / 2 < z.re) :
    connectedComponentIn goodmanLocus z = connectedComponentIn goodmanLocus 2 := by
  rcases component_at_root (show connectedComponentIn goodmanLocus z ∈ componentsIn goodmanLocus
    from ⟨z, hz, rfl⟩) with h | h | h
  · exact False.elim (re_separated roots_mem.1 hz (by norm_num) hr h.symm)
  · exact False.elim (re_separated roots_mem.2.1 hz (by norm_num) hr h.symm)
  · exact h

private lemma three_components : (componentsIn goodmanLocus).ncard = 3 := by
  let A := connectedComponentIn goodmanLocus I
  let B := connectedComponentIn goodmanLocus (-I)
  let C := connectedComponentIn goodmanLocus 2
  have hAB : A ≠ B := im_separated roots_mem.1 roots_mem.2.1
    (by norm_num) (by norm_num) (by norm_num)
  have hAC : A ≠ C := re_separated roots_mem.1 roots_mem.2.2 (by norm_num) (by norm_num)
  have hBC : B ≠ C := re_separated roots_mem.2.1 roots_mem.2.2 (by norm_num) (by norm_num)
  have he : componentsIn goodmanLocus = {A, B, C} := by
    ext T
    constructor
    · intro hT
      simpa only [mem_insert_iff, mem_singleton_iff] using component_at_root hT
    · simp only [mem_insert_iff, mem_singleton_iff]
      rintro (rfl | rfl | rfl)
      · exact ⟨I, roots_mem.1, rfl⟩
      · exact ⟨-I, roots_mem.2.1, rfl⟩
      · exact ⟨2, roots_mem.2.2, rfl⟩
  rw [he, ncard_insert_of_notMem (by simp [hAB, hAC]), ncard_pair hBC]

private lemma right_not_convex : ¬ Convex ℝ (connectedComponentIn goodmanLocus 2) := by
  let P : ℂ := ⟨51 / 100, 1 / 2⟩
  let Q : ℂ := ⟨51 / 100, -(1 / 2)⟩
  have hP : P ∈ goodmanLocus := by norm_num [mem_locus_iff, valueSq, P]
  have hQ : Q ∈ goodmanLocus := by norm_num [mem_locus_iff, valueSq, Q]
  have hPT : P ∈ connectedComponentIn goodmanLocus 2 := by
    rw [← right_component hP (by norm_num [P])]
    exact mem_connectedComponentIn hP
  have hQT : Q ∈ connectedComponentIn goodmanLocus 2 := by
    rw [← right_component hQ (by norm_num [Q])]
    exact mem_connectedComponentIn hQ
  intro hc
  have hmid := connectedComponentIn_subset goodmanLocus 2 (hc.midpoint_mem hPT hQT)
  norm_num [mem_locus_iff, midpoint_eq_smul_add, Complex.real_smul, Complex.mul_re,
    Complex.mul_im, valueSq, P, Q] at hmid

end Helpers

end

/-- **Goodman's sublevel set has a non-convex component.**
The strict sublevel set $\{ z \in \mathbb{C} : |(z^2 + 1)(z - 2)^2| < 5^{3/2}/4 \}$ has exactly $3$
connected components, and at least one of them is not convex.

Source: Per Erdős Problems #1047 (erdosproblems.com/1047, https://www.erdosproblems.com/1047,
read 28 November 2026), A. W. Goodman [Go66] proved that one of the three components of
$\{ z : |(z^2 + 1)(z - 2)^2| < 5^{3/2}/4 \}$ is not convex. -/
public theorem goodman_holds : goodman
    := by
  refine ⟨three_components, connectedComponentIn goodmanLocus 2, ?_, right_not_convex⟩
  exact ⟨2, roots_mem.2.2, rfl⟩

end MathlibExt.Analysis.ErdosProblem1047Wanted
