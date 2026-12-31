/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.EarthScience.HadleyStreamfunctionEdges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# First poleward zeros in both hemispheres

The wind is independent of pressure and has opposite signs in the two cells.
The first zeros are 1/2 and −3/4 radians. Both 1 and −1 are later zeros.
-/

open EarthScience Real Set

example :
    ∃ (v : ℝ → ℝ → ℝ) (Ψ : ℝ → ℝ),
      HadleyStreamfunctionEdges 3 2 49000 v Ψ (1 / 4) (-(1 / 4)) (1 / 2) (-(3 / 4)) (5 / 4) ∧
      Ψ 1 = 0 ∧ Ψ (-1) = 0 := by
  let w : ℝ → ℝ := fun φ =>
    if 1 / 4 ≤ φ ∧ φ < 1 / 2 then 1 else if -(3 / 4) < φ ∧ φ ≤ -(1 / 4) then -1 else 0
  let Ψ : ℝ → ℝ := fun φ => 3000 * π * cos φ * w φ
  have hscale : 0 < 3000 * π := mul_pos (by norm_num) Real.pi_pos
  have nonzero (φ : ℝ) (hφ : φ ∈ Ioo (-(π / 2)) (π / 2)) (hw : w φ ≠ 0) : Ψ φ ≠ 0 :=
    mul_ne_zero (mul_pos hscale (Real.cos_pos_of_mem_Ioo hφ)).ne' hw
  refine ⟨fun φ _ => w φ, Ψ, ?_, by norm_num [Ψ, w], by norm_num [Ψ, w]⟩
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, by norm_num, by norm_num,
    ?_, ?_, by norm_num⟩
  · intro φ _
    refine ⟨intervalIntegrable_const, ?_⟩
    simp only [Ψ, intervalIntegral.integral_const, smul_eq_mul]
    ring
  · refine ⟨⟨⟨by norm_num, by linarith [Real.two_le_pi]⟩, by norm_num [Ψ, w]⟩, ?_⟩
    rintro φ ⟨⟨hφ, _⟩, hz⟩
    apply le_of_not_gt
    intro h
    refine nonzero φ ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩ ?_ hz
    dsimp only [w]
    rw [ite_eq_left (And.intro hφ.le h)]
    exact one_ne_zero
  · refine ⟨⟨⟨by linarith [Real.two_le_pi], by norm_num⟩, by norm_num [Ψ, w]⟩, ?_⟩
    rintro φ ⟨⟨_, hφ⟩, hz⟩
    apply le_of_not_gt
    intro h
    refine nonzero φ ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩ ?_ hz
    have hneg : ¬ (1 / 4 : ℝ) ≤ φ := by linarith
    have hnorth : ¬ (1 / 4 ≤ φ ∧ φ < 1 / 2) := fun hn => hneg hn.1
    dsimp only [w]
    rw [ite_eq_right hnorth, ite_eq_left (And.intro h hφ.le)]
    norm_num

-- Every positive latitude has a closer positive zero in the all-zero profile.
example (n s width : ℝ) :
    ¬ HadleyStreamfunctionEdges 1 1 0 (fun _ _ => 0) (fun _ => 0) 0 0 n s width := by
  rintro ⟨_, _, _, _, _, _, _, hn, _, _⟩
  obtain ⟨⟨hp, hle⟩, _⟩ := hn.1
  have h : n ≤ n / 2 := hn.2 ⟨⟨by linarith, by linarith⟩, rfl⟩
  linarith
