/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.HubAndCitiesSIRSReproductionNumber
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # Tests for the hub-and-cities SIRS threshold and limits -/

open Filter Set
open scoped Topology
open WantedExt.Biology.HubAndCitiesSIRSReproductionNumberWanted

namespace HubAndCitiesSIRSReproductionNumberTests

private noncomputable def twoCities (a : ℝ) : Params :=
  ⟨1, 1, 1, 1, 1, a, 1, 1, 1⟩

private theorem twoCityResult {p a b c : ℝ} (hp : 0 < p)
    (ha : a ∈ Icc 0 1) (hb : 0 < b) (hc : 0 < c) :
    type_of% (reproductionNumber_threshold_and_limits 2 (by decide) {twoCities a with p := p}
      (fun _ => b) (fun _ => c)
      (by norm_num [twoCities]) (by norm_num [twoCities]) (by norm_num [twoCities])
      (by norm_num [twoCities]) (by norm_num [twoCities]) hp ha
      (by norm_num [twoCities]) (by norm_num [twoCities])
      (fun _ _ => hb) (fun _ _ => hc) (fun _ _ _ _ _ => le_rfl) (fun _ _ _ _ _ => le_rfl)
      contDiff_const.contDiffOn contDiff_const.contDiffOn) :=
  reproductionNumber_threshold_and_limits 2 (by decide) {twoCities a with p := p}
    (fun _ => b) (fun _ => c)
    (by norm_num [twoCities]) (by norm_num [twoCities]) (by norm_num [twoCities])
    (by norm_num [twoCities]) (by norm_num [twoCities]) hp ha
    (by norm_num [twoCities]) (by norm_num [twoCities])
    (fun _ _ => hb) (fun _ _ => hc) (fun _ _ _ _ _ => le_rfl) (fun _ _ _ _ _ => le_rfl)
    contDiff_const.contDiffOn contDiff_const.contDiffOn

private lemma constant_small (c : ℝ) :
    Tendsto (fun y : ℝ => y * c) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa only [zero_mul] using h.mul_const c

private lemma two_pos : (0 : ℝ) < 2 := by norm_num

private lemma three_pos : (0 : ℝ) < 3 := by norm_num

private lemma half_mem : (1 / 2 : ℝ) ∈ Icc 0 1 := by norm_num

example :
    field (twoCities (1 / 2)) (fun _ => 1) (fun _ => 2) (dfe 2 (twoCities (1 / 2))) = 0 :=
  (twoCityResult zero_lt_one half_mem zero_lt_one two_pos).1

example : ∃ p > 0, IsLocallyAsymptoticallyStable
    (field {twoCities (1 / 2) with p := p} (fun _ => 1) (fun _ => 2))
    (dfe 2 {twoCities (1 / 2) with p := p}) := by
  have h := (twoCityResult zero_lt_one half_mem zero_lt_one two_pos).2.2.2.1 (constant_small 2)
  have hlimit : isolatedReproductionNumber (twoCities (1 / 2)) (fun _ => 1) < 1 := by
    norm_num [isolatedReproductionNumber, twoCities]
  obtain ⟨p, hp, hpR⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (h.1.eventually (Iio_mem_nhds hlimit))).exists
  exact ⟨p, hp, (twoCityResult hp half_mem zero_lt_one two_pos).2.1 hpR⟩

example : ∃ p > 0, IsUnstable
    (field {twoCities (1 / 2) with p := p} (fun _ => 3) (fun _ => 2))
    (dfe 2 {twoCities (1 / 2) with p := p}) := by
  have h := (twoCityResult zero_lt_one half_mem three_pos two_pos).2.2.2.1 (constant_small 2)
  have hlimit : 1 < isolatedReproductionNumber (twoCities (1 / 2)) (fun _ => 3) := by
    norm_num [isolatedReproductionNumber, twoCities]
  obtain ⟨p, hp, hpR⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (h.1.eventually (Ioi_mem_nhds hlimit))).exists
  exact ⟨p, hp, (twoCityResult hp half_mem three_pos two_pos).2.2.1 hpR⟩

example :
    Tendsto (fun p => reproductionNumber 2 {twoCities (1 / 2) with p := p}
      (fun _ => 1) (fun _ => 2)) atTop (𝓝 (1 / 2)) ∧
    (∀ᶠ p in atTop,
      IsLocallyAsymptoticallyStable
        (field {twoCities (1 / 2) with p := p} (fun _ => 1) (fun _ => 2))
        (dfe 2 {twoCities (1 / 2) with p := p})) := by
  obtain ⟨hlim, hstable, _⟩ :=
    (twoCityResult zero_lt_one half_mem zero_lt_one two_pos).2.2.2.1 (constant_small 2)
  exact ⟨by simpa [isolatedReproductionNumber, twoCities, one_add_one_eq_two] using hlim,
    hstable (by norm_num [isolatedReproductionNumber, twoCities])⟩

example :
    ∀ᶠ p in atTop, IsUnstable
      (field {twoCities (1 / 2) with p := p} (fun _ => 3) (fun _ => 2))
      (dfe 2 {twoCities (1 / 2) with p := p}) := by
  obtain ⟨_, _, hunstable⟩ :=
    (twoCityResult zero_lt_one half_mem three_pos two_pos).2.2.2.1
      (constant_small 2)
  exact hunstable (by norm_num [isolatedReproductionNumber, twoCities])

example :
    Tendsto (fun q => reproductionNumber 2 {twoCities (1 / 2) with φ := q}
      (fun _ => 1) (fun _ => 2)) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have h := (twoCityResult zero_lt_one half_mem zero_lt_one two_pos).2.2.2.2.1
    (constant_small 2)
  simpa [isolatedReproductionNumber, twoCities, one_add_one_eq_two] using h

example :
    Tendsto (fun a => reproductionNumber 2 {twoCities (1 / 2) with α := a}
      (fun _ => 1) (fun _ => 2)) (𝓝[>] 0) (𝓝 2) ∧
    (∀ᶠ a in 𝓝[>] 0, IsUnstable
      (field {twoCities (1 / 2) with α := a} (fun _ => 1) (fun _ => 2))
      (dfe 2 {twoCities (1 / 2) with α := a})) := by
  obtain ⟨h, hu, _⟩ := (twoCityResult zero_lt_one half_mem zero_lt_one two_pos).2.2.2.2.2
  refine ⟨?_, hu (by norm_num [isolatedReproductionNumber, twoCities])
    (by norm_num [twoCities])⟩
  convert h using 1
  · rfl
  · apply congrArg nhds
    norm_num [isolatedReproductionNumber, twoCities, max_def]

example :
    Tendsto (fun ε => reproductionNumber 2 (twoCities (1 / 2)) (fun _ => 1)
      (fun _ => ε * 2)) (𝓝[>] 0) (𝓝 (4 / 9)) ∧
    (4 / 9 : ℝ) ≤ 1 / 2 ∧ (4 / 9 : ℝ) < 1 / 2 := by
  obtain ⟨h, hle, hlt, _⟩ :=
    (twoCityResult zero_lt_one half_mem zero_lt_one two_pos).2.2.2.2.2.2.2
  have hs := hlt (by norm_num [twoCities])
  refine ⟨?_, ?_, ?_⟩
  · convert h using 1
    · rfl
    · apply congrArg nhds
      norm_num [twoCities]
  · convert hle using 1 <;> norm_num [isolatedReproductionNumber, twoCities]
  · convert hs using 1 <;> norm_num [isolatedReproductionNumber, twoCities]

example :
    (fun _ : ℝ => (1 : ℝ)) ((twoCities 0).A / (twoCities 0).μ) * (twoCities 0).A /
        (twoCities 0).μ *
      (1 / ((twoCities 0).μ + (twoCities 0).γ +
        (twoCities 0).α * (twoCities 0).φ * (twoCities 0).γT /
          ((twoCities 0).γT + (twoCities 0).p))) =
      isolatedReproductionNumber (twoCities 0) (fun _ => 1) := by
  have h₀ : (0 : ℝ) ∈ Icc 0 1 := by norm_num
  have h := (twoCityResult zero_lt_one h₀ zero_lt_one two_pos).2.2.2.2.2.2.2.2.2.2
  exact h (by norm_num [twoCities])

end HubAndCitiesSIRSReproductionNumberTests
