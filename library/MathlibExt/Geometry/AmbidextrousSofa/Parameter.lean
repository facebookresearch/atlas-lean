/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Parameters of a symmetric moving sofa

The matching conditions on the circular and trigonometric arcs reduce to a cubic in the
slope at the join. A one-sided arctangent estimate gives a rational bound on the area formula.
-/

open Real Set

namespace MovingSofa.Romik

/-- The transition angle, half-length, and amplitude satisfying the two arc matching conditions. -/
public structure Parameters where
  /-- First transition angle. -/
  β : ℝ
  /-- Horizontal half-length. -/
  a : ℝ
  /-- Amplitude of the middle support function. -/
  C : ℝ
  β_pos : 0 < β
  β_lt : β < π / 4
  a_pos : 0 < a
  C_pos : 0 < C
  C_lt : C < 4 / 3
  width : a * sin β = 1 / 3
  match_cos : C * cos (β / 2 + π / 8) = a * cos β
  match_sin : C * sin (β / 2 + π / 8) = 2 / 3

private noncomputable def lower (x : ℝ) : ℝ :=
  x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 + x ^ 9 / 9 - x ^ 11 / 11 +
    x ^ 13 / 13 - x ^ 15 / 15

private lemma lower_le {x : ℝ} (hx : 0 ≤ x) : lower x ≤ arctan x := by
  have hd (y : ℝ) : HasDerivAt (fun z ↦ arctan z - lower z) (y ^ 16 / (1 + y ^ 2)) y := by
    have h := hasDerivAt_id' y
    have p (n : ℕ) := (h.pow n).div_const (n : ℝ)
    have d := (((h.sub (p 3)).add (p 5)).sub (p 7)).add (p 9)
    have d' := ((d.sub (p 11)).add (p 13)).sub (p 15)
    convert (hasDerivAt_arctan y).sub d' using 1
    · rfl
    norm_num
    field_simp
    ring
  have h := monotone_of_hasDerivAt_nonneg hd (fun y ↦ by dsimp; positivity) hx
  simpa [lower, sub_nonneg] using h

private lemma slope_angle {t : ℝ} (ht : 0 < t) (hu : t < 1 / 3)
    (he : 4 * t ^ 3 + 3 * t = 1) : arctan t / 2 + π / 8 = arctan (2 * t) := by
  have h : 2 * t * (2 * t) < 1 := by nlinarith
  have k : t * 1 < 1 := by linarith
  have e : arctan (2 * t) + arctan (2 * t) = arctan t + arctan 1 := by
    rw [arctan_add h, arctan_add k]
    congr 1
    rw [div_eq_div_iff (by linarith) (by linarith)]
    linarith
  rw [arctan_one] at e
  linarith

/-- There are matching parameters for which the expression $β + 3a\cos β - 2$ exceeds
$164495521/100000000$. -/
public theorem exists_parameters :
    ∃ p : Parameters, 164495521 / 100000000 < p.β + 3 * p.a * cos p.β - 2 := by
  let l : ℝ := 29803581899 / 10 ^ 11
  let u : ℝ := 298035819 / 10 ^ 9
  obtain ⟨t, ⟨hl, hu⟩, he⟩ := intermediate_value_Icc (show l ≤ u by norm_num [l, u])
    (f := fun x : ℝ ↦ 4 * x ^ 3 + 3 * x) (by fun_prop)
    (show (1 : ℝ) ∈ Icc _ _ from ⟨by norm_num [l], by norm_num [u]⟩)
  have ht : 0 < t := lt_of_lt_of_le (by norm_num [l]) hl
  have ht' : t < 1 / 3 := hu.trans_lt (by norm_num [u])
  let a := √(1 + t ^ 2) / (3 * t)
  let C := √(1 + (2 * t) ^ 2) / (3 * t)
  have hC : C < 4 / 3 := by
    apply (div_lt_iff₀ (by positivity : 0 < 3 * t)).2
    have h : 1 < 12 * t ^ 2 := by dsimp [l] at hl; nlinarith
    nlinarith [sq_sqrt (show 0 ≤ 1 + (2 * t) ^ 2 by positivity)]
  have hc : a * cos (arctan t) = 1 / (3 * t) := by
    rw [cos_arctan]
    dsimp [a]
    field_simp
  have hb : arctan t < π / 4 := arctan_one ▸ arctan_strictMono (show t < 1 by linarith)
  refine ⟨⟨arctan t, a, C, arctan_pos.mpr ht, hb, by unfold a; positivity,
    by unfold C; positivity, hC, ?_, ?_, ?_⟩, ?_⟩
  · rw [sin_arctan]
    dsimp [a]
    field_simp
  · rw [slope_angle ht ht' he, cos_arctan, hc]
    dsimp [C]
    field_simp
  · rw [slope_angle ht ht' he, sin_arctan]
    dsimp [C]
    field_simp
  · change _ < arctan t + 3 * a * cos (arctan t) - 2
    rw [mul_assoc, hc]
    have h₁ := (lower_le (show 0 ≤ l by norm_num [l])).trans (arctan_mono hl)
    have h₂ := one_div_le_one_div_of_le ht hu
    have h₃ : 164495521 / 100000000 < lower l + 1 / u - 2 := by norm_num [lower, l, u]
    rw [show 3 * (1 / (3 * t)) = 1 / t by ring]
    exact h₃.trans_le (sub_le_sub (add_le_add h₁ h₂) le_rfl)

end MovingSofa.Romik
