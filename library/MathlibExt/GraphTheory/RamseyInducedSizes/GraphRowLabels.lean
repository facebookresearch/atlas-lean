/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.GraphHalfExposure
public import MathlibExt.GraphTheory.RamseyInducedSizes.AugmentationValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Distinct augmented edge counts at one switching state

Only candidates whose individual reservoir errors are small are retained. The collision bound
is on the original candidate set, so it still bounds coincidences between the retained labels.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

private theorem labels_from_energy {c Z z N T A E : ℝ} (hz : 0 < z) (hZ : 0 < Z)
    (hN : 0 ≤ N) (hT : z / 4 ≤ T) (hcol : T ^ 2 ≤ N * (A + E)) (hcZ : c * Z ≤ 1 / 16)
    (hcost : A + E ≤ Z * z) : c * z ≤ N := by
  have h₁ := pow_le_pow_left₀ (by positivity) hT 2
  have h₂ := (h₁.trans hcol).trans (mul_le_mul_of_nonneg_left hcost hN)
  have h₃ := mul_le_mul_of_nonneg_right hcZ (sq_nonneg z)
  apply le_of_mul_le_mul_right (a := Z*z) _ (mul_pos hZ hz)
  linarith only [h₂,h₃]

/-- If `Y` has size at most `2 √m` and at least `√m/4` candidates survive, the permitted
ordered collision count at an index gives at least `β √m` distinct actual augmented edge counts. -/
public theorem graph_row_labels {n k m : ℕ} {δ g : ℝ} (c : InnerConstants k δ g) (hk : 0 < k)
    (hm : 0 < m) (F : InnerFrame n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Finset (Fin n)) (hD : D ⊆ F.U) {i : ℕ} (hi : i ≤ F.s) {T : Finset (Finset (Fin n))}
    (hT : T ⊆ F.Y) (hsize : Real.sqrt m / 4 ≤ T.card) (hY : (F.Y.card : ℝ) ≤ 2 * Real.sqrt m)
    (hcol : ((offCollisions F.Y (F.label G D i)).card : ℝ) ≤
      c.H * (10 / Real.sqrt (c.v * m / (8 * k)) * (F.Y.card : ℝ) ^ 2)) :
    c.β * Real.sqrt m ≤ (T.image fun x => edgesIn G (F.base D i ∪ x)).card := by
  classical
  let f x := edgesIn G (F.base D i ∪ x)
  have hc : offCollisions F.Y f = offCollisions F.Y (F.label G D i) := by
    apply filter_congr
    intro p hp
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp hp
    have he₁ := F.augmented_eq G hD hi hx
    have he₂ := F.augmented_eq G hD hi hy
    change (f p.1 : ℤ) = _ at he₁
    change (f p.2 : ℤ) = _ at he₂
    omega
  have he := support_from_collisions f hT
  rw [hc] at he
  have hE : (T.card : ℝ)^2 ≤ ((T.image f).card : ℝ) *
      ((F.Y.card : ℝ) + (offCollisions F.Y (F.label G D i)).card) := by exact_mod_cast he
  let z := Real.sqrt m
  let a := Real.sqrt (c.v / (8*k))
  obtain ⟨_,_,_,_,hH,hv,_,_,hβ⟩ := c.positive
  have hz : 0 < z := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have ha : 0 < a := by dsimp only [a]; positivity
  have hden : Real.sqrt (c.v * m / (8*k)) = a*z := by
    rw [show c.v*m / (8*(k : ℝ)) = c.v / (8*k) * m by ring, Real.sqrt_mul (by positivity)]
  rw [hden] at hcol
  apply labels_from_energy hz (show 0 < 2 + 40*c.H/a by positivity)
    (Nat.cast_nonneg _) hsize hE c.labels
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hY 2
  change (F.Y.card : ℝ)^2 ≤ (2*z)^2 at hsq
  have hc' := mul_le_mul_of_nonneg_left hsq (div_pos (by norm_num : (0:ℝ)<10) (mul_pos ha hz)).le
  have hc'' := hcol.trans (mul_le_mul_of_nonneg_left hc' hH.le)
  have heq : c.H * (10/(a*z)*(2*z)^2) = (40*c.H/a)*z := by field_simp; ring
  rw [heq] at hc''
  linarith only [hY, hc'']

end MathlibExt.GraphTheory.RamseyInducedSizes
