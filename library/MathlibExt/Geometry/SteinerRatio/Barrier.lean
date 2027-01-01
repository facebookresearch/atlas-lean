/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SteinerRatio.Moves
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The two-ray barrier

For nonnegative ray parameters an alternating walk either reaches the segment
joining the two ray points or ends at an outside terminal in the closed triangle.
A contact on a step is available at full price. Reaching the terminal inside
the triangle allows the discounted price.
The proof uses no nearest-point hypothesis.
-/

@[expose] public section

namespace MathlibExt.Geometry.SteinerRatio

/-- A finite walk to an outside terminal, alternating positive steps along d and e.
Every point of each step is an available full-price attachment. -/
inductive Alternating (outside : Bool → Plane → Prop) : Plane → Plane → Plane → Prop
  | terminal {x d e} (h : outside false x) : Alternating outside x d e
  | step {x d e} {t : ℝ} (ht : 0 < t)
      (hs : ∀ s : ℝ, 0 ≤ s → s ≤ t → outside true (x + s • d))
      (next : Alternating outside (x + t • d) e d) : Alternating outside x d e

private theorem segment_price {x u v : Plane} {r i j : ℝ}
    (hu : 250 * ‖x - u‖ ≤ r) (hv : 250 * ‖x - v‖ ≤ r)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (h : i + j = 1) :
    250 * ‖x - (i • u + j • v)‖ ≤ r := by
  have eq : x - (i • u + j • v) = i • (x - u) + j • (x - v) := by
    rw [show j = 1 - i by linarith]
    module
  rw [eq]
  have hn := norm_add_le (i • (x - u)) (j • (x - v))
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hi, Real.norm_of_nonneg hj] at hn
  linarith only [hn, mul_le_mul_of_nonneg_left hu hi, mul_le_mul_of_nonneg_left hv hj,
    congrArg (fun s => s * r) h]

private theorem triangle_price {x u v : Plane} {r i j : ℝ}
    (hx : 206 * ‖x‖ ≤ r) (hu : 250 * ‖x - u‖ ≤ r) (hv : 250 * ‖x - v‖ ≤ r)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (h : i + j ≤ 1) :
    206 * ‖x - (i • u + j • v)‖ ≤ r := by
  have hc : 0 ≤ 1 - (i + j) := sub_nonneg.mpr h
  have eq : x - (i • u + j • v) =
      i • (x - u) + j • (x - v) + (1 - (i + j)) • x := by module
  rw [eq]
  have hn := norm_add_le (i • (x - u)) (j • (x - v))
  have hk := norm_add_le (i • (x - u) + j • (x - v)) ((1 - (i + j)) • x)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hi, Real.norm_of_nonneg hj] at hn
  rw [norm_smul, Real.norm_of_nonneg hc] at hk
  have hu' : 206 * ‖x - u‖ ≤ r := by linarith [norm_nonneg (x - u)]
  have hv' : 206 * ‖x - v‖ ≤ r := by linarith [norm_nonneg (x - v)]
  linarith only [hn, hk, mul_le_mul_of_nonneg_left hx hc, mul_le_mul_of_nonneg_left hu' hi,
    mul_le_mul_of_nonneg_left hv' hj]

private theorem walk_price {outside : Bool → Plane → Prop} {p d e : Plane}
    (walk : Alternating outside p d e) {x o : Plane} {a b i j r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hi : 0 ≤ i) (hj : 0 ≤ j) (hij : i + j ≤ 1)
    (hp : p = o + (i • (a • d) + j • (b • e)))
    (hx : 206 * ‖x - o‖ ≤ r) (hd : 250 * ‖x - o - a • d‖ ≤ r)
    (he : 250 * ‖x - o - b • e‖ ≤ r) :
    ∃ (hit : Bool) (q : Plane), outside hit q ∧
      (if hit then 250 else 206 : ℝ) * ‖x - q‖ ≤ r := by
  induction walk generalizing a b i j with
  | @terminal p d e ht =>
    refine ⟨false, p, ht, ?_⟩
    rw [hp, ← sub_sub]
    exact triangle_price hx hd he hi hj hij
  | @step p d e t ht hs _ ih =>
    by_cases h : (1 - j - i) * a ≤ t
    · refine ⟨true, _, hs _ (mul_nonneg (by linarith) ha.le) h, ?_⟩
      have eq : p + ((1 - j - i) * a) • d =
          o + ((1 - j) • (a • d) + j • (b • e)) := by
        rw [hp]
        module
      rw [eq, ← sub_sub]
      exact segment_price hd he (by linarith) hj (by ring)
    · refine ih hb ha hj (add_nonneg hi (div_nonneg ht.le ha.le)) ?_ ?_ he hd
      · have := (div_lt_iff₀ ha).mpr (lt_of_not_ge h)
        linarith
      · rw [hp, add_smul, smul_smul (t / a), div_mul_cancel₀ _ ha.ne']
        module

/-- If the parent is available at full price and each side has a finite alternating
walk, every anchor has an outside attachment at the specified barrier price for
any two nonnegative parameters. -/
theorem offers_of_walks (f : Frame) {o : Plane} {outside : Bool → Plane → Prop}
    (ho : outside true o) (walks : ∀ side : Bool,
      Alternating outside o (f.atInt (dirs side).1) (f.atInt (dirs side).2)) :
    Offers f o outside := by
  intro x side a b ha hb
  rcases ha.eq_or_lt with rfl | ha
  · refine ⟨true, o, ho, ?_⟩
    simp [charge]
  rcases hb.eq_or_lt with rfl | hb
  · refine ⟨true, o, ho, ?_⟩
    simp [charge]
  exact walk_price (walks side) ha hb (i := 0) (j := 0) le_rfl le_rfl (by norm_num)
    (by simp) (le_max_left ..) ((le_max_left ..).trans (le_max_right ..))
    ((le_max_right ..).trans (le_max_right ..))

end MathlibExt.Geometry.SteinerRatio
