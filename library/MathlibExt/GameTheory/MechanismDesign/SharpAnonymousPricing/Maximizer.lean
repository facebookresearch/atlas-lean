/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.CaseSplit
public import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.ChopSingleShape

@[expose] public section

/-! # Maximizer-level facts for the restricted box `cᵢ ≤ rᵢ(aᵢ)` (U1) and the tail slope (U2)

Restricting the compact parameter box to `rᵢ(0) ≤ cᵢ ≤ rᵢ(aᵢ)`, `0 ≤ dᵢ ≤ cᵢ` keeps the base point
(`cᵢ = rᵢ(0)`, `dᵢ = 0`) and is closed. Every family curve is then Lemma-2-shaped
(`lemma2Shape_raiseChop`, single-curve lane), and the named facts used to chop a family curve hold
(`hull_facts`). At a saturated cap `c = r(a)`, the raised and chopped curve `g` equals `r(a) - d`
on `[0, a]` when `d ≤ c` (`raiseChop_saturated`). If `d < c`, then `g(0) > 0` and
`g(a) - g(0) ≤ a(1 + b)` for each `b ≥ 0` (`saturated_pos_and_endpoint_diff_le`); if `d = c`, the
curve vanishes throughout `[0, 1]` (`raiseChop_null`). More generally, for `r(0) ≤ c ≤ r(a)` and
`d ≤ c`, its endpoint values are `c - d` and `r(a) - d` (`raiseChop_values`). Thus any increment
`Δ ≤ g(a) - g(0)` satisfies the upper-cap bound `c + Δ ≤ r(a)`
(`add_le_peak_of_le_endpoint_diff`).

U2 (the tail slope exceeds `1`: a seller affine on `[0, Q]` with slope `m` has every chord slope
from `0` at most `m`, so the chord form of Lemma 6 or `g(0) = 0` gives `m > 1`) is proved inside
the public `JQCompact.sellers_of_isLexMax`; the former scalar copies had no other caller. -/

open MeasureTheory Set Filter Topology
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

namespace MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing

variable {r : ℝ → ℝ} {a c d : ℝ}

/-- Given `Lemma2Shape r a` and `r 0 ≤ c ≤ r a`, `interceptHull r c 0 = c`, `interceptHull r c a
= r a`, and `interceptHull r c` is nondecreasing on `[0, a]`. -/
theorem hull_facts (h : Lemma2Shape r a) (hc0 : r 0 ≤ c) (hca : c ≤ r a) :
    interceptHull r c 0 = c ∧ interceptHull r c a = r a ∧
      MonotoneOn (interceptHull r c) (Icc 0 a) := by
  have haI : a ∈ Icc (0 : ℝ) 1 := ⟨h.pos.le, h.lt_one.le⟩
  have hcv : ConcaveOn ℝ (Icc 0 1) (interceptHull r c) := concaveOn_interceptHull h.cont
  have hmaj : ((0 : ℝ), r a) ∈ interceptMajorants r c :=
    ⟨hca, fun x hx => by simp only [zero_mul, zero_add]; exact h.le_peak hx⟩
  have hle : ∀ x ∈ Icc (0 : ℝ) 1, interceptHull r c x ≤ r a := fun x hx => by
    have := interceptHull_le_line hx hmaj; simpa using this
  have ha : interceptHull r c a = r a :=
    le_antisymm (hle a haI) (le_interceptHull h.cont haI)
  have h0 : interceptHull r c 0 = c := by
    rcases eq_or_lt_of_le hc0 with he | hs
    · -- `c = r 0`: approximate above via `abs_interceptHull_sub_le` and `interceptHull_le_add`
      refine le_antisymm ?_ (le_interceptHull_zero h.cont)
      by_contra hlt
      push Not at hlt
      set e := (interceptHull r c 0 - c) / 3
      have he0 : 0 < e := by simp only [e]; linarith
      have hab := abs_interceptHull_sub_le h.cont (c := c) (c' := c + e)
        (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
      have hdiff : |c - (c + e)| = e := by
        rw [show c - (c + e) = -e by ring, abs_neg, abs_of_pos he0]
      rw [hdiff] at hab
      have hz := interceptHull_zero h.cont (c := c + e) (by rw [← he]; linarith)
      have := (le_abs_self _).trans hab
      rw [hz] at this
      simp only [e] at this
      linarith
    · exact interceptHull_zero h.cont hs
  refine ⟨h0, ha, fun x hx y hy hxy => ?_⟩
  have hI : ∀ {x}, x ∈ Icc (0 : ℝ) a → x ∈ Icc (0 : ℝ) 1 := fun hx => ⟨hx.1, hx.2.trans h.lt_one.le⟩
  have hmin := hcv.ge_on_segment (hI hx) haI
    (by rw [segment_eq_Icc (hxy.trans hy.2)]; exact ⟨hxy, hy.2⟩)
  rw [ha] at hmin
  exact (le_min le_rfl (hle x (hI hx))).trans hmin

/-- Given `Lemma2Shape r a`, `d ≤ r a`, and `q ∈ [0, a]`, `hullChop r a (r a) d q = r a - d`. -/
theorem raiseChop_saturated (h : Lemma2Shape r a) (hd : d ≤ r a) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) a) :
    hullChop r a (r a) d q = r a - d := by
  have h1a : 0 < 1 - a := by linarith [h.lt_one]
  obtain ⟨h0, ha, hmono⟩ := hull_facts h (h.mono ⟨le_rfl, h.pos.le⟩ ⟨h.pos.le, le_rfl⟩ h.pos.le)
    le_rfl
  have hflat : interceptHull r (r a) q = r a :=
    le_antisymm ((hmono hq ⟨h.pos.le, le_rfl⟩ hq.2).trans ha.le)
      (h0.symm.le.trans (hmono ⟨le_rfl, h.pos.le⟩ hq hq.1))
  rw [hullChop_apply, min_eq_left hq.2, hflat, ha]
  refine min_eq_left ?_
  have ht : 1 ≤ (1 - q) / (1 - a) := by rw [le_div_iff₀ h1a]; linarith [hq.2]
  rw [mul_div_assoc]
  nlinarith

/-- Given `Lemma2Shape r a`, `d < r a`, and `b ≥ 0`, `0 < hullChop r a (r a) d 0` and
`hullChop r a (r a) d a - hullChop r a (r a) d 0 ≤ a * (1 + b)`. -/
theorem saturated_pos_and_endpoint_diff_le (h : Lemma2Shape r a) (hdc : d < r a) {b : ℝ}
    (hb : 0 ≤ b) :
    0 < hullChop r a (r a) d 0 ∧
      hullChop r a (r a) d a - hullChop r a (r a) d 0 ≤ a * (1 + b) := by
  rw [raiseChop_saturated h hdc.le ⟨le_rfl, h.pos.le⟩,
    raiseChop_saturated h hdc.le ⟨h.pos.le, le_rfl⟩]
  exact ⟨by linarith, by rw [sub_self]; exact mul_nonneg h.pos.le (by linarith)⟩

/-- Given `Lemma2Shape r a` and `q ∈ [0, 1]`, `hullChop r a (r a) (r a) q = 0`. -/
theorem raiseChop_null (h : Lemma2Shape r a) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    hullChop r a (r a) (r a) q = 0 := by
  have h1a : 0 < 1 - a := by linarith [h.lt_one]
  rcases le_total q a with hqa | hqa
  · rw [raiseChop_saturated h le_rfl ⟨hq.1, hqa⟩, sub_self]
  · obtain ⟨-, ha, -⟩ := hull_facts h (h.mono ⟨le_rfl, h.pos.le⟩ ⟨h.pos.le, le_rfl⟩ h.pos.le)
      le_rfl
    rw [hullChop_apply, min_eq_right hqa, ha, sub_self]
    simp

/-- Given `Lemma2Shape r a`, `r 0 ≤ c ≤ r a`, and `d ≤ c`, `hullChop r a c d 0 = c - d` and
`hullChop r a c d a = r a - d`. -/
theorem raiseChop_values (h : Lemma2Shape r a) (hc0 : r 0 ≤ c) (hca : c ≤ r a) (hdc : d ≤ c) :
    hullChop r a c d 0 = c - d ∧ hullChop r a c d a = r a - d := by
  have h1a : 0 < 1 - a := by linarith [h.lt_one]
  obtain ⟨h0, ha, hmono⟩ := hull_facts h hc0 hca
  have hval : ∀ q ∈ Icc (0 : ℝ) a, hullChop r a c d q = interceptHull r c q - d := by
    intro q hq
    rw [hullChop_apply, min_eq_left hq.2]
    refine min_eq_left ?_
    have ht : 1 ≤ (1 - q) / (1 - a) := by rw [le_div_iff₀ h1a]; linarith [hq.2]
    have hqa := hmono hq ⟨h.pos.le, le_rfl⟩ hq.2
    rw [mul_div_assoc]
    nlinarith
  rw [hval 0 ⟨le_rfl, h.pos.le⟩, hval a ⟨h.pos.le, le_rfl⟩, h0, ha]
  exact ⟨rfl, rfl⟩

/-- Given `Lemma2Shape r a`, `r 0 ≤ c ≤ r a`, `d ≤ c`, and `Δ ≤ hullChop r a c d a - hullChop
r a c d 0`, we have `c + Δ ≤ r a`. -/
theorem add_le_peak_of_le_endpoint_diff (h : Lemma2Shape r a) (hc0 : r 0 ≤ c) (hca : c ≤ r a)
    (hdc : d ≤ c)
    {Δ : ℝ} (hΔ : Δ ≤ hullChop r a c d a - hullChop r a c d 0) : c + Δ ≤ r a := by
  obtain ⟨h0, ha⟩ := raiseChop_values h hc0 hca hdc
  rw [h0, ha] at hΔ; linarith

end MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing
