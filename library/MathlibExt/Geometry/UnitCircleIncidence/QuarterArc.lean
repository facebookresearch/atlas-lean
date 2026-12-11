/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Quarter arcs of unit circles

The unit circle centred at `c ∈ ℝ × ℝ` splits into four closed quarter arcs, one per closed
quadrant around `c`. Each quarter arc is the graph of a continuous function of the abscissa over an
interval of length one, and quarter arcs of the same quadrant on two distinct unit circles meet in
at most one point: if they met in two points `p ≠ q`, the rhombus `c p d q` would give
`p - c = d - q`, a vector lying in the quadrant and in its opposite.

## Main definitions

* `UnitCircleIncidence.OnUnitCircle c p`: `p` is at Euclidean distance one from `c`.
* `UnitCircleIncidence.InQuarter k c p`: `p` lies on the `k`-th quarter arc of the unit circle
  centred at `c`.

## Main results

* `UnitCircleIncidence.inQuarter_iff`: a quarter arc is the graph of `quarterHeight k c` over
  `quarterInterval k c`.
* `UnitCircleIncidence.inQuarter_inter_subsingleton`: same-quadrant quarter arcs of distinct unit
  circles meet in at most one point.
* `UnitCircleIncidence.add_eq_add_of_onUnitCircle`: two distinct points on two distinct unit
  circles form a rhombus with the two centres.
* `UnitCircleIncidence.card_common_centers_le_two`: at most two unit circles pass through two
  distinct points.
-/

@[expose] public section

namespace MathlibExt.Geometry.UnitCircleIncidence

open Set

/-- **Unit circle.** The point `p` lies on the unit circle centred at `c`:
`(p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 = 1`. -/
def OnUnitCircle (c p : ℝ × ℝ) : Prop := (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 = 1

/-- The horizontal sign of the `k`-th closed quadrant: `1, -1, -1, 1` for `k = 0, 1, 2, 3`. -/
def quarterSignX : Fin 4 → ℝ := ![1, -1, -1, 1]

/-- The vertical sign of the `k`-th closed quadrant: `1, 1, -1, -1` for `k = 0, 1, 2, 3`. -/
def quarterSignY : Fin 4 → ℝ := ![1, 1, -1, -1]

/-- **Quarter arc.** The point `p` lies on the `k`-th closed quarter arc of the unit circle centred
at `c`: `OnUnitCircle c p`, `0 ≤ quarterSignX k * (p.1 - c.1)` and
`0 ≤ quarterSignY k * (p.2 - c.2)`. -/
def InQuarter (k : Fin 4) (c p : ℝ × ℝ) : Prop :=
  OnUnitCircle c p ∧ 0 ≤ quarterSignX k * (p.1 - c.1) ∧ 0 ≤ quarterSignY k * (p.2 - c.2)

/-- The height of the `k`-th quarter arc above the abscissa `x`:
`c.2 + quarterSignY k * √(1 - (x - c.1) ^ 2)`. -/
noncomputable def quarterHeight (k : Fin 4) (c : ℝ × ℝ) (x : ℝ) : ℝ :=
  c.2 + quarterSignY k * Real.sqrt (1 - (x - c.1) ^ 2)

/-- The abscissae of the `k`-th quarter arc: the `x` with
`0 ≤ quarterSignX k * (x - c.1) ≤ 1`. -/
def quarterInterval (k : Fin 4) (c : ℝ × ℝ) : Set ℝ :=
  {x | 0 ≤ quarterSignX k * (x - c.1) ∧ quarterSignX k * (x - c.1) ≤ 1}

/-- The horizontal sign of a quadrant squares to one: `quarterSignX k ^ 2 = 1`. -/
theorem quarterSignX_sq (k : Fin 4) : quarterSignX k ^ 2 = 1 := by
  fin_cases k <;> norm_num [quarterSignX]

/-- The vertical sign of a quadrant squares to one: `quarterSignY k ^ 2 = 1`. -/
theorem quarterSignY_sq (k : Fin 4) : quarterSignY k ^ 2 = 1 := by
  fin_cases k <;> norm_num [quarterSignY]

/-- The horizontal sign of a quadrant is `1` or `-1`. -/
theorem quarterSignX_eq_one_or (k : Fin 4) : quarterSignX k = 1 ∨ quarterSignX k = -1 := by
  fin_cases k <;> norm_num [quarterSignX]

/-- A point lies on the `k`-th quarter arc exactly when its abscissa lies in `quarterInterval k c`
and its ordinate is `quarterHeight k c` of its abscissa. -/
theorem inQuarter_iff {k : Fin 4} {c p : ℝ × ℝ} :
    InQuarter k c p ↔ p.1 ∈ quarterInterval k c ∧ p.2 = quarterHeight k c p.1 := by
  have hX := quarterSignX_sq k
  have hY := quarterSignY_sq k
  have hXx : (quarterSignX k * (p.1 - c.1)) ^ 2 = (p.1 - c.1) ^ 2 := by
    linear_combination (p.1 - c.1) ^ 2 * hX
  constructor
  · rintro ⟨hcirc, hx, hy⟩
    unfold OnUnitCircle at hcirc
    have hsq : (quarterSignY k * (p.2 - c.2)) ^ 2 = 1 - (p.1 - c.1) ^ 2 := by
      linear_combination (p.2 - c.2) ^ 2 * hY + hcirc
    have hs : Real.sqrt (1 - (p.1 - c.1) ^ 2) = quarterSignY k * (p.2 - c.2) := by
      rw [← hsq, Real.sqrt_sq hy]
    refine ⟨⟨hx, ?_⟩, ?_⟩
    · nlinarith [sq_nonneg (p.2 - c.2)]
    · unfold quarterHeight
      rw [hs]
      linear_combination -(p.2 - c.2) * hY
  · rintro ⟨⟨hx, hx1⟩, hy⟩
    unfold quarterHeight at hy
    have hx2 : (p.1 - c.1) ^ 2 ≤ 1 := by nlinarith
    have hs := Real.sq_sqrt (show 0 ≤ 1 - (p.1 - c.1) ^ 2 by linarith)
    have e : quarterSignY k * (p.2 - c.2) = Real.sqrt (1 - (p.1 - c.1) ^ 2) := by
      linear_combination quarterSignY k * hy + Real.sqrt (1 - (p.1 - c.1) ^ 2) * hY
    refine ⟨?_, hx, e ▸ Real.sqrt_nonneg _⟩
    unfold OnUnitCircle
    linear_combination (p.2 - c.2 + quarterSignY k * Real.sqrt (1 - (p.1 - c.1) ^ 2)) * hy +
      Real.sqrt (1 - (p.1 - c.1) ^ 2) ^ 2 * hY + hs

/-- The height `quarterHeight k c` of a quarter arc is a continuous function of the abscissa. -/
theorem continuous_quarterHeight (k : Fin 4) (c : ℝ × ℝ) : Continuous (quarterHeight k c) :=
  continuous_const.add <| continuous_const.mul <|
    (continuous_const.sub ((continuous_id.sub continuous_const).pow 2)).sqrt

/-- `quarterInterval k c` is order-connected: it contains the interval between two of its points. -/
theorem Icc_subset_quarterInterval {k : Fin 4} {c : ℝ × ℝ} {a b : ℝ}
    (ha : a ∈ quarterInterval k c) (hb : b ∈ quarterInterval k c) :
    Icc a b ⊆ quarterInterval k c := by
  rintro x ⟨hax, hxb⟩
  simp only [quarterInterval, mem_ofPred_eq] at ha hb ⊢
  rcases quarterSignX_eq_one_or k with h | h <;> rw [h] at ha hb ⊢ <;>
    exact ⟨by linarith, by linarith⟩

/-- A point of a quarter arc lies on its unit circle. -/
theorem InQuarter.onUnitCircle {k : Fin 4} {c p : ℝ × ℝ} (h : InQuarter k c p) :
    OnUnitCircle c p :=
  h.1

/-- Two points of the same quarter arc with the same abscissa are equal. -/
theorem InQuarter.eq_of_fst_eq {k : Fin 4} {c p q : ℝ × ℝ} (hp : InQuarter k c p)
    (hq : InQuarter k c q) (h : p.1 = q.1) : p = q :=
  Prod.ext h (by rw [(inQuarter_iff.mp hp).2, (inQuarter_iff.mp hq).2, h])

/-- Every point of a unit circle lies on one of its four quarter arcs. -/
theorem exists_inQuarter {c p : ℝ × ℝ} (h : OnUnitCircle c p) : ∃ k, InQuarter k c p := by
  rcases le_total 0 (p.1 - c.1) with hx | hx <;> rcases le_total 0 (p.2 - c.2) with hy | hy
  · exact ⟨0, h, by norm_num [quarterSignX]; linarith, by norm_num [quarterSignY]; linarith⟩
  · exact ⟨3, h, by norm_num [quarterSignX]; linarith, by norm_num [quarterSignY]; linarith⟩
  · exact ⟨1, h, by norm_num [quarterSignX]; linarith, by norm_num [quarterSignY]; linarith⟩
  · exact ⟨2, h, by norm_num [quarterSignX]; linarith, by norm_num [quarterSignY]; linarith⟩

/-- **Rhombus identity.** If two distinct points `p ≠ q` both lie on the unit circles centred at
two distinct points `c ≠ d`, then `c p d q` is a rhombus: `p + q = c + d`. -/
theorem add_eq_add_of_onUnitCircle {c d p q : ℝ × ℝ} (hcp : OnUnitCircle c p)
    (hcq : OnUnitCircle c q) (hdp : OnUnitCircle d p) (hdq : OnUnitCircle d q) (hcd : c ≠ d)
    (hpq : p ≠ q) : p + q = c + d := by
  obtain ⟨c1, c2⟩ := c
  obtain ⟨d1, d2⟩ := d
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  simp only [OnUnitCircle] at hcp hcq hdp hdq
  -- `w = (c + d) - (p + q)` is orthogonal to `u = d - c` and to `v = q - p`, and `u ⊥ v`.
  have hwu : (c1 + d1 - (p1 + q1)) * (d1 - c1) + (c2 + d2 - (p2 + q2)) * (d2 - c2) = 0 := by
    linear_combination (-1 / 2 : ℝ) * (hcp - hdp + hcq - hdq)
  have hwv : (c1 + d1 - (p1 + q1)) * (q1 - p1) + (c2 + d2 - (p2 + q2)) * (q2 - p2) = 0 := by
    linear_combination (1 / 2 : ℝ) * (hcp - hcq + hdp - hdq)
  have huv : (d1 - c1) * (q1 - p1) + (d2 - c2) * (q2 - p2) = 0 := by
    linear_combination (-1 / 2 : ℝ) * (hcp - hdp - hcq + hdq)
  -- Nonzero vectors have positive squared length.
  have pos : ∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → 0 < x ^ 2 + y ^ 2 := by
    rintro x y (h | h)
    · have := lt_of_le_of_ne (sq_nonneg x) (pow_ne_zero 2 h).symm
      nlinarith [sq_nonneg y]
    · have := lt_of_le_of_ne (sq_nonneg y) (pow_ne_zero 2 h).symm
      nlinarith [sq_nonneg x]
  have hu : 0 < (d1 - c1) ^ 2 + (d2 - c2) ^ 2 := by
    refine pos _ _ (not_and_or.mp fun h => hcd ?_)
    rw [Prod.mk.injEq]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hv : 0 < (q1 - p1) ^ 2 + (q2 - p2) ^ 2 := by
    refine pos _ _ (not_and_or.mp fun h => hpq ?_)
    rw [Prod.mk.injEq]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  -- Since `u ⊥ v` are nonzero, their determinant is nonzero, so `w = 0`.
  have hdet : (d1 - c1) * (q2 - p2) - (d2 - c2) * (q1 - p1) ≠ 0 := by
    intro h
    have key : ((d1 - c1) ^ 2 + (d2 - c2) ^ 2) * ((q1 - p1) ^ 2 + (q2 - p2) ^ 2) = 0 := by
      linear_combination ((d1 - c1) * (q2 - p2) - (d2 - c2) * (q1 - p1)) * h +
        ((d1 - c1) * (q1 - p1) + (d2 - c2) * (q2 - p2)) * huv
    exact (mul_pos hu hv).ne' key
  have h1 : (c1 + d1 - (p1 + q1)) * ((d1 - c1) * (q2 - p2) - (d2 - c2) * (q1 - p1)) = 0 := by
    linear_combination (q2 - p2) * hwu - (d2 - c2) * hwv
  have h2 : (c2 + d2 - (p2 + q2)) * ((d1 - c1) * (q2 - p2) - (d2 - c2) * (q1 - p1)) = 0 := by
    linear_combination (d1 - c1) * hwv - (q1 - p1) * hwu
  have e1 := (mul_eq_zero.mp h1).resolve_right hdet
  have e2 := (mul_eq_zero.mp h2).resolve_right hdet
  exact Prod.ext (by simp only [Prod.fst_add]; linarith) (by simp only [Prod.snd_add]; linarith)

/-- Quarter arcs of the same quadrant on two distinct unit circles meet in at most one point. -/
theorem inQuarter_inter_subsingleton {k : Fin 4} {c d : ℝ × ℝ} (hcd : c ≠ d) :
    {p | InQuarter k c p ∧ InQuarter k d p}.Subsingleton := by
  rintro p ⟨hcp, hdp⟩ q ⟨hcq, hdq⟩
  by_contra hpq
  have h := add_eq_add_of_onUnitCircle hcp.1 hcq.1 hdp.1 hdq.1 hcd hpq
  have h1 : p.1 + q.1 = c.1 + d.1 := by simpa using congrArg Prod.fst h
  have h2 : p.2 + q.2 = c.2 + d.2 := by simpa using congrArg Prod.snd h
  -- `q - d = -(p - c)`, so `p - c` lies in the closed quadrant and in its opposite.
  have ex : quarterSignX k * (q.1 - d.1) = -(quarterSignX k * (p.1 - c.1)) := by
    linear_combination quarterSignX k * h1
  have ey : quarterSignY k * (q.2 - d.2) = -(quarterSignY k * (p.2 - c.2)) := by
    linear_combination quarterSignY k * h2
  have hx : quarterSignX k * (p.1 - c.1) = 0 := by linarith [hcp.2.1, hdq.2.1]
  have hy : quarterSignY k * (p.2 - c.2) = 0 := by linarith [hcp.2.2, hdq.2.2]
  have hx' : p.1 - c.1 = 0 := by
    linear_combination quarterSignX k * hx - (p.1 - c.1) * quarterSignX_sq k
  have hy' : p.2 - c.2 = 0 := by
    linear_combination quarterSignY k * hy - (p.2 - c.2) * quarterSignY_sq k
  have hc := hcp.1
  simp only [OnUnitCircle, hx', hy'] at hc
  norm_num at hc

open Classical in
/-- At most two unit circles with centres in `Q` pass through two distinct points `p` and `q`. -/
theorem card_common_centers_le_two {p q : ℝ × ℝ} (hpq : p ≠ q) (Q : Finset (ℝ × ℝ)) :
    (Q.filter fun c => OnUnitCircle c p ∧ OnUnitCircle c q).card ≤ 2 := by
  by_contra hlt
  obtain ⟨a, ha, b, hb, e, he, hab, hae, hbe⟩ := Finset.two_lt_card.mp (not_le.mp hlt)
  simp only [Finset.mem_filter] at ha hb he
  have h1 := add_eq_add_of_onUnitCircle ha.2.1 ha.2.2 hb.2.1 hb.2.2 hab hpq
  have h2 := add_eq_add_of_onUnitCircle ha.2.1 ha.2.2 he.2.1 he.2.2 hae hpq
  exact hbe (add_left_cancel (h1.symm.trans h2))

end MathlibExt.Geometry.UnitCircleIncidence
