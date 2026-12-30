/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Planarity
import Mathlib.Analysis.Convex.Segment
import MathlibExt.Geometry.SzemerediTrotter.PlanarSweep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Comparing chords

Consider two distinct nondegenerate intervals of natural numbers whose chords satisfy
their page inequalities. Require opposite pages for alternating endpoints. Compare the
supporting lines at the ends of the overlap. Nested intervals use only the outer chord's
inequalities. In either case, equality in the overlap is possible only at a shared endpoint.
-/

namespace MathlibExt.GraphTheory.HamiltonianBook

variable (y : ℕ → ℝ)

private noncomputable abbrev line (a b : ℕ) :=
  MathlibExt.Geometry.SzemerediTrotter.PlanarSweep.height (a, y a) ((b : ℝ), y b)

/-- A point of a chord with strictly increasing abscissae lies in the horizontal span
and has the prescribed height by `PlanarSweep.eq_height_of_mem_segment`. -/
private theorem on_line {a b : ℕ} {p : ℝ × ℝ} (hab : a < b)
    (hp : p ∈ SimpleGraph.Segment (a, y a) ((b : ℝ), y b)) :
    (a : ℝ) ≤ p.1 ∧ p.1 ≤ b ∧ p.2 = line y a b p.1 := by
  have h : (a : ℝ) < b := by exact_mod_cast hab
  obtain ⟨t, ht, hu, hx, hy⟩ := hp
  dsimp only at hx
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  apply MathlibExt.Geometry.SzemerediTrotter.PlanarSweep.eq_height_of_mem_segment
    (a := (a, y a)) (b := (b, y b)) h
  rw [segment_eq_image']
  exact ⟨t, ⟨ht, hu⟩, Prod.ext hx.symm hy.symm⟩

/-- The strict signed chord inequalities at the interior integers of an interval.
Page zero places the chord above those heights and page one places it below. -/
@[expose] public def Fits (a b : ℕ) (i : Fin 2) : Prop :=
  ∀ j : ℕ, a < j → j < b →
    let gap := ((b : ℝ) - j) * y a + ((j : ℝ) - a) * y b - ((b : ℝ) - a) * y j
    if i = 0 then 0 < gap else gap < 0

private noncomputable def difference (a b c d : ℕ) (s : ℝ) (x : ℝ) : ℝ :=
  s * (line y a b x - line y c d x)

private theorem compare_at {a b j : ℕ} {i : Fin 2} (h : Fits y a b i)
    (hl : a < j) (hr : j < b) :
    0 < (if i = 0 then 1 else -1 : ℝ) * (line y a b j - y j) := by
  have hab : (a : ℝ) < b := by exact_mod_cast hl.trans hr
  have ht := h j hl hr
  rw [← mul_lt_mul_iff_right₀ (sub_pos.mpr hab), mul_zero]
  have he : ((b : ℝ) - a) * (line y a b j - y j) =
      ((b : ℝ) - j) * y a + ((j : ℝ) - a) * y b - ((b : ℝ) - a) * y j := by
    simp only [line, MathlibExt.Geometry.SzemerediTrotter.PlanarSweep.height]
    field_simp
    ring
  rw [mul_left_comm, he]
  dsimp only at ht
  split_ifs at * <;> simpa using ht

-- A zero between two nonnegative values of the affine difference forces each
-- nonzero endpoint value to have zero interpolation weight.
private theorem compare_overlap {a b c d : ℕ} {s l r x : ℝ}
    (hl : 0 ≤ difference y a b c d s l) (hr : 0 ≤ difference y a b c d s r)
    (h₁ : l ≤ x) (h₂ : x ≤ r) (hx : line y a b x = line y c d x) :
    (x = r ∨ difference y a b c d s l = 0) ∧
    (x = l ∨ difference y a b c d s r = 0) := by
  have he : (r - x) * difference y a b c d s l + (x - l) * difference y a b c d s r =
      (r - l) * difference y a b c d s x := by
    simp only [difference, line, MathlibExt.Geometry.SzemerediTrotter.PlanarSweep.height]
    ring
  have hz : difference y a b c d s x = 0 := by simp [difference, hx]
  rw [hz, mul_zero, add_eq_zero_iff_of_nonneg (mul_nonneg (sub_nonneg.mpr h₂) hl)
    (mul_nonneg (sub_nonneg.mpr h₁) hr)] at he
  simpa only [mul_eq_zero, sub_eq_zero, @eq_comm _ r x] using he

private theorem ordered_meet {a b c d : ℕ} {i j : Fin 2} {p : ℝ × ℝ}
    (hab : a < b) (hcd : c < d) (hac : a ≤ c) (hne : a = c → b ≠ d)
    (hi : Fits y a b i) (hj : Fits y c d j)
    (hc : a < c → c < b → b < d → i ≠ j)
    (hp : p ∈ SimpleGraph.Segment (a, y a) ((b : ℝ), y b))
    (hq : p ∈ SimpleGraph.Segment ((c : ℝ), y c) ((d : ℝ), y d)) :
    p ∈ ({((a : ℝ), y a), ((b : ℝ), y b)} : Set (ℝ × ℝ)) ∩ {((c : ℝ), y c), ((d : ℝ), y d)} := by
  obtain ⟨_, hxb, hx⟩ := on_line y hab hp
  obtain ⟨hcx, hxd, hx'⟩ := on_line y hcd hq
  have ends {u v : ℕ} (h : u < v) :
      line y u v u = y u ∧ line y u v v = y v := by
    let e : MathlibExt.Geometry.SzemerediTrotter.PlanarSweep.SweepEdge :=
      ⟨(u, y u), (v, y v), show (u : ℝ) < v by exact_mod_cast h⟩
    exact ⟨e.atHeight_start, e.atHeight_finish⟩
  have eq := hx.symm.trans hx'
  have first (he : p.1 = c) : p = ((c : ℝ), y c) :=
    Prod.ext he (by rw [hx', he, (ends hcd).1])
  have last (he : p.1 = b) : p = ((b : ℝ), y b) :=
    Prod.ext he (by rw [hx, he, (ends hab).2])
  have hcb : c ≤ b := by exact_mod_cast hcx.trans hxb
  rcases hcb.eq_or_lt with rfl | hcb
  · simp [last (le_antisymm hxb hcx)]
  rcases le_or_gt d b with hdb | hbd
  · let s : ℝ := if i = 0 then 1 else -1
    have hl : 0 ≤ difference y a b c d s c ∧
        (difference y a b c d s c = 0 → a = c) := by
      rw [difference, (ends hcd).1]
      rcases hac.eq_or_lt with rfl | h
      · simp [(ends hab).1]
      · have hpos := compare_at y hi h hcb
        exact ⟨hpos.le, fun he => (hpos.ne' he).elim⟩
    have hr : 0 ≤ difference y a b c d s d ∧
        (difference y a b c d s d = 0 → b = d) := by
      rw [difference, (ends hcd).2]
      rcases hdb.eq_or_lt with rfl | h
      · simp [(ends hab).2]
      · have hpos := compare_at y hi (hac.trans_lt hcd) h
        exact ⟨hpos.le, fun he => (hpos.ne' he).elim⟩
    obtain ⟨u, v⟩ := compare_overlap y hl.1 hr.1 hcx hxd eq
    have ne : (c : ℝ) ≠ d := by exact_mod_cast hcd.ne
    rcases u with u | u
    · have e := hr.2 (v.resolve_left (by rw [u]; exact ne.symm))
      subst d
      simp [last u]
    · have e := hl.2 u
      have he := v.resolve_right (fun h => hne e (hr.2 h))
      simp [first he, e]
  · let s : ℝ := -(if j = 0 then 1 else -1)
    have hr : 0 < difference y a b c d s b := by
      rw [difference, (ends hab).2]
      simpa only [s, neg_mul, ← mul_neg, neg_sub] using compare_at y hj hcb hbd
    have hl : 0 ≤ difference y a b c d s c ∧
        (difference y a b c d s c = 0 → a = c) := by
      rw [difference, (ends hcd).1]
      rcases hac.eq_or_lt with rfl | h
      · simp [(ends hab).1]
      · have hs : s = (if i = 0 then 1 else -1) := by
          have := hc h hcb hbd
          dsimp [s]
          split_ifs <;> norm_num <;> omega
        rw [hs]
        have hpos := compare_at y hi h hcb
        exact ⟨hpos.le, fun he => (hpos.ne' he).elim⟩
    obtain ⟨u, v⟩ := compare_overlap y hl.1 hr.le hcx hxb eq
    have he := v.resolve_right hr.ne'
    have ne : (c : ℝ) ≠ b := by exact_mod_cast hcb.ne
    have e := hl.2 (u.resolve_left (by rw [he]; exact ne))
    simp [first he, e]

/-- Let two chords have distinct ordered endpoint pairs, with the left endpoint
strictly before the right in each pair. If both satisfy their page inequalities
and the pages differ whenever the endpoints alternate, every common point of
the closed segments is an endpoint of each. -/
public theorem chords_meet {a b c d : ℕ} {i j : Fin 2}
    (hab : a < b) (hcd : c < d) (hne : a = c → b ≠ d)
    (hi : Fits y a b i) (hj : Fits y c d j)
    (hc : (a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b) → i ≠ j) :
    SimpleGraph.Segment (a, y a) (b, y b) ∩ SimpleGraph.Segment (c, y c) (d, y d) ⊆
      ({((a : ℝ), y a), ((b : ℝ), y b)} : Set (ℝ × ℝ)) ∩ {((c : ℝ), y c), ((d : ℝ), y d)} := by
  rintro p ⟨hp, hq⟩
  rcases le_total a c with h | h
  · exact ordered_meet y hab hcd h hne hi hj (fun u v w => hc (.inl ⟨u, v, w⟩)) hp hq
  · rw [Set.inter_comm]
    exact ordered_meet y hcd hab h (fun e => (hne e.symm).symm) hj hi
      (fun u v w => (hc (.inr ⟨u, v, w⟩)).symm) hq hp

end MathlibExt.GraphTheory.HamiltonianBook
