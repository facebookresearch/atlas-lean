/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Board
public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.SegmentTest
public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Replacement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Placing occurrence pairs in cyclic order

Check directions in integer coordinates before normalizing. Each consecutive pair spans a
positive angle smaller than a half-turn, and each other direction is strictly outside that
sector. The sum of two adjacent unit vectors gives a supporting normal for their chord.
-/

open NormedSpace renaming normalize → dir

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Board

/-- One of the two positions of each occurrence on the cycle. -/
public abbrev Position := Fin 12 × Bool

/-- The next position, going from false to true and then to the next pair. -/
@[expose] public def step (i : Position) : Position :=
  (if i.2 then i.1 + 1 else i.1, !i.2)

/-- The second direction is strictly to the left of the first. -/
@[expose] public def left (a b : Grid.Point) : Bool := decide (a.1 * b.2 > a.2 * b.1)

/-- Each successive pair spans a positive angle smaller than π and each other ray is to
the right of the first ray or to the left of the second. -/
@[expose] public def Ordered (v : Position → Grid.Point) : Prop :=
  ∀ i, left (v i) (v (step i)) ∧ ∀ k, k ≠ i → k ≠ step i →
    left (v k) (v i) ∨ left (v (step i)) (v k)

private noncomputable def dot (x y : ℂ) := x.re * y.re + x.im * y.im
private noncomputable def det (x y : ℂ) := x.re * y.im - x.im * y.re

private theorem positive {a b : Grid.Point} (h : left a b) :
    0 < det (dir (Grid.plane a)) (dir (Grid.plane b)) := by
  have hp : 0 < det (Grid.plane a) (Grid.plane b) := by
    simp only [det, Grid.plane, sub_pos]
    exact_mod_cast of_decide_eq_true h
  have ha : Grid.plane a ≠ 0 := by intro he; simp [he, det] at hp
  have hb : Grid.plane b ≠ 0 := by intro he; simp [he, det] at hp
  have eq (s t : ℝ) (x y : ℂ) : det (s • x) (t • y) = s * t * det x y := by
    simp only [det, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  unfold NormedSpace.normalize
  rw [eq]
  exact mul_pos (mul_pos (inv_pos.mpr (norm_pos_iff.mpr ha))
    (inv_pos.mpr (norm_pos_iff.mpr hb))) hp

private theorem below {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hne : x ≠ y) :
    dot x y < dot x x := by
  have h := Complex.normSq_pos.mpr (sub_ne_zero.mpr hne)
  rw [Complex.normSq_sub, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hx, hy] at h
  have hh : dot x x = 1 := by
    rw [dot, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hx, one_pow]
  rw [hh]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at h
  unfold dot
  linarith

private theorem support {x y z : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (h : 0 < det x y) (hout : 0 < det z x ∨ 0 < det y z) :
    dot (x + y) z < dot (x + y) x := by
  have aux (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hp : 0 < det a b * det z a) :
      dot (a + b) z < dot (a + b) a := by
    have da : dot a a = 1 := by
      rw [dot, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, ha, one_pow]
    have hd : 0 < 1 + dot a b := by
      have hn : a + b ≠ 0 := by
        intro he
        rw [show a = -b from eq_neg_of_add_eq_zero_left he] at hp
        simp [det, mul_comm] at hp
      have hq' := Complex.normSq_pos.mpr hn
      rw [Complex.normSq_add, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, ha, hb] at hq'
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at hq'
      unfold dot
      linarith
    have hn : a ≠ z := by rintro rfl; simp [det, mul_comm] at hp
    have hlt := mul_pos hd (sub_pos.mpr (below ha hz hn))
    have eq : dot (a + b) a - dot (a + b) z =
        (1 + dot a b) * (dot a a - dot a z) + det a b * det z a := by
      simp only [dot, det, Complex.add_re, Complex.add_im] at da ⊢
      linear_combination (b.re * z.re + b.im * z.im - b.re * a.re - b.im * a.im) * da
    exact sub_pos.mp (eq.symm ▸ add_pos hlt hp)
  rcases hout with h' | h'
  · exact aux x y hx hy (mul_pos h h')
  · have flip (a b : ℂ) : det a b = -det b a := by unfold det; ring
    have hlt := aux y x hy hx (by rw [flip y x, flip z y, neg_mul_neg]; exact mul_pos h h')
    rw [add_comm y x] at hlt
    have hx' := Complex.normSq_eq_norm_sq x
    have hy' := Complex.normSq_eq_norm_sq y
    simp only [dot, Complex.normSq_apply, Complex.add_re, Complex.add_im, hx, hy] at hx' hy' hlt ⊢
    linarith

private theorem separate {u a b c d : ℂ} (hab : dot u a = dot u b)
    (hc : dot u c < dot u a) (hd : dot u d < dot u a) :
    Disjoint (segment ℝ a b) (segment ℝ c d) := by
  have mix (x y : ℂ) (s t : ℝ) : dot u (s • x + t • y) = s * dot u x + t * dot u y := by
    simp only [dot, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      smul_eq_mul]
    ring
  apply Set.disjoint_left.mpr
  rintro _ ⟨s, t, _, _, h, rfl⟩ ⟨i, j, hi, hj, hsum, he⟩
  have eq := congrArg (dot u) he
  rw [mix, mix, ← hab, ← add_mul, h, one_mul] at eq
  rcases hi.eq_or_lt with rfl | hi
  · simp only [zero_add] at hsum
    rw [hsum, zero_mul, one_mul, zero_add] at eq
    exact hd.ne eq
  · nlinarith only [eq, mul_lt_mul_of_pos_left hc hi, mul_le_mul_of_nonneg_left hd.le hj,
        congrArg (· * dot u a) hsum]

/-- Three distinct points on the unit circle give a clear drawing of any graph on them. -/
public theorem three_clear (R : Fin 3 → Fin 3 → Prop) {p : Fin 3 → ℂ}
    (hp : ∀ i, ‖p i‖ = 1) (hi : Function.Injective p) : Clear R p := by
  intro a b c d _ _ hac had hbc hbd
  have eq : a = b ∨ c = d := by omega
  rcases eq with rfl | rfl
  · exact separate (u := p a) rfl (below (hp _) (hp _) (hi.ne hac))
      (below (hp _) (hp _) (hi.ne had))
  · exact (separate (u := p c) rfl (below (hp _) (hp _) (hi.ne hac.symm))
      (below (hp _) (hp _) (hi.ne hbc.symm))).symm

/-- Normalizing ordered integer directions gives a clear drawing of the variable cycle,
with every position on the unit circle. -/
public theorem cycle_clear {v : Position → Grid.Point} (hv : Ordered v) :
    let q := fun i => dir (Grid.plane (v i))
    (∀ i, ‖q i‖ = 1) ∧ Clear (fun i j => step i = j) q := by
  let q (i : Position) := dir (Grid.plane (v i))
  have pos (i) : 0 < det (q i) (q (step i)) := positive (hv i).1
  have unit (i) : ‖q i‖ = 1 := by
    apply NormedSpace.norm_normalize
    intro he
    have h := pos i
    simp [q, he, det] at h
  have other {i j} (h : j ≠ i) (h' : j ≠ step i) :
      0 < det (q j) (q i) ∨ 0 < det (q (step i)) (q j) :=
    ((hv i).2 j h h').imp positive positive
  have inj : Function.Injective q := by
    intro i j he
    by_contra hn
    have h := pos i
    by_cases hs : j = step i
    · subst j
      rw [he] at h
      simp [det, mul_comm] at h
    · have ho := other (Ne.symm hn) hs
      rw [← he] at ho
      unfold det at h ho
      rcases ho with h' | h' <;> linarith
  have chord {i c d} (hc : i ≠ c) (hd : i ≠ d) (h' : step i ≠ c) (h'' : step i ≠ d) :
      Disjoint (segment ℝ (q i) (q (step i))) (segment ℝ (q c) (q d)) := by
    apply separate (u := q i + q (step i))
    · have h₁ := Complex.normSq_eq_norm_sq (q i)
      have h₂ := Complex.normSq_eq_norm_sq (q (step i))
      simp only [unit, Complex.normSq_apply, dot, Complex.add_re, Complex.add_im] at h₁ h₂ ⊢
      linarith
    · exact support (unit _) (unit _) (unit _) (pos i) (other hc.symm h'.symm)
    · exact support (unit _) (unit _) (unit _) (pos i) (other hd.symm h''.symm)
  refine ⟨unit, ?_⟩
  intro a b c d hab _ hac had hbc hbd
  rcases hab with rfl | rfl | rfl
  · exact separate (u := q a) rfl (below (unit _) (unit _) (inj.ne hac))
      (below (unit _) (unit _) (inj.ne had))
  · exact chord hac had hbc hbd
  · rw [segment_symm]
    exact chord hbc hbd hac had

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Board
