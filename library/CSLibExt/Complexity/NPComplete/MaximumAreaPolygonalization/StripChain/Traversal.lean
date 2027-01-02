/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.StripChain.Links

/-!
# Traversing a bend or a corner between two neighboring sites
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.StripChain

open Tiles GapEstimates
open PartitionIntoFourCyclesPlanar (stretch)

local notation "D" => (ℝ × ℝ) × (ℝ × ℝ)

variable {m : ℕ} {x r u v : Z} {ps : List Port} {a b : Port} {p q : Mark}

/-- A passage across the ports `ps` at `x` from port `a` to port `b`,
with external marks `p,q`. The two or three ports permute `ps`, the
local links cost at most `2 * (scale m)^775` each, and every pair of
nonconsecutive links has disjoint segments for all twin choices. -/
inductive Pass (m : ℕ) (x : Z) (ps : List Port) (p q : Mark) (a b : Port) : Prop
  | bend (hp : [a, b].Perm ps)
      (hl : Paid (scale m ^ 775) (bar m ⟨x, a⟩).swap (bar m ⟨x, b⟩))
      (h : ClearOf m p ⟨x, a⟩ ⟨x, b⟩ q)
  | corner (t : Port) (y : D) (hp : [a, t, b].Perm ps)
      (hy : Own m ⟨x, t⟩ y)
      (hl : Paid (scale m ^ 775) (bar m ⟨x, a⟩).swap y)
      (hr : Paid (scale m ^ 775) y (bar m ⟨x, b⟩))
      (h₁ : ClearOf m p ⟨x, a⟩ ⟨x, t⟩ ⟨x, b⟩)
      (h₂ : ClearOf m p ⟨x, a⟩ ⟨x, b⟩ q)
      (h₃ : ClearOf m ⟨x, a⟩ ⟨x, t⟩ ⟨x, b⟩ q)

/-- There are small entry and exit marks at `x` with rays `r,u` such that
any two small external marks in those coarse directions admit a passage
through `ps` with the chosen entry and exit. -/
def Across (m : ℕ) (x : Z) (ps : List Port) (r u : Z) : Prop :=
  ∃ a b : Port, Small m ⟨x, a⟩ ∧ Small m ⟨x, b⟩ ∧ a.ray = r ∧ b.ray = u ∧
    ∀ p q : Mark, Small m p → Small m q → coarse m p.x - coarse m x = r →
      coarse m q.x - coarse m x = u → Pass m x ps p q a b

private theorem reverse_clear {c d : Mark} (h : ClearOf m p q c d) : ClearOf m d c q p := by
  intro i j k l
  simpa only [trace, segment_symm ℝ (pt (twin m p l)), segment_symm ℝ (pt (twin m c j))]
    using (h l k j i).symm

/-- Reversing the directions exchanges the entry and exit ports of a passage. -/
theorem Across.symm (h : Across m x ps r u) : Across m x ps u r := by
  obtain ⟨a, b, ha, hb, hr, hu, h⟩ := h
  refine ⟨b, a, hb, ha, hu, hr, ?_⟩
  intro p q hp hq ep eq
  cases h q p hq hp eq ep with
  | bend hm hl hc => exact .bend ((List.Perm.swap _ _ _).trans hm) hl.flip (reverse_clear hc)
  | corner t y hm hy hl hr h₁ h₂ h₃ =>
    exact .corner t y.swap ((List.reverse_perm [a, t, b]).trans hm) hy.swap hr.flip hl.flip
      (reverse_clear h₃) (reverse_clear h₂) (reverse_clear h₁)

private theorem det_sub (v a b : Z) : det v (a - b) = det v a - det v b := by
  simp only [det, Prod.fst_sub, Prod.snd_sub]
  ring

private theorem det_add (v a b : Z) : det v (a + b) = det v a + det v b := by
  simp only [det, Prod.fst_add, Prod.snd_add]
  ring

private theorem det_scale (v a : Z) (k : ℤ) : det v (mul k a) = k * det v a := by
  unfold det mul stretch
  ring

private theorem lower (e : coarse m p.x - coarse m x = r) (h : det v r < 0) (a : Port) :
    Before m v p ⟨x, a⟩ := by
  rw [← e, det_sub] at h
  exact .inl (sub_neg.mp h)

private theorem higher (e : coarse m p.x - coarse m x = r) (h : 0 < det v r) (a : Port) :
    Before m v ⟨x, a⟩ p := by
  rw [← e, det_sub] at h
  exact .inl (sub_pos.mp h)

private theorem opposite_mul {z : ℤ} (hz : z ≠ 0) : opposite z * z < 0 := by
  unfold opposite
  split <;> omega

private theorem bend_cut {n : ℤ} (hn : 1000 ≤ n) (hr : Box n r) (hu : Box n u)
    (h : det r u ≠ 0) : ∃ w, Box (n ^ 6) w ∧ det w r < 0 ∧ 0 < det w u := by
  have hl : n + n ≤ n ^ 6 := by have := step hn (show 1 < 6 by decide); rw [pow_one] at this; omega
  have hb := (hr.add hu).mono hl
  have he : det (r + u) r = -det r u ∧ det (r + u) u = det r u := by
    simp only [det, Prod.fst_add, Prod.snd_add]
    constructor <;> ring
  rcases lt_or_gt_of_ne h with h | h
  · refine ⟨-(r + u), by simpa only [Box, Prod.fst_neg, Prod.snd_neg, abs_neg] using hb, ?_⟩
    simp only [det, Prod.fst_neg, Prod.snd_neg, neg_mul] at he h ⊢
    omega
  exact ⟨r + u, hb, by omega, by omega⟩

/-- At a nonzero site with grid bound at least 1000 and the scale estimates,
a bend with small ports and noncollinear rays admits passage from its
wire to the other ray. -/
theorem bend (hm : 1000 ≤ m) (he : Estimates m (scale m)) (hx : x ≠ (0, 0))
    (hne : det r u ≠ 0)
    (hs : ∀ a ∈ [⟨0, r, (0, 0), opposite (det r u)⟩, ⟨1, u, u - r, opposite (det u r)⟩],
      Small m ⟨x, a⟩) :
    Across m x [⟨0, r, (0, 0), opposite (det r u)⟩, ⟨1, u, u - r, opposite (det u r)⟩] r u := by
  let a : Port := ⟨0, r, (0, 0), opposite (det r u)⟩
  let b : Port := ⟨1, u, u - r, opposite (det u r)⟩
  have ha := hs a (by simp [a])
  have hb := hs b (by simp [b])
  refine ⟨a, b, ha, hb, rfl, rfl, ?_⟩
  intro p q hp hq ep eq
  refine .bend (.refl _) (paid (.inr rfl) (.inl rfl)
    (inward hm he ha hb hx rfl ?_) (inward hm he hb ha hx rfl ?_)) ?_
  · have h : det r (b.offset - a.offset) = det r u := by
      simp only [a, b, det, Prod.fst_sub, Prod.snd_sub]
      ring
    change opposite (det r u) * det r _ < 0
    rw [h]
    exact opposite_mul hne
  · have h : det u (a.offset - b.offset) = det u r := by
      simp only [a, b, det, Prod.fst_sub, Prod.snd_sub]
      ring
    change opposite (det u r) * det u _ < 0
    rw [h]
    apply opposite_mul
    rw [show det u r = -det r u by unfold det; ring]
    exact neg_ne_zero.mpr hne
  obtain ⟨w, hw, hr, hu⟩ := bend_cut (r := r) (u := u) (scale_ge hm) ha.2.1 hb.2.1 hne
  have hz : det w (0, 0) = 0 := by simp [det]
  refine clear_of_before hm hw hp ha hb hq (lower ep hr _) (.inl ?_) (.inr ⟨rfl, ?_⟩)
    (higher eq hu _)
  · exact lt_trans (sub_neg.mp (by rw [← det_sub, ep]; exact hr))
      (sub_pos.mp (by rw [← det_sub, eq]; exact hu))
  · change det w (0, 0) < det w (u - r)
    rw [det_sub, hz]
    omega

private theorem corner_cut {n : ℤ} (hn : 1000 ≤ n) (hr : Box n r) (hu : Box n u)
    (hv : Box n v) (h : 0 < det u v) (ho : det u r < 0 ∨ det r v < 0) :
    ∃ w, Box (n ^ 6) w ∧ det w r < 0 ∧ 0 < det w u ∧ 0 < det w v := by
  have h₁ := step hn (show 2 < 3 by decide)
  have h₂ := step hn (show 4 < 6 by decide)
  have h₃ : 0 < n ^ 3 := by positivity
  have hl : n ^ 3 * n + n ≤ n ^ 6 := by
    rw [← pow_succ, show 3 + 1 = 4 by decide]
    have := le_self_pow₀ (a := n) (by omega) (show 4 ≠ 0 by decide)
    omega
  have he (a b c : Z) : det (mul (n ^ 3) a - b) c = n ^ 3 * det a c - det b c ∧
      det (a - mul (n ^ 3) b) c = det a c - n ^ 3 * det b c := by
    simp only [det, mul, stretch, Prod.fst_sub, Prod.snd_sub]
    constructor <;> ring
  have hr' : det v r = -det r v := by unfold det; ring
  have hv' : det v u = -det u v := by unfold det; ring
  have hu' : det u u = 0 := by unfold det; ring
  have hv'' : det v v = 0 := by unfold det; ring
  have hp := mul_pos h₃ h
  rcases ho with ho | ho
  · refine ⟨mul (n ^ 3) u - v, ((hu.scale h₃.le).sub hv).mono hl, ?_⟩
    have hb := abs_le.mp (hv.area hr)
    rw [← sq] at hb
    have ht := mul_le_mul_of_nonneg_left (show det u r ≤ -1 by omega) h₃.le
    rw [(he _ _ _).1, (he _ _ _).1, (he _ _ _).1, hu', hv'', mul_zero]
    omega
  refine ⟨u - mul (n ^ 3) v, (hu.sub (hv.scale h₃.le)).mono (by rwa [add_comm]), ?_⟩
  have hb := abs_le.mp (hu.area hr)
  rw [← sq] at hb
  have ht := mul_le_mul_of_nonneg_left (show 1 ≤ det v r by omega) h₃.le
  rw [(he _ _ _).2, (he _ _ _).2, (he _ _ _).2, hu', hv'', mul_zero, hv']
  rw [mul_neg]
  omega

private theorem three {t : Port} {w z : Z}
    (hm : 1000 ≤ m) (he : Estimates m (scale m)) (hx : x ≠ (0, 0))
    (hps : [a, t, b].Perm ps) (ha : Small m ⟨x, a⟩) (ht : Small m ⟨x, t⟩) (hb : Small m ⟨x, b⟩)
    (h₁ : a.sign * det a.ray (t.offset - a.offset) < 0)
    (h₂ : 0 < t.sign * det t.ray (a.offset - t.offset))
    (h₃ : t.sign * det t.ray (b.offset - t.offset) < 0)
    (h₄ : b.sign * det b.ray (t.offset - b.offset) < 0)
    (hw : Box (scale m ^ 6) w) (hz : Box (scale m ^ 6) z)
    (hw₁ : det w a.ray < 0) (hw₂ : 0 < det w b.ray)
    (hw₃ : det w a.offset < det w t.offset) (hw₄ : det w a.offset < det w b.offset)
    (hz₁ : 0 < det z b.ray) (hz₂ : det z a.offset < det z b.offset)
    (hz₃ : det z t.offset < det z b.offset) :
    Across m x ps a.ray b.ray := by
  refine ⟨a, b, ha, hb, rfl, rfl, ?_⟩
  intro p q hp hq ep eq
  refine .corner t (bar m ⟨x, t⟩).swap hps (.inr rfl)
    (paid (.inr rfl) (.inr rfl) (inward hm he ha ht hx rfl h₁) (outward hm he ht ha hx rfl h₂))
    (paid (.inr rfl) (.inl rfl) (inward hm he ht hb hx rfl h₃) (inward hm he hb ht hx rfl h₄))
    (clear_of_before hm hw hp ha ht hb (lower ep hw₁ _) (lower ep hw₁ _) (.inr ⟨rfl, hw₃⟩)
      (.inr ⟨rfl, hw₄⟩))
    (clear_of_before hm hw hp ha hb hq (lower ep hw₁ _) (.inl ?_) (.inr ⟨rfl, hw₄⟩)
      (higher eq hw₂ _))
    (clear_of_before hm hz ha ht hb hq (.inr ⟨rfl, hz₂⟩) (higher eq hz₁ _) (.inr ⟨rfl, hz₃⟩)
      (higher eq hz₁ _))
  exact lt_trans (sub_neg.mp (by rw [← det_sub, ep]; exact hw₁))
    (sub_pos.mp (by rw [← det_sub, eq]; exact hw₂))

private theorem wire_sign {i j : ℤ} (hi : i ≠ 0) :
    let k := 2 * |j| + 1
    opposite (2 * (k * i) + j) * (k * i + 2 * j) < 0 ∧
      opposite (2 * (k * i) + j) * (2 * (k * i) + j) < 0 := by
  have h₁ := le_abs_self j
  have h₂ := neg_le_abs j
  have hk : 0 < 2 * |j| + 1 := by positivity
  have h : 2 * |j| + 1 ≤ |(2 * |j| + 1) * i| := by
    rw [abs_mul, abs_of_pos hk]
    exact le_mul_of_one_le_right hk.le (show 1 ≤ |i| by have := abs_pos.mpr hi; omega)
  rcases le_abs.mp h with h | h <;> dsimp only <;>
    unfold opposite <;> split <;> simp only [one_mul, neg_one_mul] <;> omega

/-- For a nonzero site at grid bound at least 1000 with the scale
estimates and small corner ports, suppose the optional rays `u,v`
turn positively, the wire `r` is strictly outside their angle, and
`det r u ≠ 0`. Both optional rays can then follow the wire. -/
theorem corner (hm : 1000 ≤ m) (he : Estimates m (scale m)) (hx : x ≠ (0, 0))
    (h : 0 < det u v) (ho : det u r < 0 ∨ det r v < 0) (hne : det r u ≠ 0) :
    let U := mul (2 * |det r v| + 1) u
    let L := mul 2 U + v
    let T := U + mul 2 v
    let ps : List Port := [⟨0, r, (0, 0), opposite (det r L)⟩,
      ⟨1, u, L, opposite (det u v)⟩, ⟨2, v, T, opposite (det v u)⟩]
    (∀ a ∈ ps, Small m ⟨x, a⟩) → Across m x ps r u ∧ Across m x ps r v := by
  intro U L T ps hs
  let a : Port := ⟨0, r, (0, 0), opposite (det r L)⟩
  let b : Port := ⟨1, u, L, opposite (det u v)⟩
  let c : Port := ⟨2, v, T, opposite (det v u)⟩
  have ha := hs a (by simp [a, ps])
  have hb := hs b (by simp [b, ps])
  have hc := hs c (by simp [c, ps])
  have hn := scale_ge hm
  obtain ⟨w, hw, hr, hu, hv⟩ := corner_cut (r := r) (u := u) (v := v) hn ha.2.1 hb.2.1 hc.2.1 h ho
  have hK : 0 < 2 * |det r v| + 1 := by positivity
  have hL (z : Z) : det z L = 2 * ((2 * |det r v| + 1) * det z u) + det z v := by
    rw [show L = mul 2 U + v from rfl, det_add, det_scale]
    rw [show U = mul (2 * |det r v| + 1) u from rfl, det_scale]
  have hT (z : Z) : det z T = (2 * |det r v| + 1) * det z u + 2 * det z v := by
    simp only [T, U, det_add, det_scale]
  have hzero (z : Z) : det z (0, 0) = 0 := by simp [det]
  have hrev : det v u = -det u v := by unfold det; ring
  have huu : det u u = 0 := by unfold det; ring
  have hvv : det v v = 0 := by unfold det; ring
  have hneg (z : Z) : det (-v) z = -det v z := by simp [det]; ring
  have hu' : Box (scale m ^ 6) u := hb.2.1.mono (le_self_pow₀ (by omega) (by decide))
  have hv' : Box (scale m ^ 6) v := hc.2.1.mono (le_self_pow₀ (by omega) (by decide))
  have hg : Box (scale m ^ 6) (-v) := by
    simpa only [Box, Prod.fst_neg, Prod.snd_neg, abs_neg] using hv'
  have hs₁ := wire_sign (j := det r v) hne
  have hs₂ : opposite (det u v) = -1 := by simp [opposite, h]
  have hs₃ : opposite (-det u v) = 1 := by simp [opposite, h.le]
  have h₁ := mul_pos hK h
  have h₂ := mul_pos hK hu
  constructor
  · refine three (a := a) (t := c) (b := b) hm he hx (.cons _ (.swap _ _ _)) ha hc hb
      ?_ ?_ ?_ ?_ hw hg hr hu ?_ ?_ ?_ ?_ ?_
    all_goals
      simp only [a, b, c, det_sub, hneg, hL, hT, hzero, hs₂, hs₃, hrev, huu, hvv, mul_zero,
        mul_neg, neg_one_mul, one_mul, sub_zero, zero_sub]
    · exact hs₁.1
    all_goals omega
  · refine three (a := a) (t := b) (b := c) hm he hx (.refl _) ha hb hc
      ?_ ?_ ?_ ?_ hw hu' hr hv ?_ ?_ h ?_ ?_
    all_goals
      simp only [a, b, c, det_sub, hL, hT, hzero, hs₂, hs₃, hrev, huu, hvv, mul_zero,
        mul_neg, neg_one_mul, one_mul, sub_zero, zero_sub]
    · exact hs₁.2
    all_goals omega

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.StripChain
