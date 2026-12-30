/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Charges
public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.GapEstimates.Twins

/-!
# Integer projections separating disjoint segments
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.StripChain

open Tiles
open PartitionIntoFourCyclesPlanar (stretch)
open PartitionIntoCliquesCubicPlanar.Hardness (realPt)

variable {a b c d u v : Z} {R : ℤ}

/-- The two projections along `v` of `a,b` are strictly below both
projections of `c,d`, using `det v` as the projection. -/
def Cut (v a b c d : Z) : Prop :=
  det v a < det v c ∧ det v a < det v d ∧ det v b < det v c ∧ det v b < det v d

private def level (v : Z) : (ℝ × ℝ) →ₗ[ℝ] ℝ where
  toFun p := v.1 * p.2 - v.2 * p.1
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add]; ring
  map_smul' t p := by
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul]; ring

private theorem shadow (v a b : Z) :
    level v '' trace (a, b) =
      Set.Icc (↑(min (det v a) (det v b))) (↑(max (det v a) (det v b))) := by
  change (level v).toAffineMap '' segment ℝ (pt a) (pt b) = _
  rw [image_segment, segment_eq_uIcc]
  simp [level, Set.uIcc, pt, realPt, det]

/-- A strict determinant cut separates the closed traces of the integer
segments by `Boundary.separated_segments` on a line midway between
the two projection bounds. -/
theorem Cut.disjoint (h : Cut v a b c d) : Disjoint (trace (a, b)) (trace (c, d)) := by
  have hlt : max (det v a) (det v b) < min (det v c) (det v d) :=
    max_lt (lt_min h.1 h.2.1) (lt_min h.2.2.1 h.2.2.2)
  obtain ⟨x, hx⟩ : ∃ x, det v x = max (det v a) (det v b) := by
    rcases max_choice (det v a) (det v b) with e | e
    · exact ⟨a, e.symm⟩
    · exact ⟨b, e.symm⟩
  obtain ⟨y, hy⟩ : ∃ y, det v y = min (det v c) (det v d) := by
    rcases min_choice (det v c) (det v d) with e | e
    · exact ⟨c, e.symm⟩
    · exact ⟨d, e.symm⟩
  let z := (((x.1 : ℝ) + y.1) / 2, ((x.2 : ℝ) + y.2) / 2)
  have ht (p : Z) : 2 * Boundary.turn z (z + pt v) (pt p) =
      ((2 * det v p - det v x - det v y : ℤ) : ℝ) := by
    simp only [Boundary.turn_eq, Boundary.term, z, pt, realPt, det, Prod.fst_add, Prod.snd_add]
    push_cast
    ring
  have lo (p : Z) (hp : det v p ≤ max (det v a) (det v b)) :
      0 < Boundary.turn (z + pt v) z (pt p) := by
    have hn : 2 * det v p - det v x - det v y < 0 := by omega
    rw [Boundary.turn_cycle, Boundary.turn_swap]
    linarith only [ht p, (Int.cast_lt_zero (R := ℝ)).mpr hn]
  have hi (p : Z) (hp : min (det v c) (det v d) ≤ det v p) :
      0 < Boundary.turn z (z + pt v) (pt p) := by
    have hn : 0 < 2 * det v p - det v x - det v y := by omega
    linarith only [ht p, (Int.cast_pos (R := ℝ)).mpr hn]
  exact Boundary.separated_segments (p := (z + pt v, z)) (e := (pt a, pt b)) (f := (pt c, pt d))
    ⟨lo a (le_max_left _ _), lo b (le_max_right _ _)⟩
    ⟨hi c (min_le_left _ _), hi d (min_le_right _ _)⟩

private theorem overlap (h : ∀ v, Box R v → ¬ Cut v a b c d) (hv : Box R v) :
    ∃ p ∈ trace (a, b), ∃ q ∈ trace (c, d), level v p = level v q := by
  have h₁ := h v hv
  have h₂ := h (-v) (by simpa [Box] using hv)
  have ho : (level v '' trace (a, b) ∩ level v '' trace (c, d)).Nonempty := by
    rw [shadow, shadow, Set.Icc_inter_Icc, Set.nonempty_Icc, sup_le_iff, le_inf_iff, le_inf_iff]
    simp only [Cut, det, Prod.fst_neg, Prod.snd_neg, neg_mul] at h₁ h₂
    simp only [det, Int.cast_le]
    omega
  obtain ⟨_, ⟨p, hp, rfl⟩, q, hq, eq⟩ := ho
  exact ⟨p, hp, q, hq, eq.symm⟩

private theorem constant {p : ℝ × ℝ} (hp : p ∈ trace (a, b)) (h : det v (b - a) = 0) :
    level v p = level v (pt a) := by
  have he : det v b = det v a := by
    rw [← sub_eq_zero]
    convert h using 1
    simp only [det, Prod.fst_sub, Prod.snd_sub]
    ring
  have h₁ := Set.mem_image_of_mem (level v) hp
  have h₂ := Set.mem_image_of_mem (level v) (show pt a ∈ trace (a, b) from left_mem_segment _ _ _)
  rw [shadow, he, min_self, max_self] at h₁ h₂
  exact le_antisymm (h₁.2.trans h₂.1) (h₂.2.trans h₁.1)

private theorem independent {p q : ℝ × ℝ} (hu : level u p = level u q)
    (hv : level v p = level v q) (hne : det u v ≠ 0) : p = q := by
  have hd : (u.1 : ℝ) * v.2 - (u.2 : ℝ) * v.1 ≠ 0 := by exact_mod_cast hne
  change ↑u.1 * p.2 - ↑u.2 * p.1 = ↑u.1 * q.2 - ↑u.2 * q.1 at hu
  change ↑v.1 * p.2 - ↑v.2 * p.1 = ↑v.1 * q.2 - ↑v.2 * q.1 at hv
  apply Prod.ext <;> apply mul_left_cancel₀ hd
  · linear_combination (v.1 : ℝ) * hu - (u.1 : ℝ) * hv
  · linear_combination (v.2 : ℝ) * hu - (u.2 : ℝ) * hv

private theorem self_det (u : Z) : det u u = 0 := by unfold det; ring

/-- Two disjoint integer segments in the box of radius `R`, the first
nondegenerate, have a strict determinant cut with vector in the box of
radius `2R`. -/
theorem cut_of_disjoint (ha : Box R a) (hb : Box R b) (hc : Box R c) (hd : Box R d)
    (hne : a ≠ b) (hs : Disjoint (trace (a, b)) (trace (c, d))) :
    ∃ v, Box (R + R) v ∧ Cut v a b c d := by
  by_contra! h
  obtain ⟨p, hp, q, hq, he⟩ := overlap h (hb.sub ha)
  have h₁ := constant hp (self_det (b - a))
  by_cases hpar : det (b - a) (d - c) = 0
  · let w := b - a
    have hw : w ≠ 0 := sub_ne_zero.mpr hne.symm
    have hw' : det w (-w.2, w.1) ≠ 0 := by
      change w.1 * w.1 - w.2 * -w.2 ≠ 0
      intro hz
      apply hw
      ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;>
        nlinarith only [hz, sq_nonneg w.1, sq_nonneg w.2]
    have hw'' := hb.sub ha
    obtain ⟨x, hx, y, hy, hxy⟩ := overlap h (v := (-w.2, w.1))
      ⟨by rw [abs_neg]; exact hw''.2, hw''.1⟩
    have eq : level w x = level w y :=
      (constant hx (self_det w)).trans (h₁.symm.trans (he.trans
        ((constant hq hpar).trans (constant hy hpar).symm)))
    exact Set.disjoint_left.mp hs hx ((independent eq hxy hw').symm ▸ hy)
  obtain ⟨x, hx, y, hy, hxy⟩ := overlap h (hd.sub hc)
  have eq : level (b - a) x = level (b - a) q :=
    (constant hx (self_det _)).trans (h₁.symm.trans he)
  have eq' := hxy.trans ((constant hy (self_det _)).trans (constant hq (self_det _)).symm)
  exact Set.disjoint_left.mp hs hx ((independent eq eq' hpar).symm ▸ hq)

open GapEstimates

private theorem lift_lt {x y : Z} {S t : ℤ} (hv : Box R v)
    (hx : Box S (x - mul t a)) (hy : Box S (y - mul t b))
    (ht : 4 * (R * S) < t) (hab : det v a < det v b) : det v x < det v y := by
  have err {p q : Z} (hp : Box S (p - mul t q)) :
      |det v p - t * det v q| ≤ 2 * (R * S) := by
    convert hv.area hp using 2
    simp only [det, mul, stretch, Prod.fst_sub, Prod.snd_sub]
    ring
  have ht' := mul_le_mul_of_nonneg_left (show 1 ≤ det v b - det v a by omega)
    (show 0 ≤ t by have := (abs_nonneg _).trans (err hx); omega)
  rw [mul_sub] at ht'
  have hx' := abs_le.mp (err hx)
  have hy' := abs_le.mp (err hy)
  omega

variable {m : ℕ}

private theorem coarse_lt (hm : 1000 ≤ m) (hv : Box ((m : ℤ) + m) v)
    (ha : Box (m : ℤ) a) (hb : Box (m : ℤ) b) (h : det v a < det v b) :
    det v (coarse m a) < det v (coarse m b) := by
  have shift {p : Z} (hp : Box (m : ℤ) p) :
      Box ((m : ℤ) ^ 6) (coarse m p - mul ((m : ℤ) ^ 40) p) := by
    rw [coarse, add_sub_cancel_left]
    simpa only [← pow_mul, show 3 * 2 = 6 by decide] using
      momentBox (one_le_pow₀ (by omega)) (index_bound hm hp)
  refine lift_lt hv (shift ha) (shift hb) ?_ h
  have hs := step (n := m) (by omega) (show 7 < 40 by decide)
  rw [add_mul, ← pow_succ', show 6 + 1 = 7 by decide]
  have : 0 < (m : ℤ) ^ 7 := by positivity
  omega

/-- Disjoint grid traces in the box of radius `m ≥ 1000`, with the first
nondegenerate, stay disjoint after the coarse shift. -/
theorem coarse_disjoint (hm : 1000 ≤ m) (ha : Box (m : ℤ) a) (hb : Box (m : ℤ) b)
    (hc : Box (m : ℤ) c) (hd : Box (m : ℤ) d) (hne : a ≠ b)
    (hs : Disjoint (trace (a, b)) (trace (c, d))) :
    Disjoint (trace (coarse m a, coarse m b)) (trace (coarse m c, coarse m d)) := by
  obtain ⟨v, hv, h⟩ := cut_of_disjoint ha hb hc hd hne hs
  exact Cut.disjoint (v := v) ⟨coarse_lt hm hv ha hc h.1, coarse_lt hm hv ha hd h.2.1,
    coarse_lt hm hv hb hc h.2.2.1, coarse_lt hm hv hb hd h.2.2.2⟩

/-- On the grid of radius `m ≥ 1000`, distinct points have distinct coarse images. -/
theorem coarse_ne (hm : 1000 ≤ m) (ha : Box (m : ℤ) a) (hb : Box (m : ℤ) b)
    (hne : a ≠ b) : coarse m a ≠ coarse m b := by
  by_contra eq
  have same (v : Z) (hv : Box ((m : ℤ) + m) v) : det v a = det v b := by
    rcases lt_trichotomy (det v a) (det v b) with h | h | h
    · exact ((coarse_lt hm hv ha hb h).ne (congrArg (det v) eq)).elim
    · exact h
    · exact ((coarse_lt hm hv hb ha h).ne (congrArg (det v) eq.symm)).elim
  apply hne
  have h₁ := same (0, 1) (by norm_num [Box]; omega)
  have h₂ := same (1, 0) (by norm_num [Box]; omega)
  simp only [det, zero_mul, one_mul, zero_sub, neg_inj, sub_zero] at h₁ h₂
  exact Prod.ext h₁ h₂

/-- A strict projection comparison at the site scale or, within one site,
at the port offset scale. -/
def Before (m : ℕ) (v : Z) (p q : Mark) : Prop :=
  det v (coarse m p.x) < det v (coarse m q.x) ∨
    (p.x = q.x ∧ det v p.p.offset < det v q.p.offset)

variable {p q r s : Mark}

private theorem twin_lt (hm : 1000 ≤ m) (hv : Box (scale m ^ 6) v)
    (hp : Small m p) (hq : Small m q) (h : Before m v p q) (i j : Bool) :
    det v (twin m p i) < det v (twin m q j) := by
  have hn := scale_ge hm
  rcases h with h | ⟨he, h⟩
  · refine lift_lt hv (from_site hm hp i) (from_site hm hq j) ?_ h
    rw [← pow_add]
    have hs := step hn (show 6 + 645 < 700 by decide)
    have : 0 < scale m ^ (6 + 645) := by positivity
    omega
  let z := mul (scale m ^ 700) (coarse m p.x)
  have hx := from_offset hm hp i
  have hy := from_offset hm hq j
  rw [← sub_sub] at hx hy
  rw [← he] at hy
  have ht : 4 * (scale m ^ 6 * scale m ^ 503) < scale m ^ 640 := by
    rw [← pow_add]
    have hs := step hn (show 6 + 503 < 640 by decide)
    have : 0 < scale m ^ (6 + 503) := by positivity
    omega
  have hl : det v (twin m p i - z) < det v (twin m q j - z) := lift_lt hv hx hy ht h
  simp only [det, Prod.fst_sub, Prod.snd_sub, mul_sub] at hl ⊢
  omega

/-- Every segment joining a twin of `p` to a twin of `q` misses every
segment joining a twin of `r` to a twin of `s` at grid bound `m`. -/
def ClearOf (m : ℕ) (p q r s : Mark) : Prop :=
  ∀ i j k l, Disjoint (trace (twin m p i, twin m q j)) (trace (twin m r k, twin m s l))

/-- For four small marks at grid bound `m ≥ 1000`, a projection vector of
radius at most `(scale m)^6` ordering both first marks before both last
marks by site or offset separates all their twin segments. -/
theorem clear_of_before (hm : 1000 ≤ m) (hv : Box (scale m ^ 6) v)
    (hp : Small m p) (hq : Small m q) (hr : Small m r) (hs : Small m s)
    (h₁ : Before m v p r) (h₂ : Before m v p s)
    (h₃ : Before m v q r) (h₄ : Before m v q s) : ClearOf m p q r s :=
  fun i j k l => Cut.disjoint (v := v) ⟨twin_lt hm hv hp hr h₁ i k, twin_lt hm hv hp hs h₂ i l,
    twin_lt hm hv hq hr h₃ j k, twin_lt hm hv hq hs h₄ j l⟩

/-- Swapping the two segments preserves separation of every choice of twins. -/
theorem ClearOf.symm (h : ClearOf m p q r s) : ClearOf m r s p q :=
  fun i j k l => (h k l i j).symm

/-- At grid bound `m ≥ 1000`, disjoint coarse segments of four small
marks give disjoint twin segments, including when either pair of marks
lies at one site. -/
theorem clear_of_coarse (hm : 1000 ≤ m)
    (hp : Small m p) (hq : Small m q) (hr : Small m r) (hs : Small m s)
    (hd : Disjoint (trace (coarse m p.x, coarse m q.x)) (trace (coarse m r.x, coarse m s.x))) :
    ClearOf m p q r s := by
  have hn := scale_ge hm
  have hle : scale m / 10 + scale m / 10 ≤ scale m ^ 6 := by
    have := le_self_pow₀ (a := scale m) (by omega) (show 6 ≠ 0 by decide)
    omega
  have lift {p q r s : Mark} (hp : Small m p) (hq : Small m q) (hr : Small m r) (hs : Small m s)
      (hne : coarse m p.x ≠ coarse m q.x)
      (hd : Disjoint (trace (coarse m p.x, coarse m q.x)) (trace (coarse m r.x, coarse m s.x))) :
      ClearOf m p q r s := by
    obtain ⟨v, hv, h⟩ := cut_of_disjoint (coarse_bound hm hp.1) (coarse_bound hm hq.1)
      (coarse_bound hm hr.1) (coarse_bound hm hs.1) hne hd
    exact clear_of_before hm (hv.mono hle) hp hq hr hs (.inl h.1) (.inl h.2.1)
      (.inl h.2.2.1) (.inl h.2.2.2)
  by_cases he : coarse m p.x = coarse m q.x
  · by_cases hf : coarse m r.x = coarse m s.x
    · have ne : coarse m p.x ≠ coarse m r.x := fun h =>
        Set.disjoint_left.mp hd (left_mem_segment _ _ _) (h.symm ▸ left_mem_segment _ _ _)
      by_contra h
      have ho (v : Z) (hv : Box (scale m ^ 6) v) :
          level v (pt (coarse m p.x)) = level v (pt (coarse m r.x)) := by
        have no (w : Z) (hw : Box (scale m ^ 6) w) :
            ¬ Cut w (coarse m p.x) (coarse m q.x) (coarse m r.x) (coarse m s.x) :=
          fun h' => h (clear_of_before hm hw hp hq hr hs (.inl h'.1) (.inl h'.2.1)
            (.inl h'.2.2.1) (.inl h'.2.2.2))
        simpa [trace, ← he, ← hf] using overlap no hv
      have h₀ : 1 ≤ scale m ^ 6 := one_le_pow₀ (by omega)
      have hx := independent (ho (1, 0) (by norm_num [Box]; omega))
        (ho (0, 1) (by norm_num [Box]; omega)) (by norm_num [det])
      exact ne (by simpa [pt, realPt, Prod.ext_iff] using hx)
    exact (lift hr hs hp hq hf hd.symm).symm
  exact lift hp hq hr hs he hd

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.StripChain
