/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.OctahedralWinding.PoleIndex
import Mathlib.Tactic

/-!
# The four-dimensional count

On the lower radius face, the interpolation to the reflected vector
component counts the two poles. All other sides miss zero. We compare the
two end counts at a nearby regular target to obtain a signed count of one.
-/

noncomputable section

open Matrix renaming vecCons → put
open Fin renaming tail → rest
open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace MathlibExt.Geometry.OctahedralWinding

variable {a b : Coord 3} {R : ℝ} {f : Coord 4 → Coord 4}

private def flipVec (x : Coord 4) : Coord 4 := put (x 0) (-rest x)

private lemma flip_smooth (x : Coord 4) : ContDiffAt ℝ ∞ flipVec x :=
  smooth_put (by fun_prop) (smooth_rest contDiffAt_id).neg

private lemma flip_zero (x : Coord 4) : flipVec x = 0 ↔ x = 0 := by
  rw [flipVec, Matrix.cons_eq_zero_iff, neg_eq_zero]
  exact ⟨fun h => (Fin.cons_self_tail x).symm.trans (Matrix.cons_eq_zero_iff.mpr h),
    by rintro rfl; exact ⟨rfl, rfl⟩⟩

private lemma flip_det (x : Coord 4) : (fderiv ℝ flipVec x).det = -1 := by
  have h := triangular_det (f := fun x : Coord 3 => -x) (d := 1)
    ((flip_smooth x).differentiableAt (by simp)) (by fun_prop)
    (fun _ => Fin.tail_vecCons _ _) (by simpa [flipVec] using hasDerivAt_id' (x 0))
  rw [h, one_mul]
  change (fderiv ℝ (fun x : Coord 3 => -id x) (rest x)).det = -1
  rw [fderiv_fun_neg, fderiv_id]
  change LinearMap.det (-(LinearMap.id : Coord 3 →ₗ[ℝ] Coord 3)) = _
  rw [← LinearMap.det_toMatrix', map_neg, Matrix.det_neg]
  norm_num

private lemma shifted_flip {y : Coord 4} (x : Coord 4) (hf : DifferentiableAt ℝ f x) :
    (fderiv ℝ (fun z => flipVec (f z - y)) x).det = -(fderiv ℝ f x).det := by
  rw [fderiv_fun_comp x ((flip_smooth _).differentiableAt (by simp)) (hf.sub_const y),
    fderiv_sub_const]
  change LinearMap.det ((fderiv ℝ flipVec (f x - y)).toLinearMap.comp
    (fderiv ℝ f x).toLinearMap) = _
  rw [LinearMap.det_comp]
  change (fderiv ℝ flipVec _).det * _ = _
  rw [flip_det, neg_one_mul]

private lemma missing {g : Coord 4 → Coord 4} {l r : Coord 4}
    (hg : ∀ z ∈ Icc l r, ContDiffAt ℝ ∞ g z) (hn : ∀ z ∈ Icc l r, g z ≠ 0) :
    ∀ᶠ ρ in localized (0 : Coord 4), mass l r ρ g (fun _ => 1) = 0 := by
  filter_upwards [vanishes isCompact_Icc
    (fun z hz => (hg z hz).continuousAt.continuousWithinAt) hn] with ρ hρ
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro z hz
  simp [(hρ z hz).self_of_nhds]

private lemma deform (hab : a ≤ b) (hR : 0 ≤ R) {F : Coord 5 → Coord 4}
    (hf : ∀ z ∈ Icc (put 0 (put 0 a)) (put 1 (put R b)), ContDiffAt ℝ ∞ F z)
    (h : ∀ z ∈ Icc (put 0 (put 0 a)) (put 1 (put R b)),
      EndCoord (put 0 a) (put R b) (rest z) → F z ≠ 0) :
    ∀ᶠ ρ in localized (0 : Coord 4),
      mass (put 0 a) (put R b) ρ (fun x => F (put 1 x)) (fun _ => 1) =
      mass (put 0 a) (put R b) ρ (fun x => F (put 0 x)) (fun _ => 1) := by
  have h0 (t : ℝ) (ht : t = 0 ∨ t = R) :
      ∀ᶠ ρ in localized (0 : Coord 4),
        mass (put 0 a) (put 1 b) ρ (fun x => F (put (x 0) (put t (rest x)))) (fun _ => 1) = 0 := by
    have H (x) (hx : x ∈ Icc (put 0 a) (put 1 b)) :
        put (x 0) (put t (rest x)) ∈ Icc (put 0 (put 0 a)) (put 1 (put R b)) :=
      put_mem.mpr ⟨(split_mem.mp hx).1, put_mem.mpr
        ⟨by rcases ht with rfl | rfl <;> simp [hR], (split_mem.mp hx).2⟩⟩
    exact missing (fun x hx => (hf _ (H x hx)).comp x (smooth_put (by fun_prop)
      (smooth_put contDiffAt_const (smooth_rest contDiffAt_id))))
      (fun x hx => h _ (H x hx) ⟨0, by simpa using ht⟩)
  have hs := sweep hab hR (g := fun _ => 1) hf (fun _ _ => continuousAt_const) (by
    intro z hz he
    obtain ⟨i, hi⟩ := he.resolve_left one_ne_zero
    exact h z hz ⟨i.succ, by simpa [rest] using hi⟩)
  filter_upwards [hs, h0 0 (.inl rfl), h0 R (.inr rfl)] with ρ hρ h₁ h₂
  rwa [h₁, h₂, sub_self, sub_eq_zero] at hρ

variable {φ : Coord 3 → ℝ} {N T : Coord 3 → Coord 3} {p q : Coord 3}

private lemma difference (H : Poles φ N T p q) (hab : a ≤ b) (hR : 0 ≤ R)
    (hp : Icc a b ∈ 𝓝 p) (hq : Icc a b ∈ 𝓝 q)
    (hf : ∀ z ∈ Icc (put 0 a) (put R b), ContDiffAt ℝ ∞ f z)
    (hbase : ∀ x, f (put 0 x) = put (φ x) (N x))
    (hside : ∀ z ∈ Icc (put 0 a) (put R b), z 0 = R ∨ EndCoord a b (rest z) → f z 0 ≠ 0) :
    ∀ᶠ ρ in localized (0 : Coord 4),
      mass (put 0 a) (put R b) ρ (fun x => flipVec (f x)) (fun _ => 1) -
      mass (put 0 a) (put R b) ρ f (fun _ => 1) = -2 := by
  let F (z : Coord 5) := put (f (rest z) 0)
    ((1 - 2 * z 0) • rest (f (rest z)) + (4 * z 0 * (1 - z 0)) • T (rest (rest z)))
  have hF (z) (hz : z ∈ Icc (put 0 (put 0 a)) (put 1 (put R b))) : ContDiffAt ℝ ∞ F z := by
    have hd := (hf _ (split_mem.mp hz).2).comp z (smooth_rest contDiffAt_id)
    have ht := H.tangent.contDiffAt (x := rest (rest z))
    unfold F
    refine smooth_put (contDiffAt_pi.mp hd 0) (ContDiffAt.add ?_ ?_)
    · exact (show ContDiffAt ℝ ∞ (fun z : Coord 5 => 1 - 2 * z 0) z by fun_prop).smul
        (smooth_rest hd)
    · exact (show ContDiffAt ℝ ∞ (fun z : Coord 5 => 4 * z 0 * (1 - z 0)) z by fun_prop).smul
        (ht.comp z (smooth_rest (smooth_rest contDiffAt_id)))
  have hfar (z) (hz : z ∈ Icc (put 0 (put 0 a)) (put 1 (put R b)))
      (h : rest z 0 = R ∨ EndCoord a b (rest (rest z))) : F z ≠ 0 := fun e =>
    hside _ (split_mem.mp hz).2 h (Matrix.cons_eq_zero_iff.mp e).1
  have hs := sweep hab hR (g := fun _ => 1) hF (fun _ _ => continuousAt_const)
    (fun z hz e => hfar z hz (.inr (e.resolve_left one_ne_zero)))
  have hi (x) (hx : x ∈ Icc (put 0 a) (put 1 b)) :
      put (x 0) (put R (rest x)) ∈ Icc (put 0 (put 0 a)) (put 1 (put R b)) :=
    put_mem.mpr ⟨(split_mem.mp hx).1, put_mem.mpr ⟨right_mem_Icc.mpr hR, (split_mem.mp hx).2⟩⟩
  have hh (x : Coord 4) :
      ContDiffAt ℝ ∞ (fun t : Coord 4 => put (t 0) (put R (rest t))) x :=
    smooth_put (by fun_prop) (smooth_put contDiffAt_const (smooth_rest contDiffAt_id))
  have H0 := missing (l := put 0 a) (r := put 1 b)
    (g := fun x => F (put (x 0) (put R (rest x))))
    (fun x hx => by
      have hdiff := hF _ (hi x hx)
      exact ContDiffAt.comp (g := F) x hdiff (hh x))
    (fun x hx => hfar _ (hi x hx) (.inl (by simp)))
  have e0 : (fun x => F (put 0 x)) = f := by funext x; simp [F, put]
  have e1 : (fun x => F (put 1 x)) = fun x => flipVec (f x) := by
    funext x
    norm_num [F, flipVec]
  have eb : (fun x => F (put (x 0) (put 0 (rest x)))) = poleMap φ N T := by
    funext x
    simp [F, hbase, poleMap]
  filter_upwards [hs, H0, pole_mass H hp hq] with ρ hρ h₁ h₂
  rw [e0, e1, eb, h₁, h₂, zero_sub] at hρ
  exact hρ

private lemma boundary_gap (H : Poles φ N T p q)
    (hf : ∀ z ∈ Icc (put 0 a) (put R b), ContDiffAt ℝ ∞ f z)
    (hbase : ∀ x, f (put 0 x) = put (φ x) (N x))
    (hside : ∀ z ∈ Icc (put 0 a) (put R b), z 0 = R ∨ EndCoord a b (rest z) → f z 0 ≠ 0) :
    ∀ᶠ y in 𝓝 (0 : Coord 4), ∀ z ∈ Icc (put 0 a) (put R b),
      EndCoord (put 0 a) (put R b) z → ∀ t ∈ Icc (0 : ℝ) 1, f z - t • y ≠ 0 := by
  have hn (z) (hz : z ∈ Icc (put 0 a) (put R b)) (he : EndCoord (put 0 a) (put R b) z) :
      f z ≠ 0 := by
    intro h
    have hzero : f z 0 = 0 := congrFun h 0
    obtain ⟨i, hi⟩ := he
    cases i using Fin.cases
    · simp only [Matrix.cons_val_zero] at hi
      rcases hi with he | he
      · have e := hbase (rest z)
        rw [← he, put, Fin.cons_self_tail, h] at e
        obtain ⟨hs, hv⟩ := Matrix.cons_eq_zero_iff.mp e.symm
        have hp := H.positive _ hs
        simp [hv] at hp
      exact hside z hz (.inl he) hzero
    · rename_i i
      exact hside z hz (.inr ⟨i, by simpa [rest] using hi⟩) hzero
  have hc := ((isCompact_Icc.inter_right (closed_end (put 0 a) (put R b))).image_of_continuousOn
    (f := f) (fun x hx => (hf x hx.1).continuousAt.continuousWithinAt)).isClosed
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp
    (hc.isOpen_compl.mem_nhds (x := 0) (by rintro ⟨x, hx, e⟩; exact hn x hx.1 hx.2 e))
  filter_upwards [Metric.ball_mem_nhds (0 : Coord 4) hδ] with y hy
  intro z hz he t ht e
  apply hb _ ⟨z, ⟨hz, he⟩, sub_eq_zero.mp e⟩
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
  rw [Metric.mem_ball, dist_zero_right] at hy
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg y) ht.2) hy

/-- For pole data with both poles in the interior of `[a,b]`, let `f` be smooth
at every point of the ordered box `[0,R] × [a,b]`, equal to `(φ,N)` at
radius zero for every spatial point, and have nonzero first component
on the upper radius face and the spatial sides.
For all sufficiently small targets the signed count is one whenever the
fiber in the box is finite, interior and regular. -/
public theorem slice_count (H : Poles φ N T p q) (hab : a ≤ b) (hR : 0 ≤ R)
    (hp : Icc a b ∈ 𝓝 p) (hq : Icc a b ∈ 𝓝 q)
    (hf : ∀ z ∈ Icc (put 0 a) (put R b), ContDiffAt ℝ ∞ f z)
    (hbase : ∀ x, f (put 0 x) = put (φ x) (N x))
    (hside : ∀ z ∈ Icc (put 0 a) (put R b), z 0 = R ∨ EndCoord a b (rest z) → f z 0 ≠ 0) :
    ∀ᶠ y in 𝓝 (0 : Coord 4), ∀ s : Finset (Coord 4),
      (∀ z, z ∈ s ↔ z ∈ Icc (put 0 a) (put R b) ∧ f z = y) →
      (∀ z ∈ s, Icc (put 0 a) (put R b) ∈ 𝓝 z ∧ (fderiv ℝ f z).det ≠ 0) →
      ∑ z ∈ s, jacSign f z = 1 := by
  filter_upwards [boundary_gap H hf hbase hside] with y hy
  intro s hs hr
  let F (z : Coord 5) := f (rest z) - z 0 • y
  have hF (z) (hz : z ∈ Icc (put 0 (put 0 a)) (put 1 (put R b))) : ContDiffAt ℝ ∞ F z :=
    ((hf _ (split_mem.mp hz).2).comp z (smooth_rest contDiffAt_id)).sub (by fun_prop)
  have hne (z) (hz : z ∈ Icc (put 0 (put 0 a)) (put 1 (put R b)))
      (he : EndCoord (put 0 a) (put R b) (rest z)) : F z ≠ 0 :=
    hy _ (split_mem.mp hz).2 he _ (split_mem.mp hz).1
  have ha := deform hab hR hF hne
  have hb := deform hab hR (F := fun z => flipVec (F z))
    (fun z hz => (flip_smooth _).comp z (hF z hz))
    (fun z hz he e => hne z hz he ((flip_zero _).mp e))
  simp only [F, Fin.tail_vecCons, Matrix.cons_val_zero, one_smul, zero_smul, sub_zero] at ha hb
  obtain ⟨t, ht, hm⟩ := regular_mass (f := fun z => f z - y) (y := 0)
    (g := fun _ => 1) (fun z hz => (hf z hz).sub contDiffAt_const)
    (fun _ _ => continuousAt_const) (by
      intro z hz _ he
      obtain ⟨hi, hd⟩ := hr z ((hs z).mpr ⟨hz, sub_eq_zero.mp he⟩)
      exact ⟨hi, zero_lt_one, by rwa [fderiv_sub_const]⟩)
  obtain ⟨u, hu, hn⟩ := regular_mass (f := fun z => flipVec (f z - y)) (y := 0)
    (g := fun _ => 1) (a := put 0 a) (b := put R b)
    (fun z hz => (flip_smooth _).comp z ((hf z hz).sub contDiffAt_const))
    (fun _ _ => continuousAt_const) (by
      intro z hz _ he
      obtain ⟨hi, hd⟩ := hr z ((hs z).mpr ⟨hz, sub_eq_zero.mp ((flip_zero _).mp he)⟩)
      refine ⟨hi, zero_lt_one, ?_⟩
      rw [shifted_flip z ((hf _ hz).differentiableAt (by simp))]
      exact neg_ne_zero.mpr hd)
  have ht' : t = s := by ext z; rw [ht, hs]; simp [sub_eq_zero]
  have hu' : u = s := by ext z; rw [hu, hs, flip_zero]; simp [sub_eq_zero]
  have hsum : ∑ z ∈ s, jacSign (fun z => flipVec (f z - y)) z = -∑ z ∈ s, jacSign f z := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro z hz
    have hd := shifted_flip (y := y) z ((hf z ((hs z).mp hz).1).differentiableAt (by simp))
    rcases (hr z hz).2.lt_or_gt with hl | hl
    · simp [jacSign, hd, hl, hl.not_gt]
    · simp [jacSign, hd, hl, hl.not_gt]
  rw [ht'] at hm
  rw [hu'] at hn
  simp only [hsum, Int.cast_neg] at hn
  have hsum' : (∑ z ∈ s, jacSign (fun z => f z - y) z) = ∑ z ∈ s, jacSign f z := by
    simp only [jacSign, fderiv_sub_const]
  simp only [hsum'] at hm
  obtain ⟨ρ, hρ, h₁, h₂, h₃, h₄⟩ :=
    ((difference H hab hR hp hq hf hbase hside).and (ha.and (hb.and (hm.and hn)))).exists
  rw [← h₁, ← h₂, h₃, h₄] at hρ
  exact_mod_cast (show (↑(∑ z ∈ s, jacSign f z) : ℝ) = 1 by linarith)

end MathlibExt.Geometry.OctahedralWinding
