/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.OctahedralWinding.SixEvaluations
public import MathlibExt.Geometry.OctahedralWinding.SliceCount
public import MathlibExt.Geometry.OctahedralWinding.AngularObstruction
import Mathlib.Tactic

/-!
# A common zero with positive radius

Enclose the centers in a cube and bound the radius at twice the cube's
half-width. On the sides and the upper face every pair has a sample far
enough away to make its mean positive. On the lower face regularity
excludes zero. If the six samples never vanished together, the signed
count of one would have to be divisible by three.
-/

noncomputable section

open Matrix renaming vecCons → put
open Fin renaming tail → rest
open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace MathlibExt.Geometry.OctahedralWinding

variable {K : ℝ} {φ : Coord 3 → ℝ} {T : Coord 3 → Coord 3} {p q : Coord 3}

private lemma unit_lower {v : Coord 3} (hv : v ⬝ᵥ v = 1) : 1 / 2 < ‖v‖ := by
  by_contra! h
  have h' (i : Fin 3) : v i * v i ≤ 1 / 4 := by
    have h1 := (norm_le_pi_norm v i).trans h
    rw [Real.norm_eq_abs, abs_le] at h1
    nlinarith [h1.1, h1.2]
  rw [dotProduct, Fin.sum_univ_three] at hv
  linarith [h' 0, h' 1, h' 2]

private lemma pair_far (hK : 0 < K) (z : Coord 4)
    (hz : z 0 = 2 * K ∨ EndCoord (fun _ => -K) (fun _ => K) (rest z))
    {v : Coord 3} (hv : v ⬝ᵥ v = 1) :
    K ≤ ‖rest z + z 0 • v‖ ∨ K ≤ ‖rest z - z 0 • v‖ := by
  by_contra! h
  rcases hz with hz | ⟨i, hi⟩
  · have h' := (norm_sub_le (rest z + z 0 • v) (rest z - z 0 • v)).trans_lt
      (add_lt_add h.1 h.2)
    rw [show (rest z + z 0 • v) - (rest z - z 0 • v) = (2 * z 0) • v by module,
      norm_smul, hz, Real.norm_eq_abs, abs_of_pos (by positivity)] at h'
    nlinarith [unit_lower hv]
  · have h' := (norm_add_le (rest z + z 0 • v) (rest z - z 0 • v)).trans_lt
      (add_lt_add h.1 h.2)
    rw [show (rest z + z 0 • v) + (rest z - z 0 • v) = (2 : ℝ) • rest z by module,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)] at h'
    have ht := norm_le_pi_norm (rest z) i
    rw [Real.norm_eq_abs, abs_le] at ht
    rcases hi with hi | hi <;> linarith [ht.1, ht.2]

private lemma side_ne (hK : 0 < K) (hl : ∀ x, -(1 / 2) ≤ φ x)
    (hf : ∀ x, K ≤ ‖x‖ → 1 ≤ φ x) {e : Fin 3 → Coord 3} (he : IsFrame e) (z : Coord 4)
    (hz : z 0 = 2 * K ∨ EndCoord (fun _ => -K) (fun _ => K) (rest z)) :
    balance φ e z 0 ≠ 0 := by
  rw [balance, Matrix.cons_val_zero]
  apply ne_of_gt
  apply div_pos _ (by norm_num)
  refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
  unfold pairMean
  have h : e i ⬝ᵥ e i = 1 := by simp [he i]
  rcases pair_far hK z hz h with h | h
  · linarith [hf _ h, hl (rest z - z 0 • e i)]
  · linarith [hf _ h, hl (rest z + z 0 • e i)]

private lemma inside (hf : ∀ x, K ≤ ‖x‖ → 1 ≤ φ x) (x : Coord 3) (hx : φ x = 0) :
    Icc (fun _ => -K) (fun _ => K) ∈ 𝓝 x := by
  have h : ‖x‖ < K := lt_of_not_ge fun h => by linarith [hf x h]
  have ha (i : Fin 3) : -K < x i ∧ x i < K := by
    simpa [Real.norm_eq_abs, abs_lt] using (norm_le_pi_norm x i).trans_lt h
  apply box_nhds
  · exact ⟨fun i => (ha i).1.le, fun i => (ha i).2.le⟩
  · rintro ⟨i, hi | hi⟩
    · exact (ha i).1.ne' hi
    · exact (ha i).2.ne hi

private lemma base_ne (H : Poles φ (components φ) T p q) {e : Fin 3 → Coord 3}
    (he : IsFrame e) (z : Coord 4) (hz : z 0 = 0) : balance φ e z ≠ 0 := by
  intro h
  have hb := balance_zero φ he (rest z)
  rw [← hz, put, Fin.cons_self_tail, h] at hb
  obtain ⟨ha, hv⟩ := Matrix.cons_eq_zero_iff.mp hb.symm
  have hp := H.positive _ ha
  simp [hv] at hp

/-- A smooth function with the two-pole data for its differential,
bounded below by `-1 / 2` and at least one outside the open sup-norm ball
of positive radius `K`, vanishes at the six ends of three orthogonal
diameters of a common positive length. -/
public theorem sample_zeros (H : Poles φ (components φ) T p q) (hK : 0 < K)
    (hl : ∀ x, -(1 / 2) ≤ φ x) (hf : ∀ x, K ≤ ‖x‖ → 1 ≤ φ x) :
    ∃ (x : Coord 3) (r : ℝ) (e : Fin 3 → Coord 3), 0 < r ∧ IsFrame e ∧
      ∀ i, φ (x + r • e i) = 0 ∧ φ (x - r • e i) = 0 := by
  let a : Coord 3 := fun _ => -K
  let b : Coord 3 := fun _ => K
  have hab : a ≤ b := fun _ => neg_le_self hK.le
  have hR : 0 ≤ 2 * K := by positivity
  have hbox : put 0 a ≤ put (2 * K) b :=
    (put_mem.mpr ⟨left_mem_Icc.mpr hR, left_mem_Icc.mpr hab⟩).2
  have hcount := slice_count H hab hR
    (inside hf p ((H.zeros p).mpr (.inl rfl)).1) (inside hf q ((H.zeros q).mpr (.inr rfl)).1)
    (f := balance φ (frame 1 0))
    (fun _ _ => smooth_balance H.scalar contDiffAt_id (fun _ => contDiffAt_const))
    (balance_zero φ (frame_orthogonal 1 0))
    (fun z _ => side_ne hK hl hf (frame_orthogonal 1 0) z)
  let E (z : Coord 6) := frame (z 0) (rest z 0)
  let B (z : Coord 6) := balance φ (E z) (rest (rest z))
  let Z (z : Coord 6) := disparity φ (E z) (rest (rest z))
  have hE (z : Coord 6) (i) : ContDiffAt ℝ ∞ (fun t => E t i) z :=
    frame_smooth (by fun_prop) (by fun_prop) i
  have hB (z) : ContDiffAt ℝ ∞ B z :=
    smooth_balance H.scalar (smooth_rest (smooth_rest contDiffAt_id)) (hE z)
  have hZ (z) : ContDiffAt ℝ ∞ Z z :=
    smooth_disparity H.scalar (smooth_rest (smooth_rest contDiffAt_id)) (hE z)
  by_contra h
  have hn (z) (hz : z ∈ cylinder (put 0 a) (put (2 * K) b))
      (hd : Z z = 0 ∨ EndCoord (put 0 a) (put (2 * K) b) (rest (rest z))) : B z ≠ 0 := by
    intro hb
    let u := rest (rest z)
    have he : IsFrame (E z) := frame_orthogonal _ _
    have hr : 0 < u 0 := lt_of_le_of_ne (split_mem.mp (mem_cylinder.mp hz).2.2).1.1
      fun eq => base_ne H he u eq.symm hb
    have hs (hs : u 0 = 2 * K ∨ EndCoord a b (rest u)) : False :=
      side_ne hK hl hf he u hs (congrFun hb 0)
    rcases hd with hd | ⟨i, hi⟩
    · exact h ⟨rest u, u 0, E z, hr, he, zeros_of_samples H.scalar he u hb hd⟩
    cases i using Fin.cases
    · simp only [Matrix.cons_val_zero] at hi
      exact hs (.inl (hi.resolve_left hr.ne'))
    · rename_i i
      exact hs (.inr ⟨i, by simpa [u, rest] using hi⟩)
  obtain ⟨y, hy, t, ht, hr, hd⟩ := cyclic_divisibility hbox
    (fun z _ => hB z) (fun z _ => hZ z) (fun h x => by simp [B, Z, E, frame_period])
    (fun s x => by simpa only [B, Z, E, Fin.tail_vecCons, Matrix.cons_val_zero] using
      samples_shift φ s x)
    (f := balance φ (frame 1 0)) (w := disparity φ (frame 1 0))
    (fun s x => by simp [B, Z, E, frame_end]) hn hcount
  rw [hy t ht hr] at hd
  norm_num at hd

end MathlibExt.Geometry.OctahedralWinding
