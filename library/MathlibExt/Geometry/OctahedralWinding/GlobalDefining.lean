/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.OctahedralWinding.SignedRoot
import MathlibExt.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic

/-!
# Global defining functions and vector fields

Use a common cutoff to choose a signed root and extend a vector field.
The complement of a closed ball is connected in dimension three, so
the sign can be fixed at infinity. A rational function gives the required
one-sided bound while preserving the zero set and regularity there.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace MathlibExt.Geometry.OctahedralWinding

private lemma far_sign {K : Set (Coord 3)} (hc : IsCompact K) {t : Coord 3 → ℝ}
    (ht : Continuous t) (hk : ∀ x ∉ K, t x ^ 2 = 1) :
    ∃ ε R : ℝ, ε ≠ 0 ∧ 0 < R ∧ ∀ x, R ≤ ‖x‖ → ε * t x = 1 := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hc.isBounded
  have hrank : 1 < Module.rank ℝ (Coord 3) :=
    Module.one_lt_rank_of_one_lt_finrank (by norm_num [Coord])
  have h := isConnected_compl_closedBall hrank 0 r
  obtain ⟨y, hy⟩ := h.nonempty
  have hs (x) (hx : x ∈ (Metric.closedBall (0 : Coord 3) r)ᶜ) : t x ^ 2 = 1 :=
    hk x (fun hm => hx (hr hm))
  have hn (x) (hx : x ∈ (Metric.closedBall (0 : Coord 3) r)ᶜ) : t x ≠ 0 := by
    intro he
    simpa [he] using hs x hx
  refine ⟨t y, |r| + 1, hn y hy, by positivity, ?_⟩
  intro x hx
  have hx' : x ∈ (Metric.closedBall (0 : Coord 3) r)ᶜ := by
    simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
    linarith [le_abs_self r]
  have he : t x = t y := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((hs x hx').trans (hs y hy).symm) with he | he
    · exact he
    rcases le_total (t x) (t y) with hl | hl
    · obtain ⟨z, hz, ez⟩ := h.isPreconnected.intermediate_value hx' hy ht.continuousOn
        (show 0 ∈ Icc (t x) (t y) from ⟨by linarith, by linarith⟩)
      exact (hn z hz ez).elim
    · obtain ⟨z, hz, ez⟩ := h.isPreconnected.intermediate_value hy hx' ht.continuousOn
        (show 0 ∈ Icc (t y) (t x) from ⟨by linarith, by linarith⟩)
      exact (hn z hz ez).elim
  rw [he, ← sq, hs y hy]

/-- Given a compact set cut out by a smooth function `d` in an open
neighborhood and a vector field smooth there, obtain a global smooth
field agreeing on the compact set and a global smooth defining function.
It is bounded below by `-1/2`, equals one outside an open sup-norm ball
of positive radius, and has differential a nonzero multiple of that of
`d` at each zero. The cutoff uses `exists_contDiff_support_eq_eq_one_iff`. -/
public theorem global_defining {S U : Set (Coord 3)} {d : Coord 3 → ℝ}
    {V : Coord 3 → Coord 3} (hs : IsCompact S) (ho : IsOpen U) (hu : S ⊆ U)
    (hd : ∀ x ∈ U, ContDiffAt ℝ ∞ d x) (hz : ∀ x ∈ U, d x = 0 ↔ x ∈ S)
    (hv : ∀ x ∈ U, ContDiffAt ℝ ∞ V x) :
    ∃ (φ : Coord 3 → ℝ) (T : Coord 3 → Coord 3) (R : ℝ),
      ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ T ∧ EqOn T V S ∧
      (∀ x, φ x = 0 ↔ x ∈ S) ∧ (∀ x ∈ S, ∃ c : ℝ, c ≠ 0 ∧
        fderiv ℝ φ x = c • fderiv ℝ d x) ∧
      0 < R ∧ (∀ x, -(1 / 2) ≤ φ x) ∧ ∀ x, R ≤ ‖x‖ → φ x = 1 := by
  obtain ⟨W, hw, hsw, hwu, hc⟩ := exists_open_between_and_isCompact_closure hs ho hu
  obtain ⟨b, hb, _, hbw, hbs⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := ⊤) hw hs.isClosed hsw
  have hout (x) (hx : x ∉ closure W) : b x = 0 := by
    by_contra h
    exact hx (subset_closure (hbw ▸ (show x ∈ Function.support b from h)))
  have h0 (x) (hx : x ∈ U) (h : d x = 0) : b x ≠ 0 := by
    rw [(hbs x).mp ((hz x hx).mp h)]
    exact one_ne_zero
  obtain ⟨t, ht, hlocal, hk⟩ := signed_root ho hc.isClosed hwu hd hb h0 hout
  obtain ⟨ε, R, hε, hR, hfar⟩ := far_sign hc ht.continuous hk
  let a (x) := ε / (1 + (ε * t x - 1) ^ 2)
  have hp (x) : 0 < 1 + (ε * t x - 1) ^ 2 := by positivity
  have ha : ContDiff ℝ ∞ a :=
    contDiff_const.div (by fun_prop) fun x => (hp x).ne'
  have hn (x) : a x ≠ 0 := div_ne_zero hε (hp x).ne'
  refine ⟨a * t, b • V, R, ha.mul ht, ?_, ?_, ?_, ?_, hR, ?_, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ U
    · exact hb.contDiffAt.smul (hv x hx)
    apply (contDiffAt_const (c := (0 : Coord 3))).congr_of_eventuallyEq
    filter_upwards [hc.isClosed.isOpen_compl.mem_nhds (mt (@hwu x) hx)] with y hy
    simp [hout y hy]
  · intro x hx
    simp [(hbs x).mp hx]
  · intro x
    rw [Pi.mul_apply, mul_eq_zero, or_iff_right (hn x)]
    by_cases hx : x ∈ U
    · obtain ⟨q, _, hq, he⟩ := hlocal x hx
      rw [he.eq_of_nhds, mul_eq_zero, or_iff_right hq, hz x hx]
    have ht0 : t x ≠ 0 := by
      intro he
      simpa [he] using hk x (mt (@hwu x) hx)
    exact iff_of_false ht0 (mt (@hu x) hx)
  · intro x hx
    obtain ⟨q, hq, hqn, he⟩ := hlocal x (hu hx)
    refine ⟨a x * q x, mul_ne_zero (hn x) hqn, ?_⟩
    have he' : a * t =ᶠ[𝓝 x] (a * q) * d := by
      filter_upwards [he] with y hy
      simp [hy, mul_assoc]
    rw [he'.fderiv_eq, fderiv_mul (c := a * q)
      ((ha.contDiffAt.mul hq).differentiableAt (by simp))
      ((hd x (hu hx)).differentiableAt (by simp)), (hz x (hu hx)).mpr hx, zero_smul, add_zero]
    rfl
  · intro x
    rw [Pi.mul_apply, show a x * t x = ε * t x / (1 + (ε * t x - 1) ^ 2) by
      unfold a; ring, le_div_iff₀ (hp x)]
    nlinarith [sq_nonneg (ε * t x)]
  · intro x hx
    rw [Pi.mul_apply, show a x * t x = ε * t x / (1 + (ε * t x - 1) ^ 2) by
      unfold a; ring, hfar x hx]
    norm_num

end MathlibExt.Geometry.OctahedralWinding
