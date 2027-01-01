/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.TorusCollapse.EnergySupport
public import MathlibExt.Geometry.TorusCollapse.SupportChord
import Mathlib.Tactic.Linarith

/-!
# Comparing two segments from a common point

Use the upper support at each time of the second segment, with a
minimizing segment from the first endpoint. At time zero reverse the
first segment to obtain the required initial derivative.
-/

namespace MathlibExt.Geometry.TorusCollapse.SmoothMetric

local notation "∞" => ((⊤ : ENat) : WithTop ENat)
local notation "I" => Set.Icc (0 : ℝ) 1

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {G : SmoothMetric V} {B : ℝ} {X Y : ℝ → V} {o x y : V}

private theorem reverse_deriv (hx : G.Segment X o x) :
    deriv (fun s => X (1 - s)) = fun s => -deriv X (1 - s) := by
  funext s
  have h := (hx.smooth.differentiable (by simp) (1 - s)).hasDerivAt.scomp s
    ((hasDerivAt_id' s).const_sub 1)
  simpa [Function.comp_def] using h.deriv

/-- In finite dimensions under uniform metric bounds, reversing a
segment gives a segment in the other direction. -/
public theorem Segment.reverse [FiniteDimensional ℝ V] (hx : G.Segment X o x)
    (h : G.Bounds B) : G.Segment (fun s => X (1 - s)) x o := by
  have ht (s : ℝ) (hs : s ∈ I) : 1 - s ∈ I := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨⟨hx.smooth.comp (by fun_prop), fun s hs => ?_⟩, by simpa using hx.finish,
    by simpa using hx.start, fun s hs => ?_⟩
  · have hd := ((hx.parallel _ (ht s hs)).scomp s ((hasDerivAt_id' s).const_sub 1)).neg
    rw [reverse_deriv hx]
    simpa [Function.comp_def] using! hd
  · rw [reverse_deriv hx, h.symm x o]
    simpa [sq] using hx.speed _ (ht s hs)

/-- A segment of length `d` covers distance at most `(b-a)d` from
time `a` to time `b` for `0 ≤ a ≤ b ≤ 1`, under uniform metric bounds. -/
public theorem Segment.travel (hx : G.Segment X o x) (h : G.Bounds B) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    G.distance (X a) (X b) ≤ (b - a) * G.distance o x :=
  h.distance_speed hx.smooth hab (G.distance_nonneg _ _)
    fun t ht => (hx.speed t ⟨ha.trans ht.1, ht.2.trans hb⟩).le

private theorem shift (hy : G.Segment Y o y) {t : ℝ} (ht : t ∈ I) :
    let Z := fun s => Y (t + s)
    HasDerivAt (deriv Z) (-G.gamma (Z 0) (deriv Z 0) (deriv Z 0)) 0 ∧
      G.sq (Z 0) (deriv Z 0) = G.distance o y ^ 2 := by
  have he : deriv (fun s => Y (t + s)) = fun s => deriv Y (t + s) := by
    funext s
    have h := (hy.smooth.differentiable (by simp) (t + s)).hasDerivAt.scomp s
      ((hasDerivAt_id' s).const_add t)
    simpa [Function.comp_def] using h.deriv
  dsimp only
  rw [he]
  simp only [add_zero]
  refine ⟨?_, hy.speed _ ht⟩
  have h := (hy.parallel (t + 0) (by simpa using ht)).scomp 0 ((hasDerivAt_id' 0).const_add t)
  simpa [Function.comp_def] using h

variable [FiniteDimensional ℝ V]

private theorem intermediate (h : G.Bounds B) (hk : G.LowerBound) (hy : G.Segment Y o y)
    {r : ℝ} (hr : 0 < r) (hx : G.distance o x ≤ r) (hl : G.distance o y ≤ r)
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ e : ℝ → ℝ, ContDiff ℝ ∞ e ∧ (∀ s, G.distance x (Y (t + s)) ^ 2 ≤ e s) ∧
      e 0 = G.distance x (Y t) ^ 2 ∧
      deriv (deriv e) 0 < 2 * (G.distance o y ^ 2 + 4 * r ^ 4) := by
  let := FiniteDimensional.completeSpace ℝ V
  let Z := fun s => Y (t + s)
  have h₀ : Z 0 = Y t := by simp [Z]
  obtain ⟨W, hw⟩ := h.segment x (Z 0)
  have hd : G.distance x (Z 0) ≤ 2 * r := by
    have he := hy.travel h le_rfl ht.1.le ht.2.le
    rw [hy.start, sub_zero] at he
    rw [h₀]
    linarith only [G.distance_triangle x o (Y t), h.symm x o, hx, he, hl,
      mul_le_of_le_one_left (G.distance_nonneg o y) ht.2.le]
  obtain ⟨ha, hs⟩ := shift hy (Set.Ioo_subset_Icc_self ht)
  obtain ⟨e, he, hu, hc, _, hd'⟩ := energy_support (Y := Z) h hk hw
    (hy.smooth.comp (by fun_prop)) ha hs (pow_le_pow_left₀ (G.distance_nonneg _ _) hl 2) hd
  rw [h₀] at hc
  exact ⟨e, he, hu, hc, by linarith [pow_pos hr 4]⟩

/-- In finite dimensions with uniform bounds and curvature lower
bound, if two segments from `o` have lengths at most `r > 0`, the
squared distance of the endpoints is at most the squared length at
`o` of the difference of initial velocities plus `4r⁴`. -/
public theorem hinge (h : G.Bounds B) (hk : G.LowerBound) (hx : G.Segment X o x)
    (hy : G.Segment Y o y) {r : ℝ} (hr : 0 < r) (hd : G.distance o x ≤ r)
    (hl : G.distance o y ≤ r) :
    G.distance x y ^ 2 ≤ G.sq o (deriv X 0 - deriv Y 0) + 4 * r ^ 4 := by
  let := FiniteDimensional.completeSpace ℝ V
  have hw : G.Segment (fun s => X (1 - s)) x (Y 0) := by rw [hy.start]; exact hx.reverse h
  have h₀ : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  obtain ⟨e, he, hu, hc, hd', _⟩ := energy_support h hk hw hy.smooth (hy.parallel 0 h₀)
    (hy.speed _ h₀) (pow_le_pow_left₀ (G.distance_nonneg _ _) hl 2)
    (by rw [hy.start, h.symm]; linarith)
  have hs := support_chord (f := fun s => G.distance x (Y s) ^ 2)
    (((h.continuous_distance x).comp hy.smooth.continuous).pow 2).continuousOn
    (intermediate h hk hy hr hd hl) (he.differentiable (by simp) 0) hc hu
  rw [hd', reverse_deriv hx, hy.start, hy.finish, h.symm x o] at hs
  have ha := hx.speed _ h₀
  have hb := hy.speed _ h₀
  rw [hx.start] at ha
  rw [hy.start] at hb
  simp only [sq, sub_self, map_neg, neg_apply, map_sub, sub_apply,
    G.symm o (deriv Y 0) (deriv X 0)] at ha hb hs ⊢
  linarith

end MathlibExt.Geometry.TorusCollapse.SmoothMetric
