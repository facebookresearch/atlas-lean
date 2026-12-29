/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Knot.CappedArc.Families
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Uniform scales for cutting an embedded loop

First choose a window on which any two tangents make an acute angle.
Choose a short parameter gap so that the corresponding arcs are small
compared to separation outside the window. Only then choose the radius
of the balls used to trim the arcs and chords.
-/

@[expose] public section

namespace MathlibExt.Topology.Knot.CappedArc

open MathlibExt.Geometry.Euclidean.Ropelength
open MathlibExt.Topology.Knot.Euclidean
open Set Filter _root_.Topology
open scoped ContDiff RealInnerProductSpace

variable {f : ℝ → R3}

private theorem uniform_diagonal {g : ℝ → R3} (hc : Continuous g)
    (hp : Function.Periodic g 1) {P : R3 → R3 → Prop}
    (ho : IsOpen {z : R3 × R3 | P z.1 z.2}) (h : ∀ x, P (g x) (g x)) :
    ∃ d : ℝ, 0 < d ∧ ∀ x y : ℝ, |y - x| < d → P (g x) (g y) := by
  have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ Icc (0 : ℝ) 1, P (g x) (g (x + t)) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro x _
    have c : Continuous (fun z : ℝ × ℝ => (g z.2, g (z.2 + z.1))) := by fun_prop
    exact (c.tendsto (0, x)).eventually_mem (ho.mem_nhds (by simpa using h x))
  obtain ⟨d, hd, hsub⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨d, hd, fun x y hy => ?_⟩
  obtain ⟨k, hk, _⟩ := existsUnique_sub_zsmul_mem_Ico zero_lt_one x 0
  rw [zero_add] at hk
  have hxy := hsub (show y - x ∈ Metric.ball 0 d by simpa [Real.dist_eq] using hy)
    _ (Ico_subset_Icc_self hk)
  rwa [show x - k • (1 : ℝ) + (y - x) = y - k • (1 : ℝ) by abel,
    hp.sub_zsmul_eq, hp.sub_zsmul_eq] at hxy

private theorem separation (hf : Loop f) {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 2) :
    ∃ r : ℝ, 0 < r ∧ ∀ x y, x + d ≤ y → y ≤ x + 1 - d → 4 * r ≤ dist (f x) (f y) := by
  let K := Icc ((0, d) : ℝ × ℝ) (1, 1 - d)
  have hn : K.Nonempty := nonempty_Icc.mpr ⟨zero_le_one, by dsimp; linarith⟩
  let D := fun p : ℝ × ℝ => dist (f p.1) (f (p.1 + p.2))
  have h := hf.continuous
  have hc : Continuous D := by unfold D; fun_prop
  obtain ⟨⟨x, t⟩, ht, hmin⟩ := isCompact_Icc.exists_isMinOn hn hc.continuousOn
  have ht₁ : d ≤ t := ht.1.2
  have ht₂ : t ≤ 1 - d := ht.2.2
  have hx : 0 < D (x, t) := dist_pos.mpr (hf.simple x (x + t) (by linarith) (by linarith))
  refine ⟨D (x, t) / 4, by positivity, fun a b ha hb => ?_⟩
  obtain ⟨k, hk, _⟩ := existsUnique_sub_zsmul_mem_Ico zero_lt_one a 0
  rw [zero_add] at hk
  have hz : (a - k • (1 : ℝ), b - a) ∈ K :=
    ⟨⟨hk.1, by dsimp; linarith⟩, ⟨hk.2.le, by dsimp; linarith⟩⟩
  have he := hmin hz
  change D (x, t) ≤ dist (f (a - k • (1 : ℝ))) (f (a - k • (1 : ℝ) + (b - a))) at he
  rw [show a - k • (1 : ℝ) + (b - a) = b - k • (1 : ℝ) by abel,
    hf.periodic.sub_zsmul_eq, hf.periodic.sub_zsmul_eq] at he
  linarith

/-- Uniform angle, diameter, and separation estimates for a smooth regular
embedded loop of period one. The two separation estimates use the window
`η` and a quarter of the shorter gap `δ`, respectively. -/
structure Scales (f : ℝ → R3) where
  loop : SmoothLoop f
  η : ℝ
  δ : ℝ
  D : ℝ
  ρ : ℝ
  small : η < 1 / 16
  gap : δ < η / 8
  pos : 0 < δ
  radius : 0 < ρ
  angle : ∀ x y, |y - x| ≤ 4 * η → 0 < ⟪deriv f x, deriv f y⟫
  far : ∀ x y, x + η ≤ y → y ≤ x + 1 - η → 4 * D ≤ dist (f x) (f y)
  close : ∀ x y, |y - x| ≤ 2 * δ → dist (f x) (f y) < D
  sep : ∀ x y, x + δ / 4 ≤ y → y ≤ x + 1 - δ / 4 → 4 * ρ ≤ dist (f x) (f y)

/-- Every smooth regular simple loop `f` of period one admits a choice of cutting scales
`η, δ, D, ρ` satisfying the angle, separation, and size bounds in `Scales f`. -/
theorem SmoothLoop.scales (hf : SmoothLoop f) : Nonempty (Scales f) := by
  have hp : Function.Periodic (deriv f) 1 := by
    intro x
    rw [← deriv_comp_add_const, show (fun t => f (t + 1)) = f from funext hf.periodic]
  obtain ⟨d, hd, ha⟩ := uniform_diagonal (hf.smooth.continuous_deriv (by norm_num)) hp
    (P := fun x y => 0 < ⟪x, y⟫)
    (isOpen_lt continuous_const (continuous_fst.inner continuous_snd))
    (fun x => real_inner_self_pos.mpr (hf.regular x))
  obtain ⟨η, he, he'⟩ := exists_between (show 0 < min (1 / 16 : ℝ) (d / 4) by positivity)
  obtain ⟨he₁, he₂⟩ := lt_min_iff.mp he'
  obtain ⟨D, hD, hfar⟩ := separation hf.loop he (by linarith)
  obtain ⟨w, hw, hclose⟩ := uniform_diagonal hf.smooth.continuous hf.periodic
    (P := fun x y => dist x y < D)
    (isOpen_lt (continuous_fst.dist continuous_snd) continuous_const) (fun _ => by simpa)
  obtain ⟨δ, hg, hg'⟩ := exists_between (show 0 < min (η / 8) (w / 2) by positivity)
  obtain ⟨hg₁, hg₂⟩ := lt_min_iff.mp hg'
  obtain ⟨ρ, hr, hsep⟩ := separation hf.loop (d := δ / 4) (by positivity) (by linarith)
  exact ⟨hf, η, δ, D, ρ, he₁, hg₁, hg, hr, fun x y h => ha x y (by linarith), hfar,
    fun x y h => hclose x y (by linarith), hsep⟩

namespace Scales

variable (s : Scales f)

/-- For any cutting scales `s`, the parameter window `s.η` is positive. -/
theorem window_pos : 0 < s.η := by linarith [s.gap, s.pos]

/-- For any cutting scales `s`, the gap `s.δ` is less than half a period. -/
theorem gap_lt : s.δ < 1 / 2 := by linarith [s.gap, s.small]

/-- For any cutting scales `s`, four times the exit radius `s.ρ` is strictly less than `s.D`. -/
theorem diameter : 4 * s.ρ < s.D :=
  (s.sep 0 s.δ (by linarith [s.pos]) (by linarith [s.gap_lt])).trans_lt
    (s.close 0 s.δ (by rw [abs_le]; constructor <;> linarith [s.pos]))

include s in
/-- For a loop equipped with cutting scales, `ContDiff.differentiable` and
`DifferentiableAt.hasDerivAt` give its velocity at every parameter. -/
theorem velocity (x : ℝ) : HasDerivAt f (deriv f x) x :=
  (s.loop.smooth.differentiable (by norm_num) x).hasDerivAt

/-- For cutting scales `s` and `t - 4 * s.η ≤ a < b ≤ t + 4 * s.η`, the velocity at `t` has
positive inner product with the chord `f b - f a`. -/
theorem chord {a b t : ℝ} (hab : a < b) (hl : t - 4 * s.η ≤ a) (hr : b ≤ t + 4 * s.η) :
    0 < ⟪deriv f t, f b - f a⟫ := by
  let g := fun x => ⟪deriv f t, f x⟫
  have hd (x) : HasDerivAt g ⟪deriv f t, deriv f x⟫ x := by
    simpa [g] using (hasDerivAt_const x (deriv f t)).inner ℝ (s.velocity x)
  have hm : StrictMonoOn g (Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun x _ =>
      (hd x).continuousAt.continuousWithinAt) ?_
    intro x hx
    rw [(hd x).deriv]
    obtain ⟨h, k⟩ := interior_subset hx
    exact s.angle t x (by rw [abs_le]; constructor <;> linarith)
  rw [inner_sub_right]
  exact sub_pos.mpr (hm (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab)

end Scales

end MathlibExt.Topology.Knot.CappedArc
