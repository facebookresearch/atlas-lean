/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Knot.CappedArc.Families
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-!
# Ellipses and the unit circle

With one axis fixed, the other ranges over the connected complement of
a line. Nearby choices are joined by straight segments avoiding that line.
This permits a smooth ambient comparison for arbitrary independent pairs
of axes in three dimensions.
-/

@[expose] public noncomputable section

namespace MathlibExt.Topology.Knot.CappedArc

open MathlibExt.Geometry.Euclidean.Ropelength
open MathlibExt.Topology.Knot.Euclidean
open Set Filter _root_.Topology
open scoped ContDiff
open Real AffineMap

private def ellipse (x a b : R3) (t : ℝ) :=
  x + (cos (2 * π * t) • a + sin (2 * π * t) • b)

variable {a b c d : R3}

private theorem smooth (x : R3) (h : LinearIndependent ℝ ![a, b]) :
    SmoothLoop (ellipse x a b) := by
  refine ⟨by unfold ellipse; fun_prop, ?_, ?_, ?_⟩
  · intro t
    simp [ellipse, mul_add]
  · intro t e
    have h₁ : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) t := by
      simpa using (hasDerivAt_id' t).const_mul (2 * π)
    have he := ((hasDerivAt_const t x).add
      ((h₁.cos.smul_const a).add (h₁.sin.smul_const b))).deriv
    change deriv (fun s : ℝ => x + (cos (2 * π * s) • a + sin (2 * π * s) • b)) t = 0 at e
    have eq := he.symm.trans e
    rw [zero_add] at eq
    obtain ⟨hs, hc⟩ := LinearIndependent.pair_iff.mp h _ _ eq
    simp only [mul_eq_zero, neg_eq_zero, Real.pi_ne_zero, OfNat.ofNat_ne_zero,
      or_false] at hs hc
    have := Real.sin_sq_add_cos_sq (2 * π * t)
    rw [hs, hc] at this
    norm_num at this
  · intro s t hl hr e
    have eq : (cos (2 * π * t) - cos (2 * π * s)) • a +
        (sin (2 * π * t) - sin (2 * π * s)) • b = 0 := by
      calc
        _ = ellipse x a b t - ellipse x a b s := by unfold ellipse; module
        _ = 0 := sub_eq_zero.mpr e.symm
    obtain ⟨hc, hs⟩ := LinearIndependent.pair_iff.mp h _ _ eq
    have h₀ := mul_lt_mul_of_pos_left hl Real.two_pi_pos
    have h₁ := mul_lt_mul_of_pos_left hr Real.two_pi_pos
    have hk : cos (2 * π * t - 2 * π * s) = 1 := by
      rw [cos_sub, sub_eq_zero.mp hc, sub_eq_zero.mp hs, ← sq, ← sq, cos_sq_add_sin_sq]
    have := (cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos]) (by linarith)).mp hk
    linarith

private theorem move_axis (ha : a ≠ 0) (hb : LinearIndependent ℝ ![a, b])
    (hc : LinearIndependent ℝ ![a, c]) (F : R3 → ℝ → R3)
    (hs : ∀ z, LinearIndependent ℝ ![a, z] → SmoothLoop (F z))
    (he : ∀ z w (r t : ℝ), F (lineMap z w r) t = lineMap (F z t) (F w t) r) :
    Carries (F b) (F c) := by
  let S := Submodule.span ℝ ({a} : Set R3)
  have hd : 1 < Module.finrank ℝ (R3 ⧸ S) := by
    have e := S.finrank_quotient_add_finrank
    rw [show Module.finrank ℝ S = 1 from finrank_span_singleton ha,
      finrank_euclideanSpace_fin] at e
    omega
  have k := (isConnected_compl_of_one_lt_codim
    (Module.one_lt_rank_of_one_lt_finrank hd)).isPreconnected
  have hm (z : R3) : z ∈ (S : Set R3)ᶜ ↔ LinearIndependent ℝ ![a, z] := by
    simp [S, LinearIndependent.pair_iff' ha, Submodule.mem_span_singleton]
  refine k.induction₂ (fun z w => Carries (F z) (F w)) ?_
    (fun _ _ _ _ _ _ => Carries.trans) (fun _ _ _ _ => Carries.symm)
    ((hm b).mpr hb) ((hm c).mpr hc)
  intro z hz
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp
    S.isClosed_of_finiteDimensional.isOpen_compl z hz
  have hz' : z ∈ Metric.ball z ε := Metric.mem_ball_self hε
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hε)] with w hw
  apply carries_lineMap
  intro r hr
  simp only [← he]
  exact hs _ ((hm _).mp (hsub ((convex_ball z ε).lineMap_mem hz' hw hr)))

private theorem common_axis (ha : a ≠ 0) (hc : c ≠ 0) :
    ∃ w : R3, LinearIndependent ℝ ![a, w] ∧ LinearIndependent ℝ ![c, w] := by
  have e : Submodule.span ℝ ({a, c} : Set R3) < ⊤ := by
    apply span_lt_top_of_ncard_lt_finrank (by simp)
    rw [finrank_euclideanSpace_fin]
    exact (ncard_insert_le a {c}).trans_lt (by simp)
  obtain ⟨w, _, hw⟩ := IsConcreteLE.exists_of_lt e
  refine ⟨w, (LinearIndependent.pair_iff' ha).mpr ?_, (LinearIndependent.pair_iff' hc).mpr ?_⟩
  · rintro r rfl
    exact hw (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rintro r rfl
    exact hw (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

private theorem move_second (x : R3) (h : LinearIndependent ℝ ![a, b])
    (k : LinearIndependent ℝ ![a, c]) : Carries (ellipse x a b) (ellipse x a c) := by
  refine move_axis (h.ne_zero 0) h k (ellipse x a) (fun _ => smooth x) ?_
  intro z w r t
  simp only [ellipse, lineMap_apply_module]
  module

private theorem change_frame (x y : R3) (h : LinearIndependent ℝ ![a, b])
    (k : LinearIndependent ℝ ![c, d]) : Carries (ellipse x a b) (ellipse y c d) := by
  have ha : a ≠ 0 := h.ne_zero 0
  have hc : c ≠ 0 := k.ne_zero 0
  obtain ⟨w, haw, hcw⟩ := common_axis ha hc
  have hm : Carries (ellipse x a w) (ellipse x c w) := by
    refine move_axis (a := w) (haw.ne_zero 1) (LinearIndependent.pair_symm_iff.mp haw)
      (LinearIndependent.pair_symm_iff.mp hcw) (fun z => ellipse x z w)
      (fun _ e => smooth x (LinearIndependent.pair_symm_iff.mp e)) ?_
    intro z u r t
    simp only [ellipse, lineMap_apply_module]
    module
  refine (move_second x h haw).trans (hm.trans ((move_second x hcw k).trans ?_))
  apply carries_lineMap
  intro r _
  have he : (fun t => lineMap (ellipse x c d t) (ellipse y c d t) r) =
      ellipse (lineMap x y r) c d := by
    ext1 t
    simp only [ellipse, lineMap_apply_module]
    module
  rw [he]
  exact smooth _ k

private def i : R3 := !₂[1, 0, 0]
private def j : R3 := !₂[0, 1, 0]

private theorem axes : LinearIndependent ℝ ![i, j] := by
  rw [LinearIndependent.pair_iff]
  intro s t e
  constructor
  · simpa [i, j] using congrArg (fun v : R3 => v 0) e
  · simpa [i, j] using congrArg (fun v : R3 => v 1) e

private theorem circle_eq :
    (fun t : ℝ => !₂[cos (2 * π * t), sin (2 * π * t), 0]) = ellipse 0 i j := by
  ext t k
  fin_cases k <;> simp [ellipse, i, j]

/-- The standard circle traversed once in unit time is a smooth regular
simple loop of period one. -/
theorem circle_smooth :
    SmoothLoop (fun t : ℝ => !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t), 0]) := by
  rw [circle_eq]
  exact smooth 0 axes

/-- Suppose a linear projection takes the diameter vector `y` to one
and the nonzero transverse vector `z` to zero. The ellipse starting at
`x` with diameter `y` and transverse vector `z` has eventual
rounded comparison with the standard unit circle in its positive parametrization. -/
theorem ellipse_rounded (H : R3 →L[ℝ] ℝ) (x y z : R3)
    (hy : H y = 1) (hz : H z = 0) (hne : z ≠ 0) :
    RoundedTo (fun t : ℝ => x + ((1 - Real.cos (2 * Real.pi * t)) / 2) • y +
      Real.sin (2 * Real.pi * t) • z)
      (fun t : ℝ => !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t), 0]) := by
  let a := (-(1 / 2) : ℝ) • y
  have h : LinearIndependent ℝ ![a, z] := by
    rw [LinearIndependent.pair_iff]
    intro s t e
    have hs := congrArg H e
    simp only [map_add, map_smul, a, smul_eq_mul, hy, hz, map_zero] at hs
    have hs' : s = 0 := by linarith
    subst s
    simpa [hne] using e
  have eq : (fun t : ℝ => x + ((1 - cos (2 * π * t)) / 2) • y + sin (2 * π * t) • z) =
      ellipse (x + (1 / 2 : ℝ) • y) a z := by
    ext1 t
    unfold ellipse a
    module
  rw [eq, circle_eq, (smooth _ h).roundedTo_iff]
  exact change_frame _ _ h axes


end MathlibExt.Topology.Knot.CappedArc
