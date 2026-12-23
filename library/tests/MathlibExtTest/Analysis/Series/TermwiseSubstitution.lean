/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Series.TermwiseSubstitution
import MathlibExt.Analysis.SeriesOfFunctionsExamples
import Mathlib.Analysis.Complex.Basic

open Set Finset Filter Metric Function MathlibExt.SeriesSubstitution
open scoped Topology ComplexConjugate

namespace TermwiseSubstitutionTest

private abbrev Preserves (f : ℝ → ℝ) := ∀ a : ℕ → ℝ,
  (∃ x, Tendsto (fun n ↦ ∑ i ∈ range n, a i) atTop (𝓝 x)) →
    ∃ y, Tendsto (fun n ↦ ∑ i ∈ range n, f (a i)) atTop (𝓝 y)
private noncomputable def cut (x : ℝ) := if |x| < 1 then x else 0

-- A jump at one does not affect universal convergence preservation.
example : Preserves cut := by
  apply (convergence_iff _).mpr; refine ⟨ContinuousLinearMap.id ℝ ℝ, ?_⟩
  filter_upwards [ball_mem_nhds (0:ℝ) zero_lt_one] with x hx
  rw [mem_ball, Real.dist_eq, sub_zero] at hx; simp [cut, hx]

-- The identical substitution fails the stronger zero-total test. Half of one is inside
-- its identity region; one itself is not, so no single linear map can agree at both.
example : ¬ ∀ a : ℕ → ℝ, Tendsto (fun n ↦ ∑ i ∈ range n, a i) atTop (𝓝 0) →
    Tendsto (fun n ↦ ∑ i ∈ range n, cut (a i)) atTop (𝓝 0) := by
  intro h; obtain ⟨L, eq⟩ := (zero_total_iff _).mp h
  have one := eq 1; have half := eq (1/2); norm_num [cut] at one half
  have law := L.map_smul (1/2 : ℝ) (1 : ℝ); simp only [smul_eq_mul, mul_one, ← one] at law
  linarith

-- A global Lipschitz bound and f(0)=0 do not suffice: the modulus treats opposite
-- small terms equally, whereas a real-linear germ must give opposite values.
example : LipschitzWith 1 (abs : ℝ → ℝ) ∧ ¬ Preserves abs := by
  refine ⟨lipschitzWith_one_norm, fun h ↦ ?_⟩
  obtain ⟨L, same⟩ := (convergence_iff _).mp h
  obtain ⟨r, hr, test⟩ := Metric.eventually_nhds_iff.mp same
  have pos : 0 < r/2 := by positivity
  have a := test (y := r/2) (by rw [Real.dist_eq, sub_zero, abs_of_pos pos]; linarith)
  have b := test (y := -(r/2)) (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos pos]; linarith)
  rw [abs_of_pos pos] at a; rw [abs_neg, abs_of_pos pos, map_neg] at b; linarith

-- Cubing is smooth and odd, so opposite pairs cancel exactly. Nonetheless there is an
-- ordered-convergent input series for which the series of cubes does not converge.
example : ∃ a : ℕ → ℝ, (∃ x, Tendsto (fun n ↦ ∑ i ∈ range n, a i) atTop (𝓝 x)) ∧
    ¬ ∃ y, Tendsto (fun n ↦ ∑ i ∈ range n, (a i)^3) atTop (𝓝 y) := by
  by_contra! allGood
  obtain ⟨L, same⟩ := (convergence_iff (fun x : ℝ ↦ x^3)).mp allGood
  obtain ⟨r, hr, test⟩ := Metric.eventually_nhds_iff.mp same
  let t := r/4
  have hp : 0 < t := by dsimp [t]; positivity
  have a := test (y := t) (by rw [Real.dist_eq, sub_zero, abs_of_pos hp]; dsimp [t]; linarith)
  have b := test (y := t+t) (by rw [Real.dist_eq, sub_zero, abs_of_pos (add_pos hp hp)]
                                dsimp [t]; linarith)
  rw [map_add, ← a] at b; nlinarith [pow_pos hp 3]

-- The scalar field in the characterization matters: complex conjugation preserves zero
-- totals without being complex-linear.
example : (∀ a : ℕ → ℂ, Tendsto (fun n ↦ ∑ i ∈ range n, a i) atTop (𝓝 0) →
    Tendsto (fun n ↦ ∑ i ∈ range n, conj (a i)) atTop (𝓝 0)) ∧
    ¬ ∃ L : ℂ →L[ℂ] ℂ, ∀ z, conj z = L z := by
  refine ⟨(zero_total_iff _).mpr ⟨Complex.conjCLE.toContinuousLinearMap, fun _ ↦ rfl⟩, ?_⟩
  rintro ⟨L, h⟩; have e := L.map_smul Complex.I (1 : ℂ)
  simp only [smul_eq_mul, mul_one, ← h, map_one, Complex.conj_I] at e
  have im := congrArg Complex.im e; norm_num at im

-- Lebl, Basic Analysis II, v6.3, §11.2, Exercise 11.2.9, p. 152. The monotone terms first
-- give uniform convergence by the exercise on main. A scalar series preserver then applies
-- the same linear map to the whole tail at every point, even if it is not monotone itself.
example (a : ℕ → ℝ → ℝ) (s f : ℝ → ℝ) (mono : ∀ n, MonotoneOn (a n) (Icc 0 1))
    (lim : ∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun n ↦ ∑ i ∈ range n, a i x) atTop (𝓝 (s x)))
    (h : Preserves f) : ∃ g : ℝ → ℝ,
      TendstoUniformlyOn (fun n x ↦ ∑ i ∈ range n, f (a i x)) g atTop (Icc 0 1) := by
  obtain ⟨L, same⟩ := (convergence_iff _).mp h
  obtain ⟨r, hr, test⟩ := Metric.eventually_nhds_iff.mp same
  have van {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : Tendsto (fun n ↦ a n x) atTop (𝓝 0) := by
    have t := lim x hx
    simpa [Function.comp_def, sum_range_succ] using (t.comp (tendsto_add_atTop_nat 1)).sub t
  have z : (0:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  have o : (1:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  have tail : ∀ᶠ n in atTop, ∀ x ∈ Icc (0:ℝ) 1, f (a n x) = L (a n x) := by
    filter_upwards [(van z).eventually_const_lt (neg_lt_zero.mpr hr),
      (van o).eventually_lt_const hr] with n lo hi x hx
    apply test; rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨lo.trans_le (mono n z hx hx.1), (mono n hx o hx.2).trans_lt hi⟩
  obtain ⟨N, atN⟩ := eventually_atTop.mp tail
  let c x := (∑ i ∈ range N, f (a i x)) - L (∑ i ∈ range N, a i x)
  have correct n (hn : N ≤ n) x (hx : x ∈ Icc (0:ℝ) 1) :
      ∑ i ∈ range n, f (a i x) = L (∑ i ∈ range n, a i x) + c x := by
    induction n, hn using Nat.le_induction with
    | base => dsimp [c]; abel
    | succ n hn ih => rw [sum_range_succ, sum_range_succ, map_add, ih, atN n hn x hx]; abel
  have uni := L.uniformContinuous.comp_tendstoUniformlyOn
    (Real.tendstoUniformlyOn_partialSums_of_monotoneOn mono lim)
  refine ⟨fun x ↦ L (s x) + c x, Metric.tendstoUniformlyOn_iff.mpr fun ε he ↦ ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp uni ε he, eventually_ge_atTop N]
    with n hb hn x hx
  rw [correct n hn x hx, dist_add_right]; exact hb x hx

end TermwiseSubstitutionTest
