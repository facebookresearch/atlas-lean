/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.RadiusProfiles
import MathlibExt.Analysis.InnerProductSpace.OrthonormalWeakConvergence
import Mathlib.Analysis.Complex.Basic

open Set Filter Metric Function MathlibExt.HilbertRadius
open scoped Topology RealInnerProductSpace

namespace HilbertRadiusTest

private def alt (n : ℕ) : ℝ := if n % 2 = 0 then 1 else -1

private lemma two_limsup (a b : ℝ) :
    limsup (fun n : ℕ ↦ if n % 2 = 0 then a else b) atTop = max a b := by
  let v (n : ℕ) := if n % 2 = 0 then a else b
  have lo (n : ℕ) : min a b ≤ v n := by
    dsimp [v]; split <;> first | apply min_le_left | apply min_le_right
  have hi (n : ℕ) : v n ≤ max a b := by
    dsimp [v]; split <;> first | apply le_max_left | apply le_max_right
  change limsup v atTop = _
  have bound := isBoundedUnder_of_eventually_le (f := atTop) (Eventually.of_forall hi)
  have boundAbove := limsup_le_of_le (isCoboundedUnder_le_of_le atTop lo) (Eventually.of_forall hi)
  refine le_antisymm boundAbove
    (max_le (le_limsup_of_frequently_le ?_ bound) (le_limsup_of_frequently_le ?_ bound))
  · exact frequently_atTop.mpr fun n ↦ ⟨2*n, by omega, by simp [v]⟩
  · exact frequently_atTop.mpr fun n ↦ ⟨2*n+1, by omega, by simp [v, Nat.add_mod]⟩

private lemma alt_bound (n : ℕ) : ‖alt n‖ ≤ 1 := by unfold alt; split <;> norm_num

private lemma alt_profile (z : ℝ) : profile alt z = max ((1-z)^2) ((-1-z)^2) := by
  unfold profile
  have eq (n : ℕ) : ‖alt n - z‖^2 = if n % 2 = 0 then (1-z)^2 else (-1-z)^2 := by
    by_cases h : n % 2 = 0 <;> simp [alt, h, Real.norm_eq_abs, sq_abs]
  rw [limsup_congr (Eventually.of_forall eq), two_limsup]

-- The alternating signs do not have a limiting projection. The ray still reads its
-- limsup, one, and the upper error term M² = 1 is attained at every positive distance.
example (t : ℝ) (ht : 0 < t) : 2*t ≤ profile alt (-t) - t^2 ∧
    profile alt (-t) - t^2 = 2*t + 1 := by
  have hb (n : ℕ) : ‖alt n - 0‖ ≤ 1 := by simpa using alt_bound n
  have h := (ray_bounds hb (1 : ℝ) ht).1
  have lim : limsup alt atTop = 1 := by
    change limsup (fun n : ℕ ↦ if n % 2 = 0 then (1 : ℝ) else -1) atTop = 1
    norm_num only [two_limsup, max_eq_left (by norm_num : (-1 : ℝ) ≤ 1)]
  refine ⟨by simpa [Real.inner_apply, smul_eq_mul, lim] using h, ?_⟩
  rw [alt_profile, max_eq_left (by nlinarith : (-1 - -t)^2 ≤ (1 - -t)^2)]; ring

-- Minimizing the profile of just the original sequence is insufficient: zero minimizes
-- the full alternating profile but does not minimize the constant even subsequence.
example : (∀ z : ℝ, profile alt 0 ≤ profile alt z) ∧ ¬ (∀ f : StrongDual ℝ ℝ,
    Tendsto (fun n ↦ f (alt n)) atTop (𝓝 (f 0))) := by
  constructor
  · intro z
    have h0 : profile alt 0 = 1 := by rw [alt_profile]; norm_num
    rw [h0, alt_profile]; rcases le_total z 0 with hz | hz
    · exact (show 1 ≤ (1-z)^2 by nlinarith [sq_nonneg z]).trans (le_max_left ..)
    · exact (show 1 ≤ (-1-z)^2 by nlinarith [sq_nonneg z]).trans (le_max_right ..)
  · intro hw
    have hi := (weak_iff_minimizes_subsequences alt_bound 0).mp hw (fun n ↦ 2*n)
      (fun i j hij ↦ by change 2*i < 2*j; omega) 1
    norm_num [profile, Function.comp_def, alt, limsup_const] at hi

-- An orthonormal sequence has an entire quadratic profile even though it does not converge
-- in norm: its squared radius at the weak limit is one rather than zero.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {u : ℕ → E} (ho : Orthonormal ℝ u) : (∀ z, profile u z = 1 + ‖z‖^2) ∧
      ¬ Tendsto u atTop (𝓝 0) := by
  have hw (f : StrongDual ℝ E) : Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f 0)) := by
    rw [map_zero]
    exact MathlibExt.Analysis.InnerProductSpace.OrthonormalWeakConvergence.tendsto_apply_atTop_zero
      ho f
  have zero : profile u 0 = 1 := by simp [profile, ho.norm_eq_one, limsup_const]
  refine ⟨fun z ↦ ?_, ?_⟩
  · simpa only [zero, sub_zero] using
      (weak_iff_profile (M := 1) (fun n ↦ (ho.norm_eq_one n).le) (0 : E)).mp hw z
  · exact MathlibExt.Analysis.InnerProductSpace.OrthonormalWeakConvergence.not_tendsto_atTop_zero ho

-- Equal profiles transfer weak convergence between bounded sequences, even if their terms
-- are not assumed close at matching indices.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {u v : ℕ → E} {M N : ℝ} (hu : ∀ n, ‖u n‖ ≤ M) (hv : ∀ n, ‖v n‖ ≤ N)
    (same : ∀ z, profile u z = profile v z) (x : E) :
    (∀ f : StrongDual ℝ E, Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f x))) ↔
      ∀ f : StrongDual ℝ E, Tendsto (fun n ↦ f (v n)) atTop (𝓝 (f x)) := by
  rw [weak_iff_profile hu x, weak_iff_profile hv x]; simp only [same]

-- On the complex plane the hereditary minimizer test actually forces norm convergence.
example {u : ℕ → ℂ} {M : ℝ} (hb : ∀ n, ‖u n‖ ≤ M) (x : ℂ)
    (center : ∀ k : ℕ → ℕ, StrictMono k → ∀ z, profile (u ∘ k) x ≤ profile (u ∘ k) z) :
    Tendsto u atTop (𝓝 x) := by
  have hw := (weak_iff_minimizes_subsequences hb x).mpr center
  have hr : Tendsto (fun n ↦ (u n).re) atTop (𝓝 x.re) := hw Complex.reCLM
  have hi : Tendsto (fun n ↦ (u n).im) atTop (𝓝 x.im) := hw Complex.imCLM
  simpa only [Complex.re_add_im] using hr.ofReal.add (hi.ofReal.mul_const Complex.I)

-- Jiří Lebl, Basic Analysis II, v6.3, §11.1, Exercise 11.1.7, p. 143. Compactness of a
-- complex closed ball supplies the norm-convergent subsequence. Its profile is an additional
-- conclusion: the additive constant vanishes for this extraction.
example {u : ℕ → ℂ} {M : ℝ} (hb : ∀ n, ‖u n‖ ≤ M) :
    ∃ x : ℂ, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (u ∘ k) atTop (𝓝 x) ∧
      ∀ z, profile (u ∘ k) z = ‖z - x‖^2 := by
  obtain ⟨x, _, k, hk, lim⟩ := (isCompact_closedBall (0 : ℂ) M).tendsto_subseq
    (fun n ↦ by simpa only [mem_closedBall, dist_zero_right] using hb n)
  have zero : profile (u ∘ k) x = 0 := by
    simpa only [profile, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] using ((lim.sub_const x).norm.pow 2).limsup_eq
  refine ⟨x, k, hk, lim, fun z ↦ ?_⟩
  have eq := (weak_iff_profile (u := u ∘ k) (fun n ↦ hb (k n)) x).mp
    (fun f ↦ (f.continuous.tendsto x).comp lim) z
  simpa only [zero, zero_add] using eq

end HilbertRadiusTest
