/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Correcting bounded displacements in the plane

Round the displacements to a finite set and interpolate with a complex parameter. Off the
countable set of collision parameters each configuration is uniformly separated, so nearby
parameters are related by small Lipschitz perturbations of the identity.
-/

open Set Metric Function
open scoped NNReal Topology

namespace MathlibExt.Geometry.PlanarDisplacement

variable {ι : Type*}

private def Moves (x y : ι → ℂ) : Prop :=
  ∃ (f : ℂ → ℂ) (A B : ℝ≥0), AntilipschitzWith A f ∧ LipschitzWith B f ∧ ∀ i, f (x i) = y i

private theorem Moves.trans {x y z : ι → ℂ} (h : Moves x y) (k : Moves y z) : Moves x z := by
  obtain ⟨f, _, _, hf, lf, ef⟩ := h
  obtain ⟨g, _, _, hg, lg, eg⟩ := k
  exact ⟨g ∘ f, _, _, hg.comp hf, lg.comp lf, fun i ↦ by rw [comp_apply, ef, eg]⟩

private theorem move_of_close {x y : ι → ℂ} {r : ℝ} (hr : 0 < r)
    (hx : Pairwise fun i j ↦ r ≤ dist (x i) (x j)) {K : ℝ≥0}
    (hk : lipschitzExtensionConstant ℂ * K < 1)
    (hxy : ∀ i, dist (x i) (y i) < K * r / 2) : Moves x y := by
  have hi : Injective x := by
    intro i j hij
    by_contra hne
    exact (hr.trans_le (hx hne)).ne (by rw [hij, dist_self])
  let u := extend x (fun i ↦ y i - x i) (fun _ ↦ 0)
  have hu (i : ι) : u (x i) = y i - x i := hi.extend_apply _ _ i
  have hl : LipschitzOnWith K u (range x) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    by_cases h : i = j
    · simp [h]
    rw [hu, hu, dist_eq_norm]
    refine (norm_sub_le _ _).trans ?_
    rw [← dist_eq_norm, ← dist_eq_norm, dist_comm (y i), dist_comm (y j)]
    exact le_trans (by linarith [hxy i, hxy j] : _ ≤ K * r)
      (mul_le_mul_of_nonneg_left (hx h) K.coe_nonneg)
  obtain ⟨v, hv, huv⟩ := hl.extend_finite_dimension
  refine ⟨fun p ↦ id p + v p, _, _, AntilipschitzWith.id.add_lipschitzWith hv (by simpa),
    LipschitzWith.id.add hv, fun i ↦ ?_⟩
  change x i + v (x i) = y i
  rw [← huv (mem_range_self i), hu]
  ring

private theorem small_moves {x : ι → ℂ} {r : ℝ} (hr : 0 < r)
    (hx : Pairwise fun i j ↦ r ≤ dist (x i) (x j)) :
    ∃ ε > (0 : ℝ), ∀ y : ι → ℂ, (∀ i, dist (x i) (y i) < ε) →
      Moves x y ∧ Moves y x ∧ Injective y := by
  have hC := lipschitzExtensionConstant_pos ℂ
  let K := (lipschitzExtensionConstant ℂ)⁻¹ / 2
  have hK : 0 < K := by unfold K; positivity
  have hk : lipschitzExtensionConstant ℂ * K < 1 := by
    unfold K
    rw [← mul_div_assoc, mul_inv_cancel₀ hC.ne']
    norm_num
  refine ⟨min (r / 4) (K * (r / 2) / 2), by positivity, fun y h ↦ ?_⟩
  have hy : Pairwise fun i j ↦ r / 2 ≤ dist (y i) (y j) := by
    intro i j hne
    have h₁ := (lt_min_iff.mp (h i)).1
    have h₂ := (lt_min_iff.mp (h j)).1
    linarith [hx hne, dist_triangle4_right (x i) (x j) (y i) (y j)]
  have hr' : 0 < r / 2 := by positivity
  refine ⟨move_of_close hr hx hk (fun i ↦ ?_), move_of_close hr' hy hk (fun i ↦ ?_), ?_⟩
  · exact ((lt_min_iff.mp (h i)).2).trans_le (by gcongr; linarith)
  · rw [dist_comm]
    exact (lt_min_iff.mp (h i)).2
  · intro i j hij
    by_contra hne
    exact (hr'.trans_le (hy hne)).ne (by rw [hij, dist_self])

private theorem separated {z d : ι → ℂ}
    (hz : ∀ i j k l, z i - z j ≠ z k - z l → 1 ≤ dist (z i - z j) (z k - z l))
    (hd : (range d).Finite) (t : ℂ) (ht : Injective fun i ↦ z i + t * d i) :
    ∃ r > (0 : ℝ), Pairwise fun i j ↦ r ≤ dist (z i + t * d i) (z j + t * d j) := by
  let f (i : ι) := z i + t * d i
  let S (v : ℂ) := {w | ∃ i j, i ≠ j ∧ d i - d j = v ∧ w = f i - f j}
  have hS (v : ℂ) : IsClosed (S v) := by
    apply isClosed_of_pairwise_le_dist (show (0 : ℝ) < 1 by norm_num)
    rintro _ ⟨i, j, _, hij, rfl⟩ _ ⟨k, l, _, hkl, rfl⟩ hne
    have eq (a b : ι) (hab : d a - d b = v) : f a - f b = z a - z b + t * v := by
      rw [← hab]
      unfold f
      ring
    rw [eq i j hij, eq k l hkl] at hne ⊢
    rw [dist_add_right]
    exact hz i j k l (fun he ↦ hne (by rw [he]))
  have hc := (hd.image2 (· - ·) hd).isClosed_biUnion (f := S) (fun v _ ↦ hS v)
  have h0 : (0 : ℂ) ∈ (⋃ v ∈ image2 (· - ·) (range d) (range d), S v)ᶜ := by
    intro h
    obtain ⟨_, h⟩ := mem_iUnion.mp h
    obtain ⟨_, i, j, hij, _, heq⟩ := mem_iUnion.mp h
    exact hij (ht (sub_eq_zero.mp heq.symm))
  obtain ⟨r, hr, hball⟩ := isOpen_iff.mp hc.isOpen_compl 0 h0
  refine ⟨r, hr, fun i j hij ↦ le_of_not_gt fun h ↦ ?_⟩
  have hmem : f i - f j ∈ ball (0 : ℂ) r := by
    rw [mem_ball, dist_zero_right, ← dist_eq_norm]
    exact h
  exact hball hmem (mem_iUnion₂.mpr ⟨d i - d j,
    ⟨d i, mem_range_self i, d j, mem_range_self j, rfl⟩, i, j, hij, rfl, rfl⟩)

private theorem interpolate [Countable ι] {z d : ι → ℂ} (hi : Injective z)
    (hz : ∀ i j k l, z i - z j ≠ z k - z l → 1 ≤ dist (z i - z j) (z k - z l))
    (hd : (range d).Finite) (h : Injective fun i ↦ z i + d i) :
    Moves (fun i ↦ z i + d i) z := by
  let f (t : ℂ) (i : ι) := z i + t * d i
  let bad : Set ℂ := {t | ¬Injective (f t)}
  have hc : bad.Countable := by
    refine (countable_range (fun p : ι × ι ↦ (z p.2 - z p.1) / (d p.1 - d p.2))).mono ?_
    intro t ht
    change ¬Injective (f t) at ht
    unfold Injective at ht
    push Not at ht
    obtain ⟨i, j, he, hn⟩ := ht
    change z i + t * d i = z j + t * d j at he
    have hd' : d i - d j ≠ 0 := by
      intro hd0
      rw [sub_eq_zero.mp hd0] at he
      exact hn (hi (add_right_cancel he))
    refine ⟨(i, j), (div_eq_iff hd').2 ?_⟩
    linear_combination -he
  have hconn := (hc.isConnected_compl_of_one_lt_rank (by
    rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)).isPreconnected
  have h1 : (1 : ℂ) ∈ badᶜ := not_not.mpr (show Injective (f 1) by simpa [f])
  have h0 : (0 : ℂ) ∈ badᶜ := not_not.mpr (show Injective (f 0) by simpa [f])
  have hlocal (t : ℂ) (ht : t ∈ badᶜ) :
      ∀ᶠ s in 𝓝[badᶜ] t, Moves (f t) (f s) ∧ Moves (f s) (f t) := by
    obtain ⟨r, hr, hsep⟩ := separated hz hd t (not_not.mp ht)
    obtain ⟨ε, hε, hmove⟩ := small_moves hr hsep
    have hall : ∀ᶠ s in 𝓝[badᶜ] t, ∀ v ∈ range d, dist (t * v) (s * v) < ε := by
      apply hd.eventually_all.mpr
      intro v _
      have hcont : Continuous fun s : ℂ ↦ dist (t * v) (s * v) :=
        continuous_const.dist (continuous_id.mul continuous_const)
      exact (hcont.continuousWithinAt.eventually (gt_mem_nhds (by simpa)))
    filter_upwards [hall] with s hs
    have H := hmove (f s) (fun i ↦ by
      change dist (z i + t * d i) (z i + s * d i) < ε
      rw [dist_add_left]
      exact hs _ (mem_range_self i))
    exact ⟨H.1, H.2.1⟩
  simpa [f] using hconn.induction₂' (fun t s ↦ Moves (f t) (f s)) hlocal
    (fun _ _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂) h1 h0

/-- A bounded displacement of a planar configuration with separated differences can be undone
by a bi-Lipschitz map, provided the displaced points are uniformly separated. -/
public theorem correct [Countable ι] {z x : ι → ℂ} (hi : Injective z)
    (hz : ∀ i j k l, z i - z j ≠ z k - z l → 1 ≤ dist (z i - z j) (z k - z l))
    {r M : ℝ} (hr : 0 < r) (hx : Pairwise fun i j ↦ r ≤ dist (x i) (x j))
    (hb : ∀ i, dist (x i) (z i) ≤ M) :
    ∃ (f : ℂ → ℂ) (A B : ℝ≥0), AntilipschitzWith A f ∧ LipschitzWith B f ∧
      ∀ i, f (x i) = z i := by
  obtain ⟨ε, hε, hmove⟩ := small_moves hr hx
  obtain ⟨s, _, hs, hcover⟩ := (isCompact_closedBall (0 : ℂ) M).finite_cover_balls hε
  have hchoice (i : ι) : ∃ v ∈ s, dist (x i) (z i + v) < ε := by
    have hball : x i - z i ∈ closedBall (0 : ℂ) M := by
      rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]
      exact hb i
    obtain ⟨v, hv, h⟩ := mem_iUnion₂.mp (hcover hball)
    rw [mem_ball, dist_sub_eq_dist_add_left, add_comm] at h
    exact ⟨v, hv, h⟩
  choose d hds hdist using hchoice
  have hd : (range d).Finite := hs.subset (range_subset_iff.mpr hds)
  obtain ⟨hxy, _, hy⟩ := hmove (fun i ↦ z i + d i) hdist
  exact hxy.trans (interpolate hi hz hd hy)

end MathlibExt.Geometry.PlanarDisplacement
