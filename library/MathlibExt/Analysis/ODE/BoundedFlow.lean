/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import MathlibExt.Analysis.ODE.MaximalSolution
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Global flows of bounded locally Lipschitz vector fields -/

@[expose] public section

open Set Metric Filter
open scoped Topology

namespace ODE

private theorem solution_of_bounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → E} (hF : LocallyLipschitz F) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ x, ‖F x‖ ≤ B) (x₀ : E) :
    ∃ y : ℝ → E, y 0 = x₀ ∧ ∀ t, HasDerivAt y (F (y t)) t := by
  let : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨I, y, hy, -, h0, ho, hdy, hexit⟩ :=
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_maximal_solution_exit_compact univ
      (fun p : ℝ × E ↦ F p.2) 0 x₀ isOpen_univ trivial
      (hF.continuous.comp continuous_snd).continuousOn fun p _ ↦ by
        obtain ⟨L, S, hS, hL⟩ := hF p.2
        exact ⟨L, univ ×ˢ S, prod_mem_nhds univ_mem hS,
          fun _ a b ha hb ↦ hL.dist_le_mul a ha.1.2 b hb.1.2⟩
  have hc : Convex ℝ I :=
    convex_iff_ordConnected.mpr (ordConnected_iff.mpr fun a ha b hb _ ↦ ho a ha b hb)
  have hbnd (r : ℝ) (hr : r ∈ I) : dist (y r) x₀ ≤ B * |r| := by
    simpa only [← hy, dist_eq_norm, sub_zero, Real.norm_eq_abs] using
      hc.norm_image_sub_le_of_norm_hasDerivWithin_le (fun s hs ↦ (hdy s hs).2.hasDerivWithinAt)
        (fun s _ ↦ hbound (y s)) h0 hr
  refine ⟨y, hy, fun t ↦ (hdy t ?_).2⟩
  by_contra ht
  let K := closedBall (0 : ℝ) |t| ×ˢ closedBall x₀ (B * |t|)
  obtain ⟨⟨d, hd, hright⟩, ⟨c, hc', hleft⟩⟩ :=
    hexit K ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)) (subset_univ _)
  have hmem (s : ℝ) (hs : s ∈ I) (hst : |s| ≤ |t|) : (s, y s) ∈ K :=
    ⟨by simpa [mem_closedBall, Real.dist_eq] using hst,
      (hbnd s hs).trans (mul_le_mul_of_nonneg_left hst hB)⟩
  rcases le_total 0 t with ht0 | ht0
  · have hm : max d 0 ∈ I := by rcases max_cases d 0 with ⟨h, -⟩ | ⟨h, -⟩ <;> simpa [h]
    have hmt : max d 0 ≤ t := le_of_not_gt fun h ↦ ht (ho _ h0 _ hm ⟨ht0, h.le⟩)
    apply hright _ hm (le_max_left _ _) (hmem _ hm ?_)
    rwa [abs_of_nonneg (le_max_right d 0), abs_of_nonneg ht0]
  · have hm : min c 0 ∈ I := by rcases min_cases c 0 with ⟨h, -⟩ | ⟨h, -⟩ <;> simpa [h]
    have hmt : t ≤ min c 0 := le_of_not_gt fun h ↦ ht (ho _ hm _ h0 ⟨h.le, ht0⟩)
    apply hleft _ hm (min_le_left _ _) (hmem _ hm ?_)
    rwa [abs_of_nonpos (min_le_right c 0), abs_of_nonpos ht0, neg_le_neg_iff]

private theorem unique_solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} (hF : LocallyLipschitz F) {f g : ℝ → E}
    (hf : ∀ s, HasDerivAt f (F (f s)) s) (hg : ∀ s, HasDerivAt g (F (g s)) s)
    (heq : f 0 = g 0) (t : ℝ) : f t = g t := by
  let a := min 0 t - 1
  let b := max 0 t + 1
  have h0 : (0 : ℝ) ∈ Ioo a b := ⟨by dsimp [a]; linarith [min_le_left (0 : ℝ) t],
    by dsimp [b]; linarith [le_max_left (0 : ℝ) t]⟩
  have ht : t ∈ Ioo a b := ⟨by dsimp [a]; linarith [min_le_right (0 : ℝ) t],
    by dsimp [b]; linarith [le_max_right (0 : ℝ) t]⟩
  let S := f '' Icc a b ∪ g '' Icc a b
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun s ↦ (hf s).continuousAt
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun s ↦ (hg s).continuousAt
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    ((isCompact_Icc.image hfc).union (isCompact_Icc.image hgc) : IsCompact S) hF.locallyLipschitzOn
  exact ODE_solution_unique_of_mem_Ioo (v := fun _ ↦ F) (s := fun _ ↦ S) (K := L)
    (fun _ _ ↦ hL) h0 (fun u hu ↦ ⟨hf u, Or.inl ⟨u, Ioo_subset_Icc_self hu, rfl⟩⟩)
    (fun u hu ↦ ⟨hg u, Or.inr ⟨u, Ioo_subset_Icc_self hu, rfl⟩⟩) heq ht

/-- A bounded locally Lipschitz autonomous field on a finite-dimensional real normed space
has a flow for all positive and negative times. Each trajectory starts at its given point,
has the prescribed velocity, and the time maps satisfy the additive flow law.

Sources: G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies
in Mathematics 140, American Mathematical Society (2012), §2.6, Corollary 2.15 (continuation
of a solution that stays in a compact set over a finite time interval). -/
theorem exists_global_flow_of_bounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → E} (hF : LocallyLipschitz F) {B : ℝ}
    (hbound : ∀ x, ‖F x‖ ≤ B) : ∃ φ : ℝ → E → E, (∀ x, φ 0 x = x) ∧
      (∀ x t, HasDerivAt (fun s ↦ φ s x) (F (φ t x)) t) ∧
      ∀ s t x, φ (s + t) x = φ s (φ t x) := by
  choose y hy hd using solution_of_bounded hF ((norm_nonneg _).trans (hbound 0)) hbound
  refine ⟨fun s x ↦ y x s, hy, hd, fun s t x ↦ ?_⟩
  apply unique_solution hF (f := fun r ↦ y x (r + t)) (g := y (y x t)) _ (hd _) _ s
  · intro r
    simpa [Function.comp_def] using (hd x (r + t)).scomp r ((hasDerivAt_id' r).add_const t)
  · simp [hy]

end ODE
