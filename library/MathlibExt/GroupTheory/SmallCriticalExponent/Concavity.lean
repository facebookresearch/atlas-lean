/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Convex.Deriv
import MathlibExt.Analysis.Calculus.LineHessian
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-!
# Convex slices from a two-direction Hessian bound

If the Hessian at zero has negative trace on every two-plane, then on a small closed ball
it is negative definite along the kernel of one functional. This holds also for sufficiently
small multiples of any fixed twice continuously differentiable perturbation.
-/

open Set Filter Topology Metric
open scoped RealInnerProductSpace

namespace MathlibExt.LocalIncrement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ}

private theorem convex_slices (hf : ContDiff ℝ 2 f) {r : ℝ} (l : E →L[ℝ] ℝ)
    (h : ∀ x ∈ closedBall 0 r, ∀ v, ‖v‖ = 1 → l v = 0 →
      fderiv ℝ (fderiv ℝ f) x v v < 0) (c u : ℝ) :
    Convex ℝ {x ∈ {x ∈ ball 0 r | c < f x} | l x = u} := by
  rintro x ⟨⟨hx, fx⟩, lx⟩ y ⟨⟨hy, fy⟩, ly⟩ a b ha hb hab
  have hxy := convex_ball (0 : E) r hx hy ha hb hab
  refine ⟨⟨hxy, ?_⟩, by rw [map_add, map_smul, map_smul, lx, ly, Convex.combo_self hab]⟩
  let v := y - x
  have lv : l v = 0 := by simp [v, lx, ly]
  have hs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : x + t • v ∈ closedBall 0 r := by
    have eq : x + t • v = (1 - t) • x + t • y := by unfold v; module
    rw [eq]
    exact ball_subset_closedBall (convex_ball _ _ hx hy (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel _ _))
  let g (t : ℝ) := f (x + t • v)
  have hg : Differentiable ℝ g := by
    have hfd := hf.differentiable (by norm_num)
    unfold g
    fun_prop
  have hconc : ConcaveOn ℝ (Icc 0 1) g := by
    have hd (t : ℝ) := LineHessian.hasDerivAt_deriv_line f x v (t := t) hf.contDiffAt
    apply concaveOn_of_deriv2_nonpos' (convex_Icc _ _) hg.differentiableOn
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    intro t ht
    change deriv (deriv fun u : ℝ => f (x + u • v)) t ≤ 0
    rw [(hd t).deriv]
    by_cases hv : v = 0
    · simp [hv]
    have hn : ‖‖v‖⁻¹ • v‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    have hn' := h _ (hs t ht) _ hn (by rw [map_smul, lv, smul_zero])
    simp only [map_smul, smul_apply, smul_eq_mul] at hn'
    by_contra! he
    exact hn'.not_ge (by positivity)
  have h0 : c < g 0 := by simpa [g] using fx
  have h1 : c < g 1 := by simpa [g, v, add_sub_cancel] using fy
  have hgt := (hconc.convex_gt c) ⟨left_mem_Icc.mpr zero_le_one, h0⟩
    ⟨right_mem_Icc.mpr zero_le_one, h1⟩ ha hb hab
  have eq : a • x + b • y = x + b • v := by
    rw [show a = 1 - b by linarith]
    unfold v
    module
  rw [eq]
  simpa only [smul_eq_mul, mul_zero, mul_one, zero_add] using hgt.2

private theorem continuous_second (hf : ContDiff ℝ 2 f) :
    Continuous fun p : E × E => fderiv ℝ (fderiv ℝ f) p.1 p.2 p.2 := by
  have h₁ : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  exact (((h₁.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply
    continuous_snd).clm_apply continuous_snd

private theorem second_add (hf : ContDiff ℝ 2 f) {g : E → ℝ} (hg : ContDiff ℝ 2 g)
    (t : ℝ) (x v : E) :
    fderiv ℝ (fderiv ℝ (f + t • g)) x v v =
      fderiv ℝ (fderiv ℝ f) x v v + t * fderiv ℝ (fderiv ℝ g) x v v := by
  have hf' : ContDiff ℝ (↑(2 : ℕ)) f := hf
  have hg' : ContDiff ℝ (↑(2 : ℕ)) g := hg
  have eq := congrArg (fun L : E [×2]→L[ℝ] ℝ => L (fun _ => v))
    (iteratedFDeriv_add_apply (x := x) (i := 2) hf'.contDiffAt (hg'.const_smul t).contDiffAt)
  rw [iteratedFDeriv_const_smul_apply' hg'.contDiffAt] at eq
  simpa only [add_apply, smul_apply, iteratedFDeriv_two_apply] using! eq

/-- Negative trace on each orthonormal pair gives a ball on which the strict superlevels
of each sufficiently small perturbation have convex fibers over the line. -/
public theorem stable_slices [FiniteDimensional ℝ E] (hf : ContDiff ℝ 2 f)
    (htr : ∀ v w : E, ‖v‖ = 1 → ‖w‖ = 1 → ⟪v, w⟫ = 0 →
      fderiv ℝ (fderiv ℝ f) 0 v v + fderiv ℝ (fderiv ℝ f) 0 w w < 0) :
    ∃ (l : E →L[ℝ] ℝ) (R : ℝ), 0 < R ∧ ∀ g : E → ℝ, ContDiff ℝ 2 g →
      ∀ᶠ t : ℝ in 𝓝 0, ∀ r ≤ R, ∀ c u : ℝ,
        Convex ℝ {x ∈ {x ∈ ball 0 r | c < f x + t * g x} | l x = u} := by
  have hl : ∃ l : E →L[ℝ] ℝ, ∀ w : E, ‖w‖ = 1 → l w = 0 →
      fderiv ℝ (fderiv ℝ f) 0 w w < 0 := by
    by_cases h : ∃ v : E, ‖v‖ = 1 ∧ 0 ≤ fderiv ℝ (fderiv ℝ f) 0 v v
    · obtain ⟨v, hv, hpos⟩ := h
      refine ⟨innerSL ℝ v, fun w hw horth => ?_⟩
      exact lt_of_le_of_lt (le_add_of_nonneg_left hpos) (htr v w hv hw horth)
    · exact ⟨0, fun w hw _ => lt_of_not_ge fun hw' => h ⟨w, hw, hw'⟩⟩
  obtain ⟨l, hl⟩ := hl
  let K := sphere (0 : E) 1 ∩ {v | l v = 0}
  have hk : IsCompact K := (isCompact_sphere _ _).inter_right
    (isClosed_eq l.continuous continuous_const)
  obtain ⟨U, V, hu, _, h0, hv, huv⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : E))) hk (isOpen_lt (continuous_second hf) continuous_const)
    (show {(0 : E)} ×ˢ K ⊆ {p | fderiv ℝ (fderiv ℝ f) p.1 p.2 p.2 < 0} by
      rintro ⟨_, v⟩ ⟨rfl, h, e⟩
      exact hl v (by simpa using h) e)
  obtain ⟨R, hR, hsub⟩ := nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds (h0 rfl))
  refine ⟨l, R, hR, fun g hg => ?_⟩
  let S := closedBall (0 : E) R ×ˢ K
  let B (p : ℝ × E × E) := fderiv ℝ (fderiv ℝ f) p.2.1 p.2.2 p.2.2 +
    p.1 * fderiv ℝ (fderiv ℝ g) p.2.1 p.2.2 p.2.2
  have hb : Continuous B := ((continuous_second hf).comp continuous_snd).add
    (continuous_fst.mul ((continuous_second hg).comp continuous_snd))
  obtain ⟨W, Z, hw, _, hw0, hz, hwz⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) ((isCompact_closedBall _ R).prod hk)
    (isOpen_lt hb (continuous_const (y := (0 : ℝ)))) (by
      rintro ⟨_, x, v⟩ ⟨rfl, hx, h⟩
      change B (0, x, v) < 0
      simpa [B] using (show fderiv ℝ (fderiv ℝ f) x v v < 0 from
        huv (show (x, v) ∈ U ×ˢ V from ⟨hsub hx, hv h⟩)))
  filter_upwards [hw.mem_nhds (hw0 rfl)] with t ht r hr c u
  apply convex_slices (hf.add (hg.const_smul t)) l _ c u
  intro x hx v h1 h2
  change fderiv ℝ (fderiv ℝ (f + t • g)) x v v < 0
  rw [second_add hf hg]
  have h : (x, v) ∈ S := ⟨closedBall_subset_closedBall hr hx, by simpa using h1, h2⟩
  exact hwz (show (t, x, v) ∈ W ×ˢ Z from ⟨ht, hz h⟩)

end MathlibExt.LocalIncrement
