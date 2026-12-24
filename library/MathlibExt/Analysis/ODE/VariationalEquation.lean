/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import MathlibExt.Analysis.ODE.TubeBootstrap

/-!
# Continuous dependence on initial data and the linear variational equation

Let `V` be a locally Lipschitz vector field on an open subset `U` of a finite-dimensional real
normed space, `J` an open interval containing `t₀`, and `θ : ℝ × E → E` a family of solutions:
for each `x` in a set `U₀`, the curve `t ↦ θ (t, x)` is an integral curve of `V` on `J` that
starts at `x` at time `t₀` and stays in `U`. Here an open interval is an open order-connected
subset of `ℝ` (possibly unbounded), and `U₀` is any set. This file proves that such a family depends
continuously on `(t, x)`. It also constructs the solution operator of a linear equation
`w' = A (t, x) w` whose coefficient depends continuously on a parameter `x`; with `A (t, x)` the
derivative of `V` at `θ (t, x)`, this is the variational equation along the solutions.

## Main results

* `ODE.exists_box_lipschitzOnWith_solutions`: around each point of `J × U₀` there is a box
  `[a, b] × (closedBall x₁ r ∩ U₀)` whose interval contains `t₀`, on which the solutions stay in
  a compact subset of `U` and are Lipschitz in the initial point, uniformly in time.
* `ODE.continuousOn_solutions_of_locallyLipschitzOn`: `θ` is jointly continuous on `J ×ˢ U₀`;
  `ODE.continuousOn_solutions_of_contDiffOn` is the case of a `C¹` field.
* `ODE.linearSolutionOperator`: the limit of the Picard iterates `ODE.linearPicardIterate` of
  the operator equation `Φ' = A (t, x) ∘ Φ`, `Φ (t₀) = id`. Let `E` be complete and
  `t₀ ∈ [a, b]`. For `A` continuous on `[a, b] ×ˢ S`, `ODE.continuousOn_linearSolutionOperator`
  gives joint continuity on `[a, b] ×ˢ S`, and `ODE.tendstoUniformlyOn_linearPicardIterate`
  uniform convergence of the iterates there when `S` is compact. For a parameter `x` with
  `s ↦ A (s, x)` continuous on `[a, b]`, `ODE.linearSolutionOperator_eq_add_integral` gives the
  integral equation on `[a, b]`, `ODE.hasDerivAt_linearSolutionOperator` the differential
  equation on `(a, b)`, and `ODE.norm_linearSolutionOperator_le` the bound `exp (M |t - t₀|)`,
  where `‖A (s, x)‖ ≤ M` for `s ∈ [a, b]`.
* `intervalIntegral.continuousOn_primitive_Icc_prod`: joint continuity of
  `(t, x) ↦ ∫ s in t₀..t, f (s, x)` on `[a, b] ×ˢ S`, for `f` continuous on `[a, b] ×ˢ S` and
  `t₀ ∈ [a, b]`.
* `ContDiffOn.locallyLipschitzOn_of_isOpen`: a `C¹` map on an open set is locally Lipschitz
  there.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer, 2013, Appendix D (the
  continuity step of the proof of Theorem D.5).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).

The construction of the linear solution operator through operator-valued Picard iterates is
this file's own route.
-/

@[expose] public section

open Set Metric Filter MeasureTheory
open scoped NNReal Topology Interval

noncomputable section

namespace intervalIntegral

/-- Continuity of a primitive with a parameter on a box: if `f : ℝ × X → F` is continuous on
`[a, b] ×ˢ S` and `t₀ ∈ [a, b]`, then `(t, x) ↦ ∫ s in t₀..t, f (s, x)` is continuous on
`[a, b] ×ˢ S`. -/
theorem continuousOn_primitive_Icc_prod {X F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × X → F} {a b t₀ : ℝ} {S : Set X}
    (ht₀ : t₀ ∈ Icc a b) (hf : ContinuousOn f (Icc a b ×ˢ S)) :
    ContinuousOn (fun q : ℝ × X ↦ ∫ s in t₀..q.1, f (s, q.2)) (Icc a b ×ˢ S) := by
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  let g : S → ℝ → F := fun x s ↦ f (projIcc a b hab s, x)
  have hg : Continuous (Function.uncurry g) :=
    hf.comp_continuous
      ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)).prodMk
        (continuous_subtype_val.comp continuous_fst)) fun p ↦ ⟨(projIcc a b hab p.2).2, p.1.2⟩
  have hprim := continuous_parametric_primitive_of_continuous (μ := volume) (a₀ := t₀) hg
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (Icc a b ×ˢ S).domRestrict (fun q : ℝ × X ↦ ∫ s in t₀..q.1, f (s, q.2)) =
      (fun p : S × ℝ ↦ ∫ s in t₀..p.2, g p.1 s) ∘
        fun z : ↥(Icc a b ×ˢ S) ↦ ((⟨z.1.2, z.2.2⟩ : S), z.1.1) := by
    funext z
    refine integral_congr fun s hs ↦ ?_
    simp [projIcc_of_mem hab (uIcc_subset_Icc ht₀ z.2.1 hs)]
  rw [heq]
  exact hprim.comp (((continuous_snd.comp continuous_subtype_val).subtype_mk _).prodMk
    (continuous_fst.comp continuous_subtype_val))

end intervalIntegral

namespace ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Solutions near a compact trajectory -/

private lemma hasDerivAt_comp_const_add_of_isIntegralCurveOn {J : Set ℝ} (hJ : IsOpen J)
    {γ : ℝ → E} {V : E → E} (hγ : IsIntegralCurveOn γ (fun _ ↦ V) J) {t₀ T : ℝ}
    (hsub : Icc t₀ (t₀ + T) ⊆ J) :
    ∀ u ∈ Icc 0 T, HasDerivAt (fun u ↦ γ (t₀ + u)) (V (γ (t₀ + u))) u := by
  intro u hu
  have hmem : t₀ + u ∈ J := hsub ⟨by linarith [hu.1], by linarith [hu.2]⟩
  exact ((hγ _ hmem).hasDerivAt (hJ.mem_nhds hmem)).comp_const_add t₀ u

private lemma hasDerivAt_comp_const_sub_of_isIntegralCurveOn {J : Set ℝ} (hJ : IsOpen J)
    {γ : ℝ → E} {V : E → E} (hγ : IsIntegralCurveOn γ (fun _ ↦ V) J) {t₀ T : ℝ}
    (hsub : Icc (t₀ - T) t₀ ⊆ J) :
    ∀ u ∈ Icc 0 T, HasDerivAt (fun u ↦ γ (t₀ - u)) ((fun y ↦ -V y) (γ (t₀ - u))) u := by
  intro u hu
  have hmem : t₀ - u ∈ J := hsub ⟨by linarith [hu.2], by linarith [hu.1]⟩
  exact ((hγ _ hmem).hasDerivAt (hJ.mem_nhds hmem)).comp_const_sub t₀ u

/-- Forward tube estimate: a trajectory starting close enough to another stays within distance
`c` of it, as long as the field is `K`-Lipschitz on the `c`-tube around the second one. -/
private lemma mem_closedBall_of_tube {W : E → E} {f g : ℝ → E} {C : Set E} {K : ℝ≥0}
    {c T : ℝ} (hT : 0 ≤ T) (hc : 0 < c) (hW : LipschitzOnWith K W C)
    (hfC : ∀ u ∈ Icc 0 T, closedBall (f u) c ⊆ C)
    (hf : ∀ u ∈ Icc 0 T, HasDerivAt f (W (f u)) u)
    (hg : ∀ u ∈ Icc 0 T, HasDerivAt g (W (g u)) u)
    (h0 : dist (f 0) (g 0) * Real.exp (K * T) < c) :
    ∀ u ∈ Icc 0 T, g u ∈ closedBall (f u) c := fun u hu ↦
  (MathlibExt.Analysis.ODE.TubeBootstrap.tube_bootstrap (v := fun _ ↦ W)
    (g' := fun u ↦ W (g u)) (ε := 0) (δ := dist (f 0) (g 0)) (T := T) le_rfl hc
    (by rwa [gronwallBound_ε0]) (fun t ht ↦ hW.mono (hfC t ht))
    (fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hf t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht _ ↦ ⟨(hg t (Ico_subset_Icc_self ht)).hasDerivWithinAt, by simp⟩)
    le_rfl u hu).1

/-- Forward Grönwall estimate for two trajectories in a set on which the field is Lipschitz. -/
private lemma dist_le_mul_exp_of_lipschitzOnWith {W : E → E} {f g : ℝ → E} {S : Set E}
    {K : ℝ≥0} {T : ℝ} (hW : LipschitzOnWith K W S)
    (hf : ∀ u ∈ Icc 0 T, HasDerivAt f (W (f u)) u)
    (hg : ∀ u ∈ Icc 0 T, HasDerivAt g (W (g u)) u)
    (hfS : ∀ u ∈ Icc 0 T, f u ∈ S) (hgS : ∀ u ∈ Icc 0 T, g u ∈ S) :
    ∀ u ∈ Icc 0 T, dist (f u) (g u) ≤ dist (f 0) (g 0) * Real.exp (K * u) := by
  intro u hu
  have h := dist_le_of_trajectories_ODE_of_mem (v := fun _ ↦ W) (s := fun _ ↦ S)
    (fun _ _ ↦ hW) (fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hf t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht ↦ hfS t (Ico_subset_Icc_self ht))
    (fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hg t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht ↦ hgS t (Ico_subset_Icc_self ht)) le_rfl u hu
  simpa using h

private lemma exists_Icc_subset_of_mem {J : Set ℝ} (hJ : IsOpen J) (hJc : J.OrdConnected)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ J) (ht₁ : t₁ ∈ J) :
    ∃ a b : ℝ, Icc a b ⊆ J ∧ t₀ ∈ Ioo a b ∧ t₁ ∈ Ioo a b := by
  have hmin : min t₀ t₁ ∈ J := by rcases min_choice t₀ t₁ with h | h <;> rw [h] <;> assumption
  have hmax : max t₀ t₁ ∈ J := by rcases max_choice t₀ t₁ with h | h <;> rw [h] <;> assumption
  obtain ⟨l, l', ⟨hl, hl'⟩, hlJ⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hJ.mem_nhds hmin)
  obtain ⟨u', u, ⟨hu', hu⟩, huJ⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hJ.mem_nhds hmax)
  refine ⟨(l + min t₀ t₁) / 2, (max t₀ t₁ + u) / 2,
    hJc.out (hlJ ⟨by linarith, by linarith⟩) (huJ ⟨by linarith, by linarith⟩), ?_, ?_⟩ <;>
    constructor <;> linarith [min_le_left t₀ t₁, min_le_right t₀ t₁, le_max_left t₀ t₁,
      le_max_right t₀ t₁]

/-- **Localisation of a family of solutions.** Let `V` be locally Lipschitz on an open subset
`U` of a finite-dimensional real normed space `E`, let `J` be an open interval containing `t₀`,
let `U₀ ⊆ E` be any set, and let `θ : ℝ × E → E` map `J ×ˢ U₀` into `U`, where for every
`x ∈ U₀` the curve `t ↦ θ (t, x)` is an integral curve of `V` on `J` with `θ (t₀, x) = x`. Then
for every `t₁ ∈ J` and `x₁ ∈ U₀` there are `a, b` with `[a, b] ⊆ J` and `t₀, t₁ ∈ (a, b)`, a radius
`r > 0`, a compact set `C ⊆ U` and a constant `L` such that `θ` maps
`[a, b] ×ˢ (closedBall x₁ r ∩ U₀)` into `C` and, for every `s ∈ [a, b]`, the map
`x ↦ θ (s, x)` is `L`-Lipschitz on `closedBall x₁ r ∩ U₀`. -/
theorem exists_box_lipschitzOnWith_solutions [FiniteDimensional ℝ E] {U U₀ : Set E}
    {J : Set ℝ} {V : E → E} {θ : ℝ × E → E} {t₀ t₁ : ℝ} {x₁ : E} (hU : IsOpen U)
    (hJ : IsOpen J) (hJc : J.OrdConnected) (hV : LocallyLipschitzOn U V)
    (hmaps : MapsTo θ (J ×ˢ U₀) U) (hθ₀ : ∀ x ∈ U₀, θ (t₀, x) = x)
    (hθ : ∀ x ∈ U₀, IsIntegralCurveOn (fun t ↦ θ (t, x)) (fun _ ↦ V) J)
    (ht₀ : t₀ ∈ J) (ht₁ : t₁ ∈ J) (hx₁ : x₁ ∈ U₀) :
    ∃ a b r : ℝ, ∃ C : Set E, ∃ L : ℝ≥0, Icc a b ⊆ J ∧ t₀ ∈ Ioo a b ∧ t₁ ∈ Ioo a b ∧
      0 < r ∧ IsCompact C ∧ C ⊆ U ∧ MapsTo θ (Icc a b ×ˢ (closedBall x₁ r ∩ U₀)) C ∧
      ∀ s ∈ Icc a b, LipschitzOnWith L (fun x ↦ θ (s, x)) (closedBall x₁ r ∩ U₀) := by
  obtain ⟨a, b, hab, ht₀ab, ht₁ab⟩ := exists_Icc_subset_of_mem hJ hJc ht₀ ht₁
  -- the compact trajectory through `x₁` and a compact thickening of it inside `U`
  set K₁ : Set E := (fun s ↦ θ (s, x₁)) '' Icc a b with hK₁
  have hK₁c : IsCompact K₁ :=
    isCompact_Icc.image_of_continuousOn ((hθ x₁ hx₁).continuousOn.mono hab)
  have hK₁U : K₁ ⊆ U := by
    rintro _ ⟨s, hs, rfl⟩
    exact hmaps ⟨hab hs, hx₁⟩
  obtain ⟨c, hc, hcU⟩ := hK₁c.exists_cthickening_subset_open hU hK₁U
  set C : Set E := cthickening c K₁ with hCdef
  have hC : IsCompact C := hK₁c.cthickening
  obtain ⟨K, hK⟩ := (hV.mono hcU).exists_lipschitzOnWith_of_compact hC
  have hKneg : LipschitzOnWith K (fun y ↦ -V y) C :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      rw [dist_neg_neg]
      exact hK.dist_le_mul x hx y hy
  have hball : ∀ s ∈ Icc a b, closedBall (θ (s, x₁)) c ⊆ C := fun s hs ↦
    closedBall_subset_cthickening (mem_image_of_mem (fun s ↦ θ (s, x₁)) hs) c
  set T : ℝ := b - a with hTdef
  have hexp : ∀ u, u ≤ T → Real.exp (K * u) ≤ Real.exp (K * T) := fun u hu ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu K.2)
  set r : ℝ := c / (2 * Real.exp (K * T)) with hrdef
  have hr : 0 < r := by positivity
  have hrc : r * Real.exp (K * T) < c := by
    have : r * Real.exp (K * T) = c / 2 := by
      rw [hrdef]
      field_simp
    linarith
  -- time-shifted solutions, forward and backward from `t₀`
  have hfwd : ∀ x ∈ U₀, ∀ u ∈ Icc 0 (b - t₀),
      HasDerivAt (fun u ↦ θ (t₀ + u, x)) (V (θ (t₀ + u, x))) u := fun x hx ↦
    hasDerivAt_comp_const_add_of_isIntegralCurveOn hJ (hθ x hx) fun τ hτ ↦
      hab ⟨by linarith [hτ.1, ht₀ab.1], by linarith [hτ.2]⟩
  have hbwd : ∀ x ∈ U₀, ∀ u ∈ Icc 0 (t₀ - a),
      HasDerivAt (fun u ↦ θ (t₀ - u, x)) ((fun y ↦ -V y) (θ (t₀ - u, x))) u := fun x hx ↦
    hasDerivAt_comp_const_sub_of_isIntegralCurveOn hJ (hθ x hx) fun τ hτ ↦
      hab ⟨by linarith [hτ.1], by linarith [hτ.2, ht₀ab.2]⟩
  -- the solutions from `closedBall x₁ r ∩ U₀` stay in the `c`-tube around `θ (·, x₁)`
  have hmapsC : MapsTo θ (Icc a b ×ˢ (closedBall x₁ r ∩ U₀)) C := by
    rintro ⟨s, x⟩ ⟨hs, hxr, hx⟩
    have hd : dist x₁ x ≤ r := by rw [dist_comm]; exact hxr
    rcases le_total t₀ s with hts | hts
    · have key := mem_closedBall_of_tube (W := V) (C := C) (c := c) (T := b - t₀)
        (by linarith [ht₀ab.2]) hc hK
        (fun u hu ↦ hball _ ⟨by linarith [hu.1, ht₀ab.1], by linarith [hu.2]⟩)
        (hfwd x₁ hx₁) (hfwd x hx)
        (by
          simp only [add_zero, hθ₀ x₁ hx₁, hθ₀ x hx]
          calc dist x₁ x * Real.exp (K * (b - t₀)) ≤ r * Real.exp (K * T) :=
                mul_le_mul hd (hexp _ (by linarith [ht₀ab.1])) (Real.exp_pos _).le hr.le
            _ < c := hrc)
        (s - t₀) ⟨by linarith, by linarith [hs.2]⟩
      have e : t₀ + (s - t₀) = s := by ring
      simp only [e] at key
      exact hball s hs key
    · have key := mem_closedBall_of_tube (W := fun y ↦ -V y) (C := C) (c := c) (T := t₀ - a)
        (by linarith [ht₀ab.1]) hc hKneg
        (fun u hu ↦ hball _ ⟨by linarith [hu.2], by linarith [hu.1, ht₀ab.2]⟩)
        (hbwd x₁ hx₁) (hbwd x hx)
        (by
          simp only [sub_zero, hθ₀ x₁ hx₁, hθ₀ x hx]
          calc dist x₁ x * Real.exp (K * (t₀ - a)) ≤ r * Real.exp (K * T) :=
                mul_le_mul hd (hexp _ (by linarith [ht₀ab.2])) (Real.exp_pos _).le hr.le
            _ < c := hrc)
        (t₀ - s) ⟨by linarith, by linarith [hs.1]⟩
      have e : t₀ - (t₀ - s) = s := by ring
      simp only [e] at key
      exact hball s hs key
  refine ⟨a, b, r, C, ⟨Real.exp (K * T), (Real.exp_pos _).le⟩, hab, ht₀ab, ht₁ab, hr, hC,
    hcU, hmapsC, fun s hs ↦ LipschitzOnWith.of_dist_le_mul fun x hx x' hx' ↦ ?_⟩
  change dist (θ (s, x)) (θ (s, x')) ≤ Real.exp (K * T) * dist x x'
  rcases le_total t₀ s with hts | hts
  · have key := dist_le_mul_exp_of_lipschitzOnWith (W := V) (S := C) (T := b - t₀) hK
      (hfwd x hx.2) (hfwd x' hx'.2)
      (fun u hu ↦ hmapsC ⟨⟨by linarith [hu.1, ht₀ab.1], by linarith [hu.2]⟩, hx⟩)
      (fun u hu ↦ hmapsC ⟨⟨by linarith [hu.1, ht₀ab.1], by linarith [hu.2]⟩, hx'⟩)
      (s - t₀) ⟨by linarith, by linarith [hs.2]⟩
    have e : t₀ + (s - t₀) = s := by ring
    simp only [add_zero, hθ₀ x hx.2, hθ₀ x' hx'.2, e] at key
    calc dist (θ (s, x)) (θ (s, x')) ≤ dist x x' * Real.exp (K * (s - t₀)) := key
      _ ≤ Real.exp (K * T) * dist x x' := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hexp _ (by linarith [hs.2, ht₀ab.1])) dist_nonneg
  · have key := dist_le_mul_exp_of_lipschitzOnWith (W := fun y ↦ -V y) (S := C)
      (T := t₀ - a) hKneg (hbwd x hx.2) (hbwd x' hx'.2)
      (fun u hu ↦ hmapsC ⟨⟨by linarith [hu.2], by linarith [hu.1, ht₀ab.2]⟩, hx⟩)
      (fun u hu ↦ hmapsC ⟨⟨by linarith [hu.2], by linarith [hu.1, ht₀ab.2]⟩, hx'⟩)
      (t₀ - s) ⟨by linarith, by linarith [hs.1]⟩
    have e : t₀ - (t₀ - s) = s := by ring
    simp only [sub_zero, hθ₀ x hx.2, hθ₀ x' hx'.2, e] at key
    calc dist (θ (s, x)) (θ (s, x')) ≤ dist x x' * Real.exp (K * (t₀ - s)) := key
      _ ≤ Real.exp (K * T) * dist x x' := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hexp _ (by linarith [hs.1, ht₀ab.2])) dist_nonneg

/-- **Continuous dependence on initial data.** Let `V` be locally Lipschitz on an open subset
`U` of a finite-dimensional real normed space `E`, let `J` be an open interval containing `t₀`,
let `U₀ ⊆ E` be any set, and let `θ : ℝ × E → E` map `J ×ˢ U₀` into `U`, where for every
`x ∈ U₀` the curve `t ↦ θ (t, x)` is an integral curve of `V` on `J` with `θ (t₀, x) = x`. Then
`θ` is continuous on `J ×ˢ U₀`. -/
theorem continuousOn_solutions_of_locallyLipschitzOn [FiniteDimensional ℝ E] {U U₀ : Set E}
    {J : Set ℝ} {V : E → E} {θ : ℝ × E → E} {t₀ : ℝ} (hU : IsOpen U) (hJ : IsOpen J)
    (hJc : J.OrdConnected) (hV : LocallyLipschitzOn U V) (hmaps : MapsTo θ (J ×ˢ U₀) U)
    (hθ₀ : ∀ x ∈ U₀, θ (t₀, x) = x)
    (hθ : ∀ x ∈ U₀, IsIntegralCurveOn (fun t ↦ θ (t, x)) (fun _ ↦ V) J) (ht₀ : t₀ ∈ J) :
    ContinuousOn θ (J ×ˢ U₀) := by
  rintro ⟨t₁, x₁⟩ ⟨ht₁, hx₁⟩
  obtain ⟨a, b, r, C, L, hab, -, ht₁ab, hr, -, -, -, hL⟩ :=
    exists_box_lipschitzOnWith_solutions hU hJ hJc hV hmaps hθ₀ hθ ht₀ ht₁ hx₁
  have hcont : ContinuousOn θ (Icc a b ×ˢ (closedBall x₁ r ∩ U₀)) :=
    continuousOn_prod_of_continuousOn_lipschitzOnWith' θ L hL
      fun x hx ↦ (hθ x hx.2).continuousOn.mono hab
  refine (hcont (t₁, x₁) ⟨Ioo_subset_Icc_self ht₁ab, mem_closedBall_self hr.le, hx₁⟩
    ).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr ⟨Ioo a b ×ˢ ball x₁ r,
      isOpen_Ioo.prod isOpen_ball, ⟨ht₁ab, mem_ball_self hr⟩, ?_⟩)
  rintro ⟨s, x⟩ ⟨⟨hs, hx⟩, -, hxU⟩
  exact ⟨Ioo_subset_Icc_self hs, ball_subset_closedBall hx, hxU⟩

/-- A map that is `C¹` on an open set is locally Lipschitz there. -/
theorem _root_.ContDiffOn.locallyLipschitzOn_of_isOpen {𝕂 F G : Type*} [RCLike 𝕂]
    [NormedAddCommGroup F] [NormedSpace 𝕂 F] [NormedAddCommGroup G] [NormedSpace 𝕂 G]
    {f : F → G} {s : Set F} (hf : ContDiffOn 𝕂 1 f s) (hs : IsOpen s) :
    LocallyLipschitzOn s f := by
  intro x hx
  obtain ⟨K, t, ht, hK⟩ := (hf.contDiffAt (hs.mem_nhds hx)).exists_lipschitzOnWith
  exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hK⟩

/-- **Continuous dependence on initial data for a `C¹` field.** Let `V` be `C¹` on an open
subset `U` of a finite-dimensional real normed space `E`, let `J` be an open interval containing
`t₀`, let `U₀ ⊆ E` be any set, and let `θ : ℝ × E → E` map `J ×ˢ U₀` into `U`, where for every
`x ∈ U₀` the curve `t ↦ θ (t, x)` is an integral curve of `V` on `J` with `θ (t₀, x) = x`. Then
`θ` is continuous on `J ×ˢ U₀`. -/
theorem continuousOn_solutions_of_contDiffOn [FiniteDimensional ℝ E] {U U₀ : Set E}
    {J : Set ℝ} {V : E → E} {θ : ℝ × E → E} {t₀ : ℝ} (hU : IsOpen U) (hJ : IsOpen J)
    (hJc : J.OrdConnected) (hV : ContDiffOn ℝ 1 V U) (hmaps : MapsTo θ (J ×ˢ U₀) U)
    (hθ₀ : ∀ x ∈ U₀, θ (t₀, x) = x)
    (hθ : ∀ x ∈ U₀, IsIntegralCurveOn (fun t ↦ θ (t, x)) (fun _ ↦ V) J) (ht₀ : t₀ ∈ J) :
    ContinuousOn θ (J ×ˢ U₀) :=
  continuousOn_solutions_of_locallyLipschitzOn hU hJ hJc (hV.locallyLipschitzOn_of_isOpen hU)
    hmaps hθ₀ hθ ht₀

/-! ### The solution operator of a linear equation with a parameter -/

section Linear

variable {X : Type*}

/-- The Picard iterates of the operator-valued linear equation `Φ' = A (t, x) ∘ Φ` with
`Φ (t₀) = id`, where `x` is a parameter: `Φ₀ (t, x) = id` and
`Φₘ₊₁ (t, x) = id + ∫ s in t₀..t, A (s, x) ∘ Φₘ (s, x)`. -/
def linearPicardIterate (A : ℝ × X → E →L[ℝ] E) (t₀ : ℝ) : ℕ → ℝ × X → E →L[ℝ] E
  | 0 => fun _ ↦ ContinuousLinearMap.id ℝ E
  | m + 1 => fun q ↦ ContinuousLinearMap.id ℝ E +
      ∫ s in t₀..q.1, (A (s, q.2)).comp (linearPicardIterate A t₀ m (s, q.2))

/-- The zeroth Picard iterate is the identity. -/
@[simp]
theorem linearPicardIterate_zero (A : ℝ × X → E →L[ℝ] E) (t₀ : ℝ) (q : ℝ × X) :
    linearPicardIterate A t₀ 0 q = ContinuousLinearMap.id ℝ E :=
  rfl

/-- The recursion for the Picard iterates:
`Φₘ₊₁ (t, x) = id + ∫ s in t₀..t, A (s, x) ∘ Φₘ (s, x)`. -/
theorem linearPicardIterate_succ (A : ℝ × X → E →L[ℝ] E) (t₀ : ℝ) (m : ℕ) (t : ℝ) (x : X) :
    linearPicardIterate A t₀ (m + 1) (t, x) = ContinuousLinearMap.id ℝ E +
      ∫ s in t₀..t, (A (s, x)).comp (linearPicardIterate A t₀ m (s, x)) :=
  rfl

/-- The solution operator of the linear equation `w' = A (t, x) w`, `w (t₀) = v`: the limit of
the Picard iterates `linearPicardIterate A t₀ m (t, x)` as `m → ∞`, taken with `limUnder`, so
that its value is arbitrary where the iterates do not converge. When `E` is complete, `S` is
compact, `t₀ ∈ [a, b]` and `A` is continuous on `[a, b] ×ˢ S`, the iterates converge uniformly
on `[a, b] ×ˢ S` (`ODE.tendstoUniformlyOn_linearPicardIterate`). -/
def linearSolutionOperator (A : ℝ × X → E →L[ℝ] E) (t₀ : ℝ) (q : ℝ × X) : E →L[ℝ] E :=
  limUnder atTop fun m ↦ linearPicardIterate A t₀ m q

variable [TopologicalSpace X] {A : ℝ × X → E →L[ℝ] E} {a b t₀ : ℝ}
  {S : Set X}

private lemma continuousOn_linearPicardIterate (ht₀ : t₀ ∈ Icc a b)
    (hA : ContinuousOn A (Icc a b ×ˢ S)) (m : ℕ) :
    ContinuousOn (linearPicardIterate A t₀ m) (Icc a b ×ˢ S) := by
  induction m with
  | zero => exact continuousOn_const
  | succ m ih =>
    exact continuousOn_const.add (intervalIntegral.continuousOn_primitive_Icc_prod
      (f := fun p ↦ (A p).comp (linearPicardIterate A t₀ m p)) ht₀ (hA.clm_comp ih))

private lemma intervalIntegrable_clm_comp {Φ : ℝ × X → E →L[ℝ] E} (ht₀ : t₀ ∈ Icc a b)
    (hA : ContinuousOn A (Icc a b ×ˢ S)) (hΦ : ContinuousOn Φ (Icc a b ×ˢ S)) {t : ℝ} {x : X}
    (hq : (t, x) ∈ Icc a b ×ˢ S) :
    IntervalIntegrable (fun s ↦ (A (s, x)).comp (Φ (s, x))) volume t₀ t := by
  have h : ContinuousOn (fun s ↦ (A (s, x)).comp (Φ (s, x))) (Icc a b) :=
    (hA.clm_comp hΦ).comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, hq.2⟩
  exact (h.mono (uIcc_subset_Icc ht₀ hq.1)).intervalIntegrable

private lemma norm_linearPicardIterate_succ_sub_le (ht₀ : t₀ ∈ Icc a b)
    (hA : ContinuousOn A (Icc a b ×ˢ S)) {M : ℝ} (hM : ∀ q ∈ Icc a b ×ˢ S, ‖A q‖ ≤ M)
    (m : ℕ) : ∀ q ∈ Icc a b ×ˢ S,
      ‖linearPicardIterate A t₀ (m + 1) q - linearPicardIterate A t₀ m q‖ ≤
        (M * |q.1 - t₀|) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  induction m with
  | zero =>
    rintro ⟨t, x⟩ hq
    simp only [linearPicardIterate_succ, linearPicardIterate_zero, ContinuousLinearMap.comp_id,
      add_sub_cancel_left, zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦
      hM _ ⟨uIcc_subset_Icc ht₀ hq.1 (uIoc_subset_uIcc hs), hq.2⟩
  | succ m ih =>
    rintro ⟨t, x⟩ hq
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ hq)
    have hint := fun k ↦ intervalIntegrable_clm_comp ht₀ hA
      (continuousOn_linearPicardIterate ht₀ hA k) hq
    have hdiff : linearPicardIterate A t₀ (m + 1 + 1) (t, x) -
        linearPicardIterate A t₀ (m + 1) (t, x) = ∫ s in t₀..t, (A (s, x)).comp
          (linearPicardIterate A t₀ (m + 1) (s, x) - linearPicardIterate A t₀ m (s, x)) := by
      rw [linearPicardIterate_succ A t₀ (m + 1) t x, linearPicardIterate_succ A t₀ m t x,
        add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (hint (m + 1)) (hint m)]
      simp only [ContinuousLinearMap.comp_sub]
    set c : ℝ := M ^ (m + 2) / ((m + 1).factorial : ℝ) with hc
    have hbound : ∀ s ∈ Ι t₀ t, ‖(A (s, x)).comp (linearPicardIterate A t₀ (m + 1) (s, x) -
        linearPicardIterate A t₀ m (s, x))‖ ≤ c * |s - t₀| ^ (m + 1) := by
      intro s hs
      have hs' : (s, x) ∈ Icc a b ×ˢ S :=
        ⟨uIcc_subset_Icc ht₀ hq.1 (uIoc_subset_uIcc hs), hq.2⟩
      calc _ ≤ ‖A (s, x)‖ * ‖linearPicardIterate A t₀ (m + 1) (s, x) -
              linearPicardIterate A t₀ m (s, x)‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ M * ((M * |s - t₀|) ^ (m + 1) / ((m + 1).factorial : ℝ)) :=
          mul_le_mul (hM _ hs') (ih _ hs') (norm_nonneg _) hM0
        _ = c * |s - t₀| ^ (m + 1) := by rw [hc, mul_pow]; ring
    rw [hdiff]
    refine (intervalIntegral.norm_integral_le_abs_of_norm_le
      (ae_restrict_of_forall_mem measurableSet_uIoc hbound)
      (Continuous.intervalIntegrable (by fun_prop) _ _)).trans_eq ?_
    rw [intervalIntegral.abs_intervalIntegral_eq, integral_const_mul, integral_pow_abs_sub_uIoc,
      abs_of_nonneg (by positivity), hc, Nat.factorial_succ (m + 1)]
    push_cast
    field_simp
    ring

omit [TopologicalSpace X] in
private lemma linearPicardIterate_eq_add_sum (m : ℕ) (q : ℝ × X) :
    linearPicardIterate A t₀ m q = ContinuousLinearMap.id ℝ E +
      ∑ n ∈ Finset.range m,
        (linearPicardIterate A t₀ (n + 1) q - linearPicardIterate A t₀ n q) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    abel

private lemma norm_linearPicardIterate_le (ht₀ : t₀ ∈ Icc a b)
    (hA : ContinuousOn A (Icc a b ×ˢ S)) {M : ℝ} (hM : ∀ q ∈ Icc a b ×ˢ S, ‖A q‖ ≤ M)
    (m : ℕ) {q : ℝ × X} (hq : q ∈ Icc a b ×ˢ S) :
    ‖linearPicardIterate A t₀ m q‖ ≤ Real.exp (M * |q.1 - t₀|) := by
  have hy : 0 ≤ M * |q.1 - t₀| := mul_nonneg ((norm_nonneg _).trans (hM q hq)) (abs_nonneg _)
  calc ‖linearPicardIterate A t₀ m q‖ ≤ ‖ContinuousLinearMap.id ℝ E‖ + ∑ n ∈ Finset.range m,
        ‖linearPicardIterate A t₀ (n + 1) q - linearPicardIterate A t₀ n q‖ := by
        rw [linearPicardIterate_eq_add_sum]
        exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ 1 + ∑ n ∈ Finset.range m, (M * |q.1 - t₀|) ^ (n + 1) / ((n + 1).factorial : ℝ) :=
        add_le_add ContinuousLinearMap.norm_id_le (Finset.sum_le_sum fun n _ ↦
          norm_linearPicardIterate_succ_sub_le ht₀ hA hM n q hq)
    _ = ∑ n ∈ Finset.range (m + 1), (M * |q.1 - t₀|) ^ n / (n.factorial : ℝ) := by
        rw [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
          add_comm]
    _ ≤ Real.exp (M * |q.1 - t₀|) := Real.sum_le_exp_of_nonneg hy _

private lemma tendstoUniformlyOn_linearPicardIterate_tsum [CompleteSpace E] (ht₀ : t₀ ∈ Icc a b)
    (hA : ContinuousOn A (Icc a b ×ˢ S)) {M : ℝ} (hM : ∀ q ∈ Icc a b ×ˢ S, ‖A q‖ ≤ M) :
    TendstoUniformlyOn (fun m ↦ linearPicardIterate A t₀ m)
      (fun q ↦ ContinuousLinearMap.id ℝ E + ∑' n,
        (linearPicardIterate A t₀ (n + 1) q - linearPicardIterate A t₀ n q))
      atTop (Icc a b ×ˢ S) := by
  have hu : Summable fun n : ℕ ↦ (M * (b - a)) ^ (n + 1) / ((n + 1).factorial : ℝ) :=
    (summable_nat_add_iff (f := fun n : ℕ ↦ (M * (b - a)) ^ n / (n.factorial : ℝ)) 1).mpr
      (Real.summable_pow_div_factorial _)
  have hfu : ∀ n, ∀ q ∈ Icc a b ×ˢ S,
      ‖linearPicardIterate A t₀ (n + 1) q - linearPicardIterate A t₀ n q‖ ≤
        (M * (b - a)) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    intro n q hq
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM q hq)
    refine (norm_linearPicardIterate_succ_sub_le ht₀ hA hM n q hq).trans ?_
    gcongr
    rw [abs_le]
    constructor <;> linarith [hq.1.1, hq.1.2, ht₀.1, ht₀.2]
  have h := tendstoUniformlyOn_tsum_nat hu hfu
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with m hm q hq
  rw [linearPicardIterate_eq_add_sum m q, dist_add_left]
  exact hm q hq

private lemma linearSolutionOperator_eq_add_tsum [CompleteSpace E] (ht₀ : t₀ ∈ Icc a b)
    (hA : ContinuousOn A (Icc a b ×ˢ S)) {M : ℝ} (hM : ∀ q ∈ Icc a b ×ˢ S, ‖A q‖ ≤ M)
    {q : ℝ × X} (hq : q ∈ Icc a b ×ˢ S) :
    linearSolutionOperator A t₀ q = ContinuousLinearMap.id ℝ E + ∑' n,
      (linearPicardIterate A t₀ (n + 1) q - linearPicardIterate A t₀ n q) :=
  ((tendstoUniformlyOn_linearPicardIterate_tsum ht₀ hA hM).tendsto_at hq).limUnder_eq

/-- If `A : ℝ × X → (E →L[ℝ] E)` is continuous on `[a, b] ×ˢ S`, with `S` compact, `E` a real
Banach space and `t₀ ∈ [a, b]`, then the Picard iterates `linearPicardIterate A t₀ m` converge
to `linearSolutionOperator A t₀` uniformly on `[a, b] ×ˢ S`. -/
theorem tendstoUniformlyOn_linearPicardIterate [CompleteSpace E]
    (hS : IsCompact S) (ht₀ : t₀ ∈ Icc a b)
    (hA : ContinuousOn A (Icc a b ×ˢ S)) :
    TendstoUniformlyOn (fun m ↦ linearPicardIterate A t₀ m) (linearSolutionOperator A t₀) atTop
      (Icc a b ×ˢ S) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hS).exists_bound_of_continuousOn hA
  exact (tendstoUniformlyOn_linearPicardIterate_tsum ht₀ hA hM).congr_right fun q hq ↦
    (linearSolutionOperator_eq_add_tsum ht₀ hA hM hq).symm

/-- Near each parameter value, a coefficient continuous on `[a, b] ×ˢ S` is bounded on
`[a, b] ×ˢ (N ∩ S)` for some neighbourhood `N`. -/
private lemma exists_bound_nhds (ht₀ : t₀ ∈ Icc a b) (hA : ContinuousOn A (Icc a b ×ˢ S))
    {x : X} (hx : x ∈ S) : ∃ M : ℝ, ∃ N ∈ 𝓝 x, ∀ q ∈ Icc a b ×ˢ (N ∩ S), ‖A q‖ ≤ M := by
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  let g : S × ℝ → ℝ := fun p ↦ ‖A (projIcc a b hab p.2, p.1)‖
  have hg : Continuous g :=
    (hA.comp_continuous
      ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)).prodMk
        (continuous_subtype_val.comp continuous_fst)) fun p ↦ ⟨(projIcc a b hab p.2).2, p.1.2⟩).norm
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hA.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, hx⟩)
  have hev : ∀ᶠ y in 𝓝 (⟨x, hx⟩ : S), ∀ s ∈ Icc a b, g (y, s) < M₀ + 1 :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun s hs ↦
      hg.continuousAt.eventually_lt continuousAt_const (by
        have h := hM₀ s hs
        simp only [Function.comp_apply, id_eq] at h
        simp only [g, projIcc_of_mem hab hs]
        linarith)
  obtain ⟨N, hN, hNsub⟩ := (mem_nhds_subtype S _ _).mp hev
  refine ⟨M₀ + 1, N, hN, ?_⟩
  rintro ⟨s, y⟩ ⟨hs, hyN, hyS⟩
  have h := hNsub (show ((⟨y, hyS⟩ : S) : X) ∈ N from hyN) s hs
  simp only [g, projIcc_of_mem hab hs] at h
  exact h.le

/-- **Joint continuity of the solution operator.** If `A : ℝ × X → (E →L[ℝ] E)` is continuous on
`[a, b] ×ˢ S`, with `E` a real Banach space and `t₀ ∈ [a, b]`, then
`(t, x) ↦ linearSolutionOperator A t₀ (t, x)` is continuous on `[a, b] ×ˢ S` for the operator
norm. -/
theorem continuousOn_linearSolutionOperator [CompleteSpace E] (ht₀ : t₀ ∈ Icc a b)
    (hA : ContinuousOn A (Icc a b ×ˢ S)) :
    ContinuousOn (linearSolutionOperator A t₀) (Icc a b ×ˢ S) := by
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  obtain ⟨M, N, hN, hM⟩ := exists_bound_nhds ht₀ hA hx
  have hA' : ContinuousOn A (Icc a b ×ˢ (N ∩ S)) :=
    hA.mono (prod_mono subset_rfl inter_subset_right)
  have hunif := (tendstoUniformlyOn_linearPicardIterate_tsum ht₀ hA' hM).congr_right
    fun q hq ↦ (linearSolutionOperator_eq_add_tsum ht₀ hA' hM hq).symm
  have hc := hunif.continuousOn
    (Frequently.of_forall fun m ↦ continuousOn_linearPicardIterate ht₀ hA' m)
  refine (hc (t, x) ⟨ht, mem_of_mem_nhds hN, hx⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨univ ×ˢ N, prod_mem_nhds univ_mem hN, ?_⟩)
  rintro ⟨s, y⟩ ⟨⟨-, hyN⟩, hs, hyS⟩
  exact ⟨hs, hyN, hyS⟩

private lemma continuousOn_prod_singleton {x : X}
    (hA : ContinuousOn (fun s ↦ A (s, x)) (Icc a b)) : ContinuousOn A (Icc a b ×ˢ {x}) := by
  refine (hA.comp continuousOn_fst mapsTo_fst_prod).congr fun q hq ↦ ?_
  obtain ⟨t, y⟩ := q
  obtain rfl : y = x := hq.2
  rfl

omit [TopologicalSpace X] in
/-- The solution operator equals the identity at the initial time: for every `x`,
`linearSolutionOperator A t₀ (t₀, x) = id`. -/
@[simp]
theorem linearSolutionOperator_self (A : ℝ × X → E →L[ℝ] E) (t₀ : ℝ) (x : X) :
    linearSolutionOperator A t₀ (t₀, x) = ContinuousLinearMap.id ℝ E := by
  have h : ∀ m, linearPicardIterate A t₀ m (t₀, x) = ContinuousLinearMap.id ℝ E := by
    rintro (_ | m) <;> simp [linearPicardIterate_succ]
  simp only [linearSolutionOperator, h]
  exact tendsto_const_nhds.limUnder_eq

/-- **Bound on the solution operator.** Let `E` be a real Banach space, `t₀, t ∈ [a, b]` and
`x : X`, and suppose `s ↦ A (s, x)` is continuous on `[a, b]` with `‖A (s, x)‖ ≤ M` there. Then
`‖linearSolutionOperator A t₀ (t, x)‖ ≤ exp (M |t - t₀|)`. -/
theorem norm_linearSolutionOperator_le [CompleteSpace E] {x : X} {t M : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (ht : t ∈ Icc a b) (hA : ContinuousOn (fun s ↦ A (s, x)) (Icc a b))
    (hM : ∀ s ∈ Icc a b, ‖A (s, x)‖ ≤ M) :
    ‖linearSolutionOperator A t₀ (t, x)‖ ≤ Real.exp (M * |t - t₀|) := by
  have hA' := continuousOn_prod_singleton hA
  have hM' : ∀ q ∈ Icc a b ×ˢ {x}, ‖A q‖ ≤ M := by
    rintro ⟨s, y⟩ ⟨hs, rfl⟩
    exact hM s hs
  have h := (tendstoUniformlyOn_linearPicardIterate isCompact_singleton ht₀ hA').tendsto_at
    (show (t, x) ∈ Icc a b ×ˢ {x} from ⟨ht, rfl⟩)
  exact le_of_tendsto' h.norm fun m ↦ norm_linearPicardIterate_le ht₀ hA' hM' m ⟨ht, rfl⟩

/-- **Integral equation of the solution operator.** Let `E` be a real Banach space,
`t₀, t ∈ [a, b]` and `x : X`, and suppose `s ↦ A (s, x)` is continuous on `[a, b]`. Then
`W (t, x) = id + ∫ s in t₀..t, A (s, x) ∘ W (s, x)`, where `W = linearSolutionOperator A t₀`. -/
theorem linearSolutionOperator_eq_add_integral [CompleteSpace E]
    {x : X} {t : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (ht : t ∈ Icc a b) (hA : ContinuousOn (fun s ↦ A (s, x)) (Icc a b)) :
    linearSolutionOperator A t₀ (t, x) = ContinuousLinearMap.id ℝ E +
      ∫ s in t₀..t, (A (s, x)).comp (linearSolutionOperator A t₀ (s, x)) := by
  have hA' := continuousOn_prod_singleton hA
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_singleton).exists_bound_of_continuousOn hA'
  have hunif := tendstoUniformlyOn_linearPicardIterate isCompact_singleton ht₀ hA'
  have hsub : Ι t₀ t ⊆ Icc a b := uIoc_subset_uIcc.trans (uIcc_subset_Icc ht₀ ht)
  have hmem : ∀ s ∈ Icc a b, (s, x) ∈ Icc a b ×ˢ ({x} : Set X) := fun s hs ↦
    ⟨hs, mem_singleton x⟩
  have h₁ : Tendsto (fun m ↦ linearPicardIterate A t₀ (m + 1) (t, x)) atTop
      (𝓝 (linearSolutionOperator A t₀ (t, x))) :=
    (hunif.tendsto_at (hmem t ht)).comp (tendsto_add_atTop_nat 1)
  refine tendsto_nhds_unique h₁ ?_
  simp only [linearPicardIterate_succ]
  refine tendsto_const_nhds.add (intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ M * Real.exp (M * (b - a))) (Eventually.of_forall fun m ↦ ?_)
    (Eventually.of_forall fun m ↦ ae_of_all _ fun s hs ↦ ?_) intervalIntegrable_const
    (ae_of_all _ fun s hs ↦ ?_))
  · have hc : ContinuousOn (fun s ↦ (A (s, x)).comp (linearPicardIterate A t₀ m (s, x)))
        (Icc a b) :=
      (hA'.clm_comp (continuousOn_linearPicardIterate ht₀ hA' m)).comp
        (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, rfl⟩
    exact (hc.mono hsub).aestronglyMeasurable measurableSet_uIoc
  · have hs' : (s, x) ∈ Icc a b ×ˢ {x} := ⟨hsub hs, rfl⟩
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ hs')
    calc ‖(A (s, x)).comp (linearPicardIterate A t₀ m (s, x))‖
        ≤ ‖A (s, x)‖ * ‖linearPicardIterate A t₀ m (s, x)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M * Real.exp (M * |s - t₀|) :=
          mul_le_mul (hM _ hs') (norm_linearPicardIterate_le ht₀ hA' hM m hs') (norm_nonneg _)
            hM0
      _ ≤ M * Real.exp (M * (b - a)) := by
          gcongr
          rw [abs_le]
          constructor <;> linarith [(hsub hs).1, (hsub hs).2, ht₀.1, ht₀.2]
  · exact ((continuous_const.clm_comp continuous_id).tendsto _).comp
      (hunif.tendsto_at (hmem s (hsub hs)))

/-- **Differential equation of the solution operator.** Let `E` be a real Banach space,
`t₀ ∈ [a, b]`, `t ∈ (a, b)` and `x : X`, and suppose `s ↦ A (s, x)` is continuous on `[a, b]`.
Then `s ↦ linearSolutionOperator A t₀ (s, x)` has derivative
`A (t, x) ∘ linearSolutionOperator A t₀ (t, x)` at `t`. -/
theorem hasDerivAt_linearSolutionOperator [CompleteSpace E] {x : X} {t : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (ht : t ∈ Ioo a b) (hA : ContinuousOn (fun s ↦ A (s, x)) (Icc a b)) :
    HasDerivAt (fun s ↦ linearSolutionOperator A t₀ (s, x))
      ((A (t, x)).comp (linearSolutionOperator A t₀ (t, x))) t := by
  have hW : ContinuousOn (fun s ↦ linearSolutionOperator A t₀ (s, x)) (Icc a b) :=
    (continuousOn_linearSolutionOperator ht₀
      (continuousOn_prod_singleton hA)).comp (continuousOn_id.prodMk continuousOn_const)
        fun s hs ↦ ⟨hs, rfl⟩
  have hF : ContinuousOn (fun s ↦ (A (s, x)).comp (linearSolutionOperator A t₀ (s, x)))
      (Icc a b) := hA.clm_comp hW
  have hderiv := intervalIntegral.integral_hasDerivAt_right
    ((hF.mono (uIcc_subset_Icc ht₀ (Ioo_subset_Icc_self ht))).intervalIntegrable)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hF.mono Ioo_subset_Icc_self) t ht)
    (hF.continuousAt (Icc_mem_nhds ht.1 ht.2))
  refine (((hasDerivAt_const t (ContinuousLinearMap.id ℝ E)).add hderiv).congr_of_eventuallyEq
    ?_).congr_deriv (zero_add _)
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  exact linearSolutionOperator_eq_add_integral ht₀ hs hA

/-- **The solution operator solves the linear equation.** Let `E` be a real Banach space,
`t₀ ∈ [a, b]`, `t ∈ (a, b)`, `x : X` and `v : E`, and suppose `s ↦ A (s, x)` is continuous on
`[a, b]`. Then `w (s) = linearSolutionOperator A t₀ (s, x) v` satisfies
`w' (t) = A (t, x) (w t)`. -/
theorem hasDerivAt_linearSolutionOperator_apply [CompleteSpace E]
    {x : X} {t : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (ht : t ∈ Ioo a b) (hA : ContinuousOn (fun s ↦ A (s, x)) (Icc a b)) (v : E) :
    HasDerivAt (fun s ↦ linearSolutionOperator A t₀ (s, x) v)
      (A (t, x) (linearSolutionOperator A t₀ (t, x) v)) t := by
  simpa [Function.comp_def] using (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_linearSolutionOperator ht₀ ht hA)

end Linear

end ODE
