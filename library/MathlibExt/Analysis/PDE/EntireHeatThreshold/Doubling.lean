/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.EntireHeatThreshold.Kernel
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalization of entire solutions

Parabolic dilation preserves the equation at the spatial scaling exponent `α = 2/(p-1)`.
The doubling cylinders thus give a sequence of solutions tending to a bounded entire
solution that takes the value one at the origin.
-/

noncomputable section

open Filter Topology Metric Set Laplacian InnerProductSpace

namespace MathlibExt.Analysis.PDE.EntireHeatThreshold

variable {N : ℕ} {p α : ℝ} {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
local notation "X" => EuclideanSpace ℝ (Fin N)
local notation "Z" => EuclideanSpace ℝ (Fin N) × ℝ

private def rescale (q : Z) (d : ℝ) (z : Z) : Z :=
  (q.1 + d • z.1, q.2 + d ^ 2 * z.2)

private lemma spatial_eq {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Z → F}
    (hf : Differentiable ℝ f) :
    spatial f = fun z => (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ X ℝ) := by
  funext z
  exact ((hf z).hasFDerivAt.comp z.1 (hasFDerivAt_prodMk_left z.1 z.2)).fderiv

private lemma smooth_solution (h : ContDiff ℝ 2 u) (hn : ∀ z, 0 < u z)
    (he : ∀ z, heatOp u z = u z ^ p) : Solution p u := by
  refine ⟨h.of_le (by norm_num), fun t => h.comp (contDiff_id.prodMk contDiff_const), ?_,
    fun z => (hn z).le, he⟩
  have hg : ContDiff ℝ 1 (spatial u) := by
    rw [spatial_eq (h.differentiable (by norm_num))]
    exact (h.fderiv_right (by norm_num)).clm_comp contDiff_const
  rw [spatial_eq (hg.differentiable one_ne_zero)]
  exact (hg.continuous_fderiv one_ne_zero).clm_comp continuous_const

private lemma rescale_spatial {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Z → F) (q : Z) (c d : ℝ) : spatial (fun z => c • f (rescale q d z)) =
      fun z => (c * d) • spatial f (rescale q d z) := by
  funext z
  let g := fun x => f (x, q.2 + d ^ 2 * z.2)
  let G := fun x => g (q.1 + x)
  change fderiv ℝ (c • (fun x => G (d • x))) z.1 =
    (c * d) • fderiv ℝ g (q.1 + d • z.1)
  rw [fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul, smul_smul]
  unfold G
  rw [fderiv_comp_add_left]

private lemma rescale_hessian (u : Z → ℝ) (α : ℝ) (q : Z) (d : ℝ) :
    spatial (spatial (zoom α u q d)) =
      fun z => (d ^ α * d ^ 2) • spatial (spatial u) (rescale q d z) := by
  change spatial (spatial (fun z => d ^ α • u (rescale q d z))) = _
  rw [rescale_spatial, rescale_spatial, mul_assoc, ← sq]

private lemma rescale_heat (u : Z → ℝ) (α : ℝ) (q : Z) (d : ℝ) (z : Z) :
    heatOp (zoom α u q d) z = d ^ α * d ^ 2 * heatOp u (rescale q d z) := by
  have lap (f : Z → ℝ) (x : Z) : Δ (fun y => f (y, x.2)) x.1 =
      ∑ i : Fin N, spatial (spatial f) x (EuclideanSpace.basisFun (Fin N) ℝ i)
        (EuclideanSpace.basisFun (Fin N) ℝ i) := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin N) ℝ)]
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, spatial]
  let g := fun t => u (q.1 + d • z.1, t)
  let G := fun t => g (q.2 + t)
  have dt : deriv (fun t => zoom α u q d (z.1, t)) z.2 =
      d ^ α * d ^ 2 * deriv (fun t => u ((rescale q d z).1, t)) (rescale q d z).2 := by
    change deriv (d ^ α • (fun t => G (d ^ 2 • t))) z.2 =
      d ^ α * d ^ 2 * deriv g (q.2 + d ^ 2 * z.2)
    unfold deriv
    rw [fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul, smul_smul]
    unfold G
    rw [fderiv_comp_add_left, smul_apply, smul_eq_mul, smul_eq_mul]
  unfold heatOp
  rw [dt, lap (zoom α u q d) z, lap u (rescale q d z), rescale_hessian, mul_sub, Finset.mul_sum]
  simp only [smul_apply, smul_eq_mul]

private lemma zoom_solution (hu : Solution p u) (ha : α * (p - 1) = 2)
    (q : Z) {d : ℝ} (hd : 0 < d) : Solution p (zoom α u q d) := by
  have hc : ContDiff ℝ 1 (rescale q d) := by unfold rescale; fun_prop
  refine ⟨contDiff_const.mul (hu.smooth.comp hc), ?_, ?_, ?_, ?_⟩
  · intro t
    exact contDiff_const.mul ((hu.twice (q.2 + d ^ 2 * t)).comp
      (contDiff_const.add (contDiff_id.const_smul d)))
  · rw [rescale_hessian]
    exact (hu.hessian.comp hc.continuous).const_smul (d ^ α * d ^ 2)
  · intro z
    exact mul_nonneg (Real.rpow_nonneg hd.le _) (hu.nonneg _)
  intro z
  rw [rescale_heat, hu.equation]
  change d ^ α * d ^ 2 * u (rescale q d z) ^ p = (d ^ α * u (rescale q d z)) ^ p
  rw [Real.mul_rpow (Real.rpow_nonneg hd.le _) (hu.nonneg _), ← Real.rpow_mul hd.le,
    show α * p = α + 2 by linarith, Real.rpow_add hd, Real.rpow_two]

/-- For a nonnegative entire solution with `p > 1` and `α (p-1) = 2`, every sequence of
physical zooms at positive scales that is eventually locally bounded above by a common `M`
has a locally convergent subsequence, with limit as in `ZoomCompact`. -/
public theorem Solution.zoomCompact (hu : Solution p u) (hp : 1 < p)
    (ha : α * (p - 1) = 2) : ZoomCompact α p u := by
  intro q d hd M hb
  obtain ⟨φ, v, hm, hv, hb', hl⟩ := solution_compact hp (U := fun n => zoom α u (q n) (d n))
    (fun n => zoom_solution hu ha _ (hd n)) hb
  exact ⟨φ, v, hm, hl, fun z => ⟨hv.nonneg z, hb' z⟩, hv.twice 0, fun x => hv.equation (x, 0)⟩

private lemma growing_cylinders (z : Z) :
    ∀ᶠ a in (atTop : Filter ℕ) ×ˢ 𝓝 z, a.2 ∈ cylinder (0 : Z) (a.1 + 1) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hz : ∀ᶠ y in 𝓝 z, ‖y‖ ≤ ‖z‖ + 1 :=
    continuous_norm.continuousAt.eventually (ge_mem_nhds (lt_add_one _))
  filter_upwards [(h.eventually (eventually_ge_atTop (‖z‖ + 1))).prod_mk hz] with a ha
  have hle := ha.2.trans ha.1
  rw [Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_le] at hle
  have hj : 1 ≤ (a.1 : ℝ) + 1 := by simp
  simp only [cylinder, mem_prod, mem_closedBall, Prod.fst_zero, Prod.snd_zero, dist_zero_right,
    mem_Icc, zero_sub, zero_add]
  exact ⟨hle.1, by nlinarith [hle.2.1], by nlinarith [hle.2.2]⟩

/-- For `p > 1` and `α (p-1) = 2`, a positive, jointly `C²` solution on the whole space-time
implies the existence of a nonnegative entire solution of value one at the origin, bounded
by `2^α`, with bounded first derivative and bounded spatial Hessian. -/
public theorem bounded_solution (hp : 1 < p) (ha : α * (p - 1) = 2)
    (h : ContDiff ℝ 2 u) (hn : ∀ z, 0 < u z) (he : ∀ z, heatOp u z = u z ^ p) :
    ∃ v : Z → ℝ, Solution p v ∧ v 0 = 1 ∧ (∀ z, v z ≤ 2 ^ α) ∧
      ∃ C > (0 : ℝ), ∀ z, ‖fderiv ℝ v z‖ ≤ C ∧ ‖spatial (spatial v) z‖ ≤ C := by
  have ha0 : 0 < α := pos_of_mul_pos_left (by linarith : 0 < α * (p - 1)) (by linarith)
  choose x d hd hle hx hbox hnorm hb using fun i : ℕ =>
    select_zoom ha0 h.continuous (fun z => (hn z).le) (by positivity : 0 < (i : ℝ) + 1)
      (hn 0) le_rfl
  let U := fun i => zoom α u (x i) (d i)
  have hU : ∀ i, Solution p (U i) := fun i =>
    zoom_solution (smooth_solution h hn he) ha _ (hd i)
  have hb' (z : Z) : ∀ᶠ a in (atTop : Filter ℕ) ×ˢ 𝓝 z, U a.1 a.2 ≤ 2 ^ α :=
    (growing_cylinders z).mono fun a hmem => hb a.1 a.2 hmem
  obtain ⟨φ, v, _, hv, hvb, hl⟩ := solution_compact hp hU hb'
  have hlim := (hl 0).comp ((tendsto_id : Tendsto id (atTop : Filter ℕ) atTop).prodMk
    (tendsto_const_nhds (x := (0 : Z))))
  have hv0 : v 0 = 1 := tendsto_nhds_unique hlim
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (hnorm (φ i)).symm))
  obtain ⟨C, hC, hlocal⟩ := local_bounds hp N (2 ^ α)
  exact ⟨v, hv, hv0, hvb, C, hC, fun z => hlocal v hv z (fun y _ => hvb y)⟩

end MathlibExt.Analysis.PDE.EntireHeatThreshold
