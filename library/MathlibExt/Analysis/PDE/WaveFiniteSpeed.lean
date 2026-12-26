/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Finite propagation speed and domain of dependence for the wave equation

The wave equation gives a local energy conservation law. Smooth cutoffs supported on
shrinking balls turn this identity into an inequality, since the magnitude of the flux is
at most the propagation speed times the energy density.
-/

namespace MathlibExt.Analysis.PDE.WaveFiniteSpeedWanted

open Set Metric MeasureTheory
open scoped Laplacian

/-- For a real scalar field $u$ on $\mathbb R^n\times\mathbb R$, the local wave energy at $t$ is
$\tfrac12\int_{B(x_0,c(t_0-t))}(u_t(x,t)^2+c^2\lVert\nabla_x u(x,t)\rVert^2)\,dx$. Here $u_t$ is the
time derivative taken within $[0,\infty)$, in particular the right derivative at zero. -/
@[expose] public noncomputable def waveEnergy {n : ℕ} (c : ℝ)
    (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in ball x₀ (c * (t₀ - t)),
    (derivWithin (fun s => u (x, s)) (Ici 0) t) ^ 2 +
      c ^ 2 * ‖gradient (fun y => u (y, t)) x‖ ^ 2

open InnerProductSpace Filter
open scoped Topology RealInnerProductSpace Pointwise ContDiff

private abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev halfSpace (n : ℕ) : Set (Space n × ℝ) := univ ×ˢ Ici 0

private theorem half_unique (n : ℕ) : UniqueDiffOn ℝ (halfSpace n) :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)

private theorem half_mem {n : ℕ} {x : Space n} {t : ℝ} (ht : 0 < t) :
    halfSpace n ∈ 𝓝 (x, t) :=
  prod_mem_nhds univ_mem (Ici_mem_nhds ht)

private noncomputable abbrev basis (n : ℕ) := EuclideanSpace.basisFun (Fin n) ℝ

private noncomputable def dir {n : ℕ}
    (u : Space n × ℝ → ℝ) (w : Space n × ℝ) (p : Space n × ℝ) :=
  fderivWithin ℝ u (halfSpace n) p w

private theorem dir_reg {n : ℕ} {u : Space n × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (halfSpace n)) (w : Space n × ℝ) :
    ContDiffOn ℝ 1 (dir u w) (halfSpace n) :=
  (hu.fderivWithin (half_unique n) (by norm_num : 1 + 1 ≤ (2 : ℕ∞ω))).clm_apply contDiffOn_const

private theorem time_slice {n : ℕ} {u : Space n × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (halfSpace n)) (x : Space n) {t : ℝ}
    (ht : 0 ≤ t) : HasDerivWithinAt (fun s => u (x, s)) (dir u (0, 1) (x, t)) (Ici 0) t := by
  have h := (hu.differentiableOn (by norm_num) (x, t) ⟨trivial, ht⟩).hasFDerivWithinAt
  exact h.comp_hasDerivWithinAt t
    (((hasDerivAt_const t x).prodMk (hasDerivAt_id t)).hasDerivWithinAt) (fun _ hs => ⟨trivial, hs⟩)

private theorem space_slice {n : ℕ} {u : Space n × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (halfSpace n)) (x : Space n) {t : ℝ}
    (ht : 0 ≤ t) (v : Space n) :
    fderiv ℝ (fun y => u (y, t)) x v = dir u (v, 0) (x, t) := by
  have h := (hu.differentiableOn (by norm_num) (x, t) ⟨trivial, ht⟩).hasFDerivWithinAt
  have g := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const t x)
  have hm : MapsTo (fun y : Space n => (y, t)) univ (halfSpace n) := fun _ _ => ⟨trivial, ht⟩
  have hh := h.comp x g.hasFDerivWithinAt hm
  exact congrArg (fun L : Space n →L[ℝ] ℝ => L v) hh.hasFDerivAt_of_univ.fderiv

private noncomputable def density {n : ℕ}
    (c : ℝ) (u : Space n × ℝ → ℝ) (p : Space n × ℝ) : ℝ :=
  dir u (0, 1) p ^ 2 + c ^ 2 * ∑ i, dir u (basis n i, 0) p ^ 2

private theorem density_reg {n : ℕ} {u : Space n × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (halfSpace n)) (c : ℝ) :
    ContDiffOn ℝ 1 (density c u) (halfSpace n) := by
  unfold density
  exact ((dir_reg hu _).pow 2).add (contDiffOn_const.mul
    (ContDiffOn.sum fun i _ => (dir_reg hu _).pow 2))

private theorem density_eq {n : ℕ} {u : Space n × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (halfSpace n)) (c : ℝ) (x : Space n) {t : ℝ}
    (ht : 0 ≤ t) : density c u (x, t) =
      (derivWithin (fun s => u (x, s)) (Ici 0) t) ^ 2 +
        c ^ 2 * ‖gradient (fun y => u (y, t)) x‖ ^ 2 := by
  rw [(time_slice hu x ht).derivWithin (uniqueDiffOn_Ici _ _ ht)]
  unfold density
  rw [← (basis n).sum_sq_inner_left]
  simp_rw [inner_gradient_left, space_slice hu x ht]

private theorem density_nonneg {n : ℕ} {u : Space n × ℝ → ℝ}
    (c : ℝ) (p : Space n × ℝ) : 0 ≤ density c u p := by
  unfold density
  positivity

private theorem sharp_eq {n : ℕ} {u : Space n × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (halfSpace n)) (c : ℝ) (x₀ : Space n) (t₀ : ℝ)
    {t : ℝ} (ht : 0 ≤ t) : waveEnergy c u x₀ t₀ t =
      1 / 2 * ∫ x in ball x₀ (c * (t₀ - t)), density c u (x, t) := by
  simp only [waveEnergy, density_eq hu c _ ht]

private theorem density_spatial {n : ℕ} {u : Space n × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (halfSpace n)) (c : ℝ) {t : ℝ}
    (ht : 0 ≤ t) : ContDiff ℝ 1 (fun x => density c u (x, t)) :=
  contDiffOn_univ.mp <| (density_reg hu c).comp (contDiffOn_id.prodMk contDiffOn_const)
    (fun _ _ => ⟨trivial, ht⟩)

-- Change variables to the fixed unit ball before differentiating the sharp energy.
private theorem scaled_energy {n : ℕ} {u : Space n × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (halfSpace n)) {c : ℝ} (hc : 0 < c)
    (x₀ : Space n) {t₀ t : ℝ} (ht : t ∈ Ico 0 t₀) :
    waveEnergy c u x₀ t₀ t = 1 / 2 * (c * (t₀ - t)) ^ n *
      ∫ y in ball (0 : Space n) 1, density c u (x₀ + (c * (t₀ - t)) • y, t) := by
  let r := c * (t₀ - t)
  have hr : 0 < r := mul_pos hc (sub_pos.mpr ht.2)
  have hp : (fun x => x₀ + x) ⁻¹' ball x₀ r = ball 0 r := by ext x; simp [mem_ball, dist_eq_norm]
  have h := Measure.setIntegral_comp_smul_of_pos volume (fun y => density c u (x₀ + y, t))
    (ball (0 : Space n) 1) hr
  rw [_root_.smul_ball hr.ne', smul_zero, Real.norm_of_nonneg hr.le, mul_one, ← hp,
    (measurePreserving_add_left volume x₀).setIntegral_preimage_emb
      (measurableEmbedding_addLeft x₀) (fun y => density c u (y, t)) (ball x₀ r)] at h
  rw [sharp_eq hu c x₀ t₀ ht.1]
  change 1 / 2 * (∫ y in ball x₀ r, density c u (y, t)) = 1 / 2 * r ^ n *
    ∫ y in ball (0 : Space n) 1, density c u (x₀ + r • y, t)
  rw [h, smul_eq_mul, finrank_euclideanSpace_fin]
  field_simp [hr.ne']

private theorem sharp_diff {n : ℕ} {u : Space n × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (halfSpace n)) {c : ℝ} (hc : 0 < c)
    (x₀ : Space n) {t₀ t : ℝ} (ht : t ∈ Ioo 0 t₀) :
    DifferentiableAt ℝ (waveEnergy c u x₀ t₀) t := by
  let F := fun (s : ℝ) (y : Space n) => density c u (x₀ + (c * (t₀ - s)) • y, s)
  have hF : ContDiffOn ℝ 1 (Function.uncurry F) (Ioi 0 ×ˢ univ) := by
    apply (density_reg hu c).comp (f := fun p : ℝ × Space n => (x₀ + (c * (t₀ - p.1)) • p.2, p.1))
    · fun_prop
    · exact fun _ hp => ⟨trivial, le_of_lt hp.1⟩
  have h := hasFDerivAt_integral_of_contDiffOn (μ := volume) (f := F) (Ioi_mem_nhds ht.1)
    (isCompact_closedBall (0 : Space n) 1)
    (measure_ball_lt_top (μ := volume) (x := (0 : Space n)) (r := 1)).ne
    (ball_subset_closedBall) (hF.mono (prod_mono_right (subset_univ _)))
  have he : waveEnergy c u x₀ t₀ =ᶠ[𝓝 t]
      (fun s => 1 / 2 * (c * (t₀ - s)) ^ n * ∫ y in ball (0 : Space n) 1, F s y) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using scaled_energy hu hc x₀ ⟨hs.1.le, hs.2⟩
  exact (DifferentiableAt.mul (by fun_prop) h.differentiableAt).congr_of_eventuallyEq he

private noncomputable abbrev hess {n : ℕ} (u : Space n × ℝ → ℝ) (p : Space n × ℝ) :=
  fderiv ℝ (fderiv ℝ u) p

private theorem time_dir {n : ℕ} {u : Space n × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (halfSpace n)) (w : Space n × ℝ)
    (x : Space n) {t : ℝ} (ht : 0 < t) : HasDerivAt (fun s => dir u w (x, s))
      (hess u (x, t) (0, 1) w) t := by
  have h := (hu.contDiffAt (half_mem (x := x) ht)).fderiv_right (m := 1) (by norm_num)
  have hd := (h.differentiableAt one_ne_zero).hasFDerivAt.clm_apply (hasFDerivAt_const w (x, t))
  have hh := hd.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  apply HasDerivAt.congr_of_eventuallyEq (f := fun s => fderiv ℝ u (x, s) w) (by
    simpa [Function.comp_def, hess] using hh)
  filter_upwards [Ioi_mem_nhds ht] with s hs
  simp only [dir, fderivWithin_of_mem_nhds (half_mem (x := x) hs)]

private theorem space_dir {n : ℕ} {u : Space n × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (halfSpace n)) (w : Space n × ℝ)
    (x v : Space n) {t : ℝ} (ht : 0 < t) : fderiv ℝ (fun y => dir u w (y, t)) x v =
      hess u (x, t) (v, 0) w := by
  have h := (hu.contDiffAt (half_mem (x := x) ht)).fderiv_right (m := 1) (by norm_num)
  have hd := (h.differentiableAt one_ne_zero).hasFDerivAt.clm_apply (hasFDerivAt_const w (x, t))
  have hh := hd.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const t x))
  have he : (fun y => dir u w (y, t)) = (fun y => fderiv ℝ u (y, t) w) := by
    funext y
    rw [dir, fderivWithin_of_mem_nhds (half_mem ht)]
  rw [he]
  simpa [Function.comp_def, hess] using congrArg (fun L : Space n →L[ℝ] ℝ => L v) hh.fderiv

private theorem space_reg {n : ℕ} {u : Space n × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (halfSpace n)) {t : ℝ} (ht : 0 ≤ t)
    (w : Space n × ℝ) : ContDiff ℝ 1 (fun y => dir u w (y, t)) :=
  contDiffOn_univ.mp <| (dir_reg hu w).comp (contDiffOn_id.prodMk contDiffOn_const)
    (fun _ _ => ⟨trivial, ht⟩)

private def Solves {n : ℕ}
    (c : ℝ) (u : Space n × ℝ → ℝ) := ∀ (x : Space n) (t : ℝ), 0 < t →
  iteratedDeriv 2 (fun s => u (x, s)) t = c ^ 2 * (Δ (fun y => u (y, t))) x

private theorem wave_trace {n : ℕ} {u : Space n × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (halfSpace n)) {c : ℝ} (hw : Solves c u)
    (x : Space n) {t : ℝ} (ht : 0 < t) : hess u (x, t) (0, 1) (0, 1) =
      c ^ 2 * ∑ i, hess u (x, t) (basis n i, 0) (basis n i, 0) := by
  have he : (deriv fun s => u (x, s)) =ᶠ[𝓝 t] fun s => dir u (0, 1) (x, s) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact ((time_slice hu x hs.le).hasDerivAt (Ici_mem_nhds hs)).deriv
  have h := hw x t ht
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, he.deriv_eq,
    (time_dir hu _ x ht).deriv] at h
  rw [h, laplacian_eq_iteratedFDeriv_orthonormalBasis _ (basis n)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  let v := basis n i
  have hsp : ContDiff ℝ 2 (fun y => u (y, t)) := contDiffOn_univ.mp <|
    hu.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ _ => ⟨trivial, ht.le⟩)
  have hd := ((hsp.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
  have hh := congrArg (fun L : Space n →L[ℝ] ℝ => L v)
    (hd.clm_apply (hasFDerivAt_const v x)).fderiv
  have hsp' : (fun y => fderiv ℝ (fun z => u (z, t)) y v) = (fun y => dir u (v, 0) (y, t)) :=
    funext fun y => space_slice hu y ht.le v
  rw [hsp', space_dir hu _ x v ht] at hh
  simpa [iteratedFDeriv_two_apply, v] using hh.symm

private noncomputable def flux {n : ℕ}
    (c : ℝ) (u : Space n × ℝ → ℝ) (i : Fin n) (p : Space n × ℝ) :=
  (2 * c ^ 2) * (dir u (0, 1) p * dir u (basis n i, 0) p)

private theorem flux_reg {n : ℕ} {u : Space n × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (halfSpace n)) (c : ℝ) (i : Fin n)
    {t : ℝ} (ht : 0 ≤ t) : ContDiff ℝ 1 (fun y => flux c u i (y, t)) :=
  contDiff_const.mul ((space_reg hu ht _).mul (space_reg hu ht _))

-- The mixed derivatives cancel by symmetry of the spacetime Hessian.
private theorem conservation {n : ℕ} {u : Space n × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (halfSpace n)) {c : ℝ} (hw : Solves c u)
    (x : Space n) {t : ℝ} (ht : 0 < t) : HasDerivAt (fun s => density c u (x, s))
      (∑ i, fderiv ℝ (fun y => flux c u i (y, t)) x (basis n i)) t := by
  let T : Space n × ℝ := (0, 1)
  let X (i : Fin n) : Space n × ℝ := (basis n i, 0)
  have hflux i : fderiv ℝ (fun y => flux c u i (y, t)) x (basis n i) = (2 * c ^ 2) *
      (hess u (x, t) (X i) T * dir u (X i) (x, t) +
        dir u T (x, t) * hess u (x, t) (X i) (X i)) := by
    have hA := ((space_reg hu ht.le T).differentiable one_ne_zero x).hasFDerivAt
    have hB := ((space_reg hu ht.le (X i)).differentiable one_ne_zero x).hasFDerivAt
    have hh := congrArg (fun L : Space n →L[ℝ] ℝ => L (basis n i))
      (((hA.mul hB).const_mul (2 * c ^ 2)).fderiv)
    simpa [flux, T, X, space_dir hu _ x _ ht, mul_add, mul_comm, add_comm, mul_left_comm] using hh
  have hs := (hu.contDiffAt (half_mem (x := x) ht)).isSymmSndFDerivAt (by norm_num)
  apply (((time_dir hu T x ht).pow 2).add ((HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (time_dir hu (X i) x ht).pow 2)).const_mul (c ^ 2))).congr_deriv
  simp only [hflux, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  change 2 * dir u T (x, t) * hess u (x, t) T T +
      c ^ 2 * ∑ i, 2 * dir u (X i) (x, t) * hess u (x, t) T (X i) = _
  have htt : hess u (x, t) T T = c ^ 2 * ∑ i, hess u (x, t) (X i) (X i) :=
    wave_trace hu hw x ht
  rw [htt]
  simp_rw [show ∀ i, hess u (x, t) T (X i) = hess u (x, t) (X i) T from fun i => hs.eq _ _]
  simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

private theorem zero_cone {n : ℕ} {u : Space n × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (halfSpace n)) {c t₀ : ℝ} (hc : 0 < c)
    (ht₀ : 0 < t₀) (x₀ : Space n)
    (hb : ∀ t ∈ Ico 0 t₀, waveEnergy c u x₀ t₀ t ≤ waveEnergy c u x₀ t₀ 0)
    (hinit : ∀ x ∈ ball x₀ (c * t₀), u (x, 0) = 0 ∧
      derivWithin (fun s => u (x, s)) (Ici 0) 0 = 0) :
    ∀ t ∈ Icc 0 t₀, ∀ x ∈ closedBall x₀ (c * (t₀ - t)), u (x, t) = 0 := by
  have h0 : waveEnergy c u x₀ t₀ 0 = 0 := by
    rw [waveEnergy, sub_zero]
    suffices (∫ x in ball x₀ (c * t₀),
        (derivWithin (fun s => u (x, s)) (Ici 0) 0) ^ 2 +
          c ^ 2 * ‖gradient (fun y => u (y, 0)) x‖ ^ 2) = 0 by rw [this, mul_zero]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    have he : (fun y => u (y, 0)) =ᶠ[𝓝 x] (fun _ => 0) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy => (hinit y hy).1
    simp [he.gradient_eq, (hinit x hx).2]
  have interior_zero (s : ℝ) (hs : s ∈ Ioo 0 t₀) (x : Space n)
      (hx : x ∈ ball x₀ (c * (t₀ - s))) : dir u (0, 1) (x, s) = 0 := by
    let B := ball x₀ (c * (t₀ - s))
    have hcont := (density_spatial hu c hs.1.le).continuous
    have hle := hb s ⟨hs.1.le, hs.2⟩
    rw [sharp_eq hu c x₀ t₀ hs.1.le, h0] at hle
    have hi : IntegrableOn (fun x => density c u (x, s)) B :=
      (hcont.continuousOn.integrableOn_compact (isCompact_closedBall x₀ _)).mono_set
        ball_subset_closedBall
    have hz : ∫ x in B, density c u (x, s) = 0 := le_antisymm (by linarith) <|
      integral_nonneg (fun x => density_nonneg c (x, s))
    have hae := (integral_eq_zero_iff_of_nonneg (fun x => density_nonneg c (x, s)) hi).mp hz
    have he := Measure.eqOn_open_of_ae_eq hae isOpen_ball hcont.continuousOn continuousOn_const hx
    change density c u (x, s) = 0 at he
    unfold density at he
    have hnn : 0 ≤ c ^ 2 * ∑ i, dir u (basis n i, 0) (x, s) ^ 2 := by positivity
    nlinarith [sq_nonneg (dir u (0, 1) (x, s))]
  -- On a lateral boundary or at the tip, every strictly earlier time is still interior.
  intro t ht x hx
  rcases ht.1.eq_or_lt with h | hp
  · subst t
    rw [sub_zero] at hx
    have hf : Continuous (fun y => u (y, 0)) := continuousOn_univ.mp <|
      hu.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        (fun _ _ => ⟨trivial, le_rfl⟩)
    have eqb : EqOn (fun y => u (y, 0)) (fun _ => 0) (ball x₀ (c * t₀)) :=
      fun y hy => (hinit y hy).1
    have he := eqb.closure hf continuous_const
    rw [closure_ball x₀ (mul_pos hc ht₀).ne'] at he
    exact he hx
  · have hmem (s : ℝ) (hs : s < t) : dist x x₀ < c * (t₀ - s) :=
      (mem_closedBall.mp hx).trans_lt (mul_lt_mul_of_pos_left (by linarith) hc)
    have hcont : ContinuousOn (fun s => u (x, s)) (Icc 0 t) :=
      hu.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hs => ⟨trivial, hs.1⟩)
    obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope (fun s => u (x, s)) (fun _ => (0 : ℝ)) hp hcont
      (fun s hs => by
        simpa only [interior_zero s ⟨hs.1, hs.2.trans_le ht.2⟩ x (hmem s hs.2)] using
          (time_slice hu x hs.1.le).hasDerivAt (Ici_mem_nhds hs.1))
    have hxi : x ∈ ball x₀ (c * t₀) := by simpa using hmem 0 hp
    simpa [(hinit x hxi).1, hp.ne'] using
      ((eq_div_iff (by simpa using hp.ne' : t - 0 ≠ 0)).mp he).symm

-- This smooth function is zero outside the characteristic ball, including on its boundary.
private noncomputable def cutoff {n : ℕ}
    (k c t₀ : ℝ) (x₀ : Space n) (p : Space n × ℝ) : ℝ :=
  Real.smoothTransition (k * ((c * (t₀ - p.2)) ^ 2 - ‖p.1 - x₀‖ ^ 2))

private theorem cutoff_reg {n : ℕ}
    (k c t₀ : ℝ) (x₀ : Space n) : ContDiff ℝ 1 (cutoff k c t₀ x₀) := by
  unfold cutoff
  exact (Real.smoothTransition.contDiff (n := 1)).comp (contDiff_const.mul
    (((contDiff_const.mul (contDiff_const.sub contDiff_snd)).pow 2).sub
      ((contDiff_fst.sub contDiff_const).norm_sq ℝ)))

private theorem cutoff_out {n : ℕ} {k c t₀ t : ℝ} (hk : 0 ≤ k) (x₀ x : Space n)
    (hr : 0 ≤ c * (t₀ - t)) (hx : x ∉ ball x₀ (c * (t₀ - t))) : cutoff k c t₀ x₀ (x, t) = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  apply mul_nonpos_of_nonneg_of_nonpos hk
  rw [mem_ball, dist_eq_norm, not_lt] at hx
  nlinarith [sq_le_sq' (by linarith [norm_nonneg (x - x₀)] : -‖x - x₀‖ ≤ c * (t₀ - t)) hx]

private theorem flux_bound {n : ℕ} {u : Space n × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (halfSpace n)) {c : ℝ} (hc : 0 < c)
    (x v : Space n) {t r : ℝ} (ht : 0 ≤ t) (hv : ‖v‖ ≤ r) :
    ∑ i, ⟪v, basis n i⟫_ℝ * flux c u i (x, t) ≤ c * r * density c u (x, t) := by
  let g := gradient (fun y => u (y, t)) x
  let a := dir u (0, 1) (x, t)
  have h i : dir u (basis n i, 0) (x, t) = ⟪basis n i, g⟫_ℝ := by
    simp [g, inner_gradient_right, space_slice hu x ht]
  have hs : (∑ i, ⟪v, basis n i⟫_ℝ * flux c u i (x, t)) = 2 * c ^ 2 * (a * ⟪v, g⟫_ℝ) := by
    rw [← (basis n).sum_inner_mul_inner v g, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [flux, h]; dsimp only [a]; ring
  have hprod : a * ⟪v, g⟫_ℝ ≤ |a| * (r * ‖g‖) := calc
    _ ≤ |a * ⟪v, g⟫_ℝ| := le_abs_self _
    _ ≤ _ := by rw [abs_mul]; gcongr; exact (abs_real_inner_le_norm v g).trans (by gcongr)
  have hsq := sq_nonneg (|a| - c * ‖g‖)
  have hab := sq_abs a
  have hc' := mul_nonneg hc.le ((norm_nonneg v).trans hv)
  rw [hs, density_eq hu c x ht, (time_slice hu x ht).derivWithin (uniqueDiffOn_Ici _ _ ht)]
  change _ ≤ c * r * (a ^ 2 + c ^ 2 * ‖g‖ ^ 2)
  nlinarith [mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 2 * c ^ 2),
    mul_nonneg hc' (show 0 ≤ a ^ 2 + c ^ 2 * ‖g‖ ^ 2 - 2 * c * |a| * ‖g‖ by nlinarith)]

private noncomputable def weighted {n : ℕ}
    (k c t₀ : ℝ) (x₀ : Space n) (u : Space n × ℝ → ℝ)
    (s : ℝ) (x : Space n) : ℝ := cutoff k c t₀ x₀ (x, s) * density c u (x, s)

private theorem weighted_reg {n : ℕ} {u : Space n × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (halfSpace n)) (k c t₀ : ℝ) (x₀ : Space n) :
    ContDiffOn ℝ 1 (weighted k c t₀ x₀ u).uncurry (Ici 0 ×ˢ univ) := by
  exact ((cutoff_reg k c t₀ x₀).contDiffOn.mul (density_reg hu c)).comp
    (contDiffOn_snd.prodMk contDiffOn_fst) (fun _ hp => ⟨trivial, hp.1⟩)

private theorem localized_inequality {n : ℕ} {u : Space n × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (halfSpace n)) {c : ℝ} (hc : 0 < c)
    (hw : Solves c u) {k : ℝ} (hk : 0 < k) (x₀ x : Space n) {t₀ t : ℝ} (ht : t ∈ Ioo 0 t₀) :
    deriv (fun s => weighted k c t₀ x₀ u s x) t ≤
      ∑ i, fderiv ℝ (fun y => cutoff k c t₀ x₀ (y, t) * flux c u i (y, t)) x (basis n i) := by
  let r := c * (t₀ - t)
  let v := x - x₀
  let q := k * (r ^ 2 - ‖v‖ ^ 2)
  let b := k * deriv Real.smoothTransition q
  have hr : 0 < r := mul_pos hc (sub_pos.mpr ht.2)
  have hb : 0 ≤ b := mul_nonneg hk.le Real.smoothTransition.monotone.deriv_nonneg
  have hσ := (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero q
  have hct : HasDerivAt (fun s : ℝ => cutoff k c t₀ x₀ (x, s)) (-2 * b * c * r) t := by
    have dr := ((hasDerivAt_id t).const_sub t₀).const_mul c
    have h := ((dr.pow 2).sub_const (‖v‖ ^ 2)).const_mul k
    convert hσ.hasDerivAt.comp t h using 1 <;> dsimp [cutoff, b, q, v, r, Function.comp_def]
    ring
  have hcx (w : Space n) : fderiv ℝ (fun y => cutoff k c t₀ x₀ (y, t)) x w = -2 * b * ⟪v, w⟫_ℝ := by
    have h := (((((hasFDerivAt_id (𝕜 := ℝ) x).sub_const x₀).norm_sq).const_sub (r ^ 2)).const_mul k)
    have hh := (hσ.hasDerivAt.comp_hasFDerivAt x h).fderiv
    change fderiv ℝ (Real.smoothTransition ∘
      fun y : Space n => k * (r ^ 2 - ‖id y - x₀‖ ^ 2)) x w = _
    rw [hh]
    simp [b, v, inner_sub_left, smul_eq_mul]
    ring
  let A := fun i => fderiv ℝ (fun y => flux c u i (y, t)) x (basis n i)
  let B := fun i => ⟪v, basis n i⟫_ℝ * flux c u i (x, t)
  let χ := cutoff k c t₀ x₀ (x, t)
  have h i : fderiv ℝ (fun y => cutoff k c t₀ x₀ (y, t) * flux c u i (y, t)) x (basis n i) =
      χ * A i + (-2 * b) * B i := by
    have h1 : DifferentiableAt ℝ (fun y => cutoff k c t₀ x₀ (y, t)) x :=
      ((cutoff_reg k c t₀ x₀).comp
        (contDiff_id.prodMk (contDiff_const (c := t)))).differentiable one_ne_zero x
    have h2 := (flux_reg hu c i ht.1.le).differentiable one_ne_zero x
    rw [fderiv_fun_mul h1 h2]
    change χ * A i + flux c u i (x, t) * fderiv ℝ (fun y => cutoff k c t₀ x₀ (y, t)) x
      (basis n i) = χ * A i + (-2 * b) * B i
    rw [hcx]
    dsimp only [B]
    ring
  have ht' := (hct.fun_mul (conservation hu hw x ht.1)).deriv
  change deriv (fun s => cutoff k c t₀ x₀ (x, s) * density c u (x, s)) t ≤ _
  rw [ht']; simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  change -2 * b * c * r * density c u (x, t) + χ * ∑ i, A i ≤ χ * ∑ i, A i + (-2 * b) * ∑ i, B i
  by_cases hv : ‖v‖ ≤ r
  · have hf := flux_bound hu hc x v ht.1.le hv
    change ∑ i, B i ≤ c * r * density c u (x, t) at hf
    nlinarith [mul_le_mul_of_nonneg_left hf hb]
  · have hq : q < 0 := mul_neg_of_pos_of_neg hk (sub_neg.mpr
      (sq_lt_sq' (by linarith [norm_nonneg v]) (lt_of_not_ge hv)))
    have he : Real.smoothTransition =ᶠ[𝓝 q] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hq) fun _ hz =>
        Real.smoothTransition.zero_of_nonpos (le_of_lt hz)
    have hz : b = 0 := by simp [b, he.deriv_eq]
    simp [hz]

private theorem integral_direction_zero {n : ℕ} {g : Space n → ℝ} (hg : ContDiff ℝ 1 g)
    (hs : HasCompactSupport g) (v : Space n) : ∫ x, fderiv ℝ g x v = 0 := by
  have hi : Integrable (fun x => fderiv ℝ g x v) :=
    ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hs.fderiv_apply ℝ v)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ => (1 : ℝ)) (g := g) (v := v) (by simp) (by simpa using hi)
    (by simpa using hg.continuous.integrable_of_hasCompactSupport hs)
    (fun x _ => differentiableAt_const 1) (fun x _ => hg.differentiable one_ne_zero x)
  simpa using h

-- All smoothed spatial fluxes have compact support in the same initial closed ball.
private theorem weighted_antitone {n : ℕ} {u : Space n × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (halfSpace n)) {c : ℝ} (hc : 0 < c)
    (hw : Solves c u) {k : ℝ} (hk : 0 < k) (x₀ : Space n) (t₀ : ℝ) :
    AntitoneOn (fun t => ∫ x, weighted k c t₀ x₀ u t x) (Ico 0 t₀) := by
  let K := closedBall x₀ (c * t₀)
  let F := weighted k c t₀ x₀ u
  have hK : IsCompact K := isCompact_closedBall ..
  have hsub {t : ℝ} (ht : t ∈ Ico 0 t₀) : ball x₀ (c * (t₀ - t)) ⊆ K :=
    (ball_subset_ball (mul_le_mul_of_nonneg_left (sub_le_self _ ht.1) hc.le)).trans
      ball_subset_closedBall
  have out {t : ℝ} (ht : t ∈ Ico 0 t₀) (x : Space n) (hx : x ∉ K) : cutoff k c t₀ x₀ (x, t) = 0 :=
    cutoff_out hk.le _ _ (mul_nonneg hc.le (sub_nonneg.mpr ht.2.le)) (fun h => hx (hsub ht h))
  have he {t : ℝ} (ht : t ∈ Ico 0 t₀) : (∫ x in K, F t x) = ∫ x, F t x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [F, weighted, out ht x hx]
  have hreg := weighted_reg hu k c t₀ x₀
  have hcont : ContinuousOn (fun t => ∫ x, F t x) (Ico 0 t₀) :=
    continuousOn_integral_of_compact_support hK
      (hreg.continuousOn.mono (prod_mono_left (fun _ ht => ht.1)))
      (fun t x ht hx => by simp [F, weighted, out ht x hx])
  suffices hd : ∀ t ∈ Ioo 0 t₀, ∃ a, HasDerivAt (fun s => ∫ x, F s x) a t ∧ a ≤ 0 by
    apply antitoneOn_of_deriv_nonpos (convex_Ico ..) hcont
    · rw [interior_Ico]
      exact fun t ht => (hd t ht).choose_spec.1.differentiableAt.differentiableWithinAt
    · rw [interior_Ico]
      intro t ht
      obtain ⟨a, ha, ha₀⟩ := hd t ht
      rwa [ha.deriv]
  intro t ht
  let D := fun x => fderiv ℝ (fun s => F s x) t
  have hreg' : ContDiffOn ℝ 1 F.uncurry (Ioi 0 ×ˢ K) :=
    hreg.mono (prod_mono Ioi_subset_Ici_self (subset_univ _))
  have hii : IntegrableOn D K := by
    apply ContinuousOn.integrableOn_compact hK
    exact ContinuousOn.uncurry_left (f := fun s x => fderiv ℝ (fun q => F q x) s) t ht.1
      (hreg'.fderiv_left (f := F) isOpen_Ioi (n := 0)).continuousOn
  have hh := (hasFDerivAt_integral_of_contDiffOn (μ := volume) (f := F) (Ioi_mem_nhds ht.1)
    hK hK.measure_ne_top Subset.rfl hreg').hasDerivAt
  have hd : HasDerivAt (fun t => ∫ x, F t x) (∫ x in K, deriv (fun s => F s x) t) t := by
    refine HasDerivAt.congr_of_eventuallyEq (f := fun t => ∫ x in K, F t x) ?_ ?_
    · convert hh using 1
      exact (ContinuousLinearMap.integral_apply hii 1).symm
    · filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using (he ⟨hs.1.le, hs.2⟩).symm
  refine ⟨_, hd, ?_⟩
  let Z := fun i (y : Space n) => cutoff k c t₀ x₀ (y, t) * flux c u i (y, t)
  have hZ (i : Fin n) : ContDiff ℝ 1 (Z i) :=
    ((cutoff_reg k c t₀ x₀).comp (contDiff_id.prodMk contDiff_const)).mul (flux_reg hu _ _ ht.1.le)
  have hsZ i : tsupport (Z i) ⊆ K := closure_minimal (fun y hy => by
    by_contra hy'
    exact hy (by simp [Z, out ⟨ht.1.le, ht.2⟩ y hy'])) isClosed_closedBall
  let dZ := fun i (x : Space n) => fderiv ℝ (Z i) x (basis n i)
  have hiZ i : IntegrableOn (dZ i) K :=
    (((hZ i).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).continuousOn.integrableOn_compact hK
  have hz i : ∫ x in K, dZ i x = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
      image_eq_zero_of_notMem_tsupport (fun h =>
        hx (hsZ i (tsupport_fderiv_apply_subset ℝ (basis n i) h))))]
    exact integral_direction_zero (hZ i) (hK.of_isClosed_subset (isClosed_tsupport _) (hsZ i)) _
  calc
    _ ≤ ∫ x in K, ∑ i, dZ i x := setIntegral_mono_on (hii.apply_continuousLinearMap 1)
      (integrable_finsetSum _ (fun i _ => hiZ i)) measurableSet_closedBall
      (fun x _ => localized_inequality hu hc hw hk x₀ x ht)
    _ = 0 := by rw [integral_finsetSum _ (fun i _ => hiZ i)]; simp [hz]

-- On each open spatial slice the cutoff is eventually one at every point.
private theorem weighted_limit {n : ℕ} {u : Space n × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (halfSpace n)) {c : ℝ} (hc : 0 < c)
    (x₀ : Space n) {t₀ t : ℝ} (ht : t ∈ Ico 0 t₀) :
    Tendsto (fun m : ℕ => ∫ x, weighted (m + 1 : ℝ) c t₀ x₀ u t x) atTop
      (𝓝 (∫ x in ball x₀ (c * (t₀ - t)), density c u (x, t))) := by
  let r := c * (t₀ - t)
  let B := ball x₀ r
  have hr : 0 < r := mul_pos hc (sub_pos.mpr ht.2)
  let d := fun x : Space n => density c u (x, t)
  have hcont := (density_spatial hu c ht.1).continuous
  have hI : IntegrableOn d B :=
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall x₀ r)).mono_set
      ball_subset_closedBall
  have he (m : ℕ) : (∫ x, weighted (m + 1 : ℝ) c t₀ x₀ u t x) =
      ∫ x in B, weighted (m + 1 : ℝ) c t₀ x₀ u t x := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp [weighted, cutoff_out (k := (m + 1 : ℝ)) (by positivity) x₀ x hr.le hx]
  simp_rw [he]
  refine tendsto_integral_of_dominated_convergence d ?_ hI ?_ ?_
  · intro m
    exact (((cutoff_reg (m + 1) c t₀ x₀).continuous.comp
      (continuous_id.prodMk continuous_const)).mul hcont).aestronglyMeasurable
  · intro m
    filter_upwards with x
    simp only [weighted, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _),
      abs_of_nonneg (density_nonneg c (x, t)), cutoff]
    exact mul_le_of_le_one_left (density_nonneg c (x, t)) (Real.smoothTransition.le_one _)
  · filter_upwards [ae_restrict_mem (μ := volume) (s := B) measurableSet_ball] with x hx
    have hv : ‖x - x₀‖ < r := by simpa [B, mem_ball, dist_eq_norm] using hx
    have hq : 0 < r ^ 2 - ‖x - x₀‖ ^ 2 :=
      sub_pos.mpr (sq_lt_sq' (by linarith [norm_nonneg (x - x₀)]) hv)
    obtain ⟨N, hN⟩ := exists_nat_ge ((r ^ 2 - ‖x - x₀‖ ^ 2)⁻¹)
    apply tendsto_const_nhds.congr' (f₁ := fun _ : ℕ => d x)
    filter_upwards [eventually_ge_atTop N] with m hm
    have hm' : (r ^ 2 - ‖x - x₀‖ ^ 2)⁻¹ ≤ (m : ℝ) + 1 :=
      le_trans hN (by exact_mod_cast (by omega : N ≤ m + 1))
    have hh : 1 ≤ ((m : ℝ) + 1) * (r ^ 2 - ‖x - x₀‖ ^ 2) := by
      simpa [hq.ne'] using mul_le_mul_of_nonneg_right hm' hq.le
    change d x = Real.smoothTransition _ * d x
    rw [Real.smoothTransition.one_of_one_le hh, one_mul]

private theorem sharp_antitone {n : ℕ} {u : Space n × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (halfSpace n)) {c : ℝ} (hc : 0 < c)
    (hw : Solves c u) (x₀ : Space n) (t₀ : ℝ) : AntitoneOn (waveEnergy c u x₀ t₀) (Ico 0 t₀) := by
  intro a ha b hb hab
  rw [sharp_eq hu c x₀ t₀ ha.1, sharp_eq hu c x₀ t₀ hb.1]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact le_of_tendsto_of_tendsto' (weighted_limit hu hc x₀ hb) (weighted_limit hu hc x₀ ha)
    fun m => weighted_antitone hu hc hw (k := (m : ℝ) + 1) (by positivity) x₀ t₀ ha hb hab

private theorem finite_speed_in_any_dimension {n : ℕ} {c : ℝ} {u : Space n × ℝ → ℝ}
    (hc : 0 < c) (hu : ContDiffOn ℝ 2 u (halfSpace n)) (hwave : Solves c u)
    (x₀ : Space n) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    (∀ t ∈ Ioo 0 t₀, ∃ e' : ℝ,
      HasDerivAt (waveEnergy c u x₀ t₀) e' t ∧ e' ≤ 0) ∧
    (∀ t ∈ Ico 0 t₀, waveEnergy c u x₀ t₀ t ≤ waveEnergy c u x₀ t₀ 0) ∧
    ((∀ x ∈ ball x₀ (c * t₀), u (x, 0) = 0 ∧
      derivWithin (fun s => u (x, s)) (Ici 0) 0 = 0) →
      ∀ t ∈ Icc 0 t₀, ∀ x ∈ closedBall x₀ (c * (t₀ - t)), u (x, t) = 0) := by
  have hm := sharp_antitone hu hc hwave x₀ t₀
  have hb : ∀ t ∈ Ico 0 t₀, waveEnergy c u x₀ t₀ t ≤ waveEnergy c u x₀ t₀ 0 :=
    fun t ht => hm ⟨le_rfl, ht₀⟩ ht ht.1
  refine ⟨?_, hb, zero_cone hu hc ht₀ x₀ hb⟩
  intro t ht
  refine ⟨_, (sharp_diff hu hc x₀ ht).hasDerivAt, ?_⟩
  have hI : Ico 0 t₀ ∈ 𝓝 t := mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Ico_self
  rw [← derivWithin_of_mem_nhds hI]
  exact hm.derivWithin_nonpos

set_option linter.unusedVariables false in
/-- **Finite propagation speed and domain of dependence.** For a real `C²` solution of
`u_tt - c² Δu = 0` on nonnegative times, with positive dimension, positive speed and
apex time `t₀ > 0`, the energy on each shrinking ball has a nonpositive derivative for
`0 < t < t₀` and is bounded by its initial value for `0 ≤ t < t₀`. Zero initial
displacement and velocity on `ball x₀ (c * t₀)` imply that the solution vanishes on the
entire closed backward characteristic cone, including its boundary and apex.

Initial velocity uses the right derivative `derivWithin` on `Ici 0`, consistent
with `C²` regularity on the closed time half-space. At positive times it agrees
with the ordinary derivative. Applying the cone conclusion to the difference of
two solutions shows that initial data in `closedBall x₀ (c * t₀)` determine the
solution at `(x₀, t₀)`.

Source: L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010,
§2.4.3, Theorem 6, pp. 83–84, and §7.2.4, Theorem 6, p. 414,
https://doi.org/10.1090/gsm/019. -/
public theorem finite_speed_domain_of_dependence
    (n : ℕ) (hn : 1 ≤ n) (c : ℝ) (hc : 0 < c)
    (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (hu : ContDiffOn ℝ 2 u (univ ×ˢ Ici 0))
    (hwave : ∀ x : EuclideanSpace ℝ (Fin n), ∀ t : ℝ, 0 < t →
      iteratedDeriv 2 (fun s => u (x, s)) t = c ^ 2 * (Δ (fun y => u (y, t))) x)
    (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) (ht₀ : 0 < t₀) :
    (∀ t ∈ Ioo 0 t₀, ∃ e' : ℝ,
      HasDerivAt (waveEnergy c u x₀ t₀) e' t ∧ e' ≤ 0) ∧
    (∀ t ∈ Ico 0 t₀, waveEnergy c u x₀ t₀ t ≤ waveEnergy c u x₀ t₀ 0) ∧
    ((∀ x ∈ ball x₀ (c * t₀), u (x, 0) = 0 ∧
      derivWithin (fun s => u (x, s)) (Ici 0) 0 = 0) →
      ∀ t ∈ Icc 0 t₀, ∀ x ∈ closedBall x₀ (c * (t₀ - t)), u (x, t) = 0) := by
  -- The source assumes positive dimension; the energy argument also works in dimension zero.
  exact finite_speed_in_any_dimension hc hu hwave x₀ ht₀

end MathlibExt.Analysis.PDE.WaveFiniteSpeedWanted
