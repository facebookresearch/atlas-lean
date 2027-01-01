/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.EntireHeatThreshold.Dissipation
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
import MathlibExt.Analysis.PDE.LaplaceMaximumPrinciple
import MathlibExt.Analysis.InnerProductSpace.HarmonicProducts
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inversion of stationary profiles

To compute the Laplacian of the Kelvin transform, subtract the linear part at the image
point. Its transform is harmonic; for the remainder the second derivative of the inversion
makes no contribution to the trace. Exterior comparison with powers of the norm also
handles positivity and the dimensions below three.
-/

noncomputable section

open Filter Topology Set Metric Laplacian InnerProductSpace EuclideanGeometry
open MathlibExt.Analysis.PDE.LaplaceMaximumPrinciple
open scoped RealInnerProductSpace

namespace MathlibExt.Analysis.PDE.EntireHeatThreshold

variable {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
local notation "X" => EuclideanSpace ℝ (Fin N)

private lemma power_deriv (a : ℝ) (hx : x ≠ 0) :
    HasFDerivAt (fun y : X => ‖y‖ ^ a) ((a * ‖x‖ ^ (a - 2)) • innerSL ℝ x) x := by
  have hpow (y : X) (b : ℝ) : (‖y‖ ^ 2) ^ (b / 2) = ‖y‖ ^ b := by
    rw [Real.rpow_div_two_eq_sqrt _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hn := norm_pos_iff.mpr hx
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.rpow_const
    (p := a / 2) (Or.inl (by positivity))
  rw [show a / 2 - 1 = (a - 2) / 2 by ring, hpow,
    show (fun y : X => (‖y‖ ^ 2) ^ (a / 2)) = fun y => ‖y‖ ^ a from funext fun y => hpow y a] at h
  convert h using 1
  ext y
  simp only [smul_apply, two_smul, add_apply, smul_eq_mul]
  ring

/-- Away from the origin, the Laplacian in dimension `N` of the norm to any real power
`a` is `a (a+N-2)` times the norm to the power `a-2`. -/
public theorem laplacian_power (a : ℝ) (hx : x ≠ 0) :
    Δ ((fun y => ‖y‖ ^ a) : X → ℝ) x = a * (a + N - 2) * ‖x‖ ^ (a - 2) := by
  let f : X → ℝ := fun y => ‖y‖ ^ a
  let c : X → ℝ := fun y => a * ‖y‖ ^ (a - 2)
  let L : X →L[ℝ] X →L[ℝ] ℝ := innerSL ℝ
  have he : fderiv ℝ f =ᶠ[𝓝 x] (fun y => c y • L y) := by
    filter_upwards [eventually_ne_nhds hx] with y hy using (power_deriv a hy).fderiv
  have hc : HasFDerivAt c (a • (((a - 2) * ‖x‖ ^ (a - 2 - 2)) • innerSL ℝ x)) x :=
    (power_deriv (a - 2) hx).const_mul a
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  have diag (i : Fin N) : iteratedFDeriv ℝ 2 f x ![b i, b i] =
      c x + a * (a - 2) * ‖x‖ ^ (a - 2 - 2) * ⟪x, b i⟫ ^ 2 := by
    rw [iteratedFDeriv_two_apply, he.fderiv_eq, fderiv_fun_smul hc.differentiableAt
      L.differentiableAt, hc.fderiv, L.fderiv]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    change c x * ⟪b i, b i⟫ + a * ((a - 2) * ‖x‖ ^ (a - 2 - 2) * ⟪x, b i⟫) *
      ⟪x, b i⟫ = _
    rw [real_inner_self_eq_norm_sq, OrthonormalBasis.norm_eq_one]
    ring
  change Δ f x = _
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp_rw [diag, Finset.sum_add_distrib, ← Finset.mul_sum, OrthonormalBasis.sum_sq_inner_left,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hr : ‖x‖ ^ (a - 2 - 2) * ‖x‖ ^ 2 = ‖x‖ ^ (a - 2) := by
    rw [← Real.rpow_two, ← Real.rpow_add (norm_pos_iff.mpr hx), sub_add_cancel]
  rw [mul_assoc (a * (a - 2)), hr]
  unfold c
  ring

private lemma power_smooth (a : ℝ) (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (fun y : X => ‖y‖ ^ a) x := by
  exact (contDiffAt_id.norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)

private lemma laplacian_power_mul (a : ℝ) (hx : x ≠ 0) (hu : ContDiffAt ℝ 2 u x) :
    Δ ((fun y => ‖y‖ ^ a * u y) : X → ℝ) x = ‖x‖ ^ a * Δ u x +
      a * ‖x‖ ^ (a - 2) * ((a + N - 2) * u x + 2 * fderiv ℝ u x x) := by
  rw [HarmonicProducts.laplacian_mul (power_smooth a hx) hu, laplacian_power a hx,
    inner_gradient_left, (power_deriv a hx).fderiv, smul_apply, smul_eq_mul,
    innerSL_apply_apply, real_inner_comm (gradient u x), inner_gradient_left]
  ring

private lemma laplacian_linear (L : X →L[ℝ] ℝ) (x : X) : Δ (⇑L) x = 0 := by
  have h : fderiv ℝ L = fun _ => L := funext fun _ => L.fderiv
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp [iteratedFDeriv_two_apply, h]

private lemma inversion_at (x : X) : inversion 0 1 x = (1 / ‖x‖) ^ 2 • x := by
  simp [inversion]

private lemma laplacian_critical_comp (hx : x ≠ 0) (hu : ContDiff ℝ 2 u)
    (hc : fderiv ℝ u (inversion 0 1 x) = 0) :
    Δ (u ∘ inversion 0 1) x = (1 / ‖x‖) ^ 4 * Δ u (inversion 0 1 x) := by
  let I : X → X := inversion 0 1
  let R := (ℝ ∙ x)ᗮ.reflection
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  have hI : ContDiffAt ℝ 2 I x :=
    contDiffAt_const.inversion contDiffAt_const contDiffAt_id hx
  have hi := hI.differentiableAt (by norm_num)
  have hi' : DifferentiableAt ℝ (fderiv ℝ I) x :=
    (hI.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hu' : DifferentiableAt ℝ (fderiv ℝ u) (I x) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero _
  have hchain : fderiv ℝ (u ∘ I) =ᶠ[𝓝 x] fun y =>
      ((fderiv ℝ u ∘ I) y).comp (fderiv ℝ I y) := by
    filter_upwards [hI.eventually (by norm_num)] with y hy
    exact fderiv_comp y (hu.differentiable (by norm_num) _) (hy.differentiableAt (by norm_num))
  have hix (v : X) : fderiv ℝ I x v = (1 / ‖x‖) ^ 2 • R v := by
    simp [I, R, fderiv_inversion, smul_apply]
  have hdiag (v : X) : fderiv ℝ (fderiv ℝ (u ∘ I)) x v v =
      (1 / ‖x‖) ^ 4 * fderiv ℝ (fderiv ℝ u) (I x) (R v) (R v) := by
    rw [hchain.fderiv_eq, fderiv_clm_comp (hu'.comp x hi) hi', fderiv_comp x hu' hi]
    change fderiv ℝ u (I x) (fderiv ℝ (fderiv ℝ I) x v v) +
      fderiv ℝ (fderiv ℝ u) (I x) (fderiv ℝ I x v) (fderiv ℝ I x v) = _
    change fderiv ℝ u (I x) = 0 at hc
    simp only [hc, hix, map_smul, smul_apply, smul_eq_mul, zero_apply]
    ring
  change Δ (u ∘ I) x = (1 / ‖x‖) ^ 4 * Δ u (I x)
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b,
    laplacian_eq_iteratedFDeriv_orthonormalBasis u (b.map R), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    OrthonormalBasis.map_apply, hdiag]

/-- Kelvin transform about the unit sphere in dimension `N`. Only values off zero are used. -/
@[expose] public def kelvin (u : X → ℝ) (x : X) : ℝ := ‖x‖ ^ (2 - N : ℝ) * u (inversion 0 1 x)

/-- The Kelvin transform of a `C²` field is `C²` at each nonzero point. -/
public theorem kelvin_smooth (hu : ContDiff ℝ 2 u) (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (kelvin u) x := by
  have hi : ContDiffAt ℝ 2 (inversion (0 : X) 1) x :=
    contDiffAt_const.inversion contDiffAt_const contDiffAt_id hx
  exact (power_smooth _ hx).mul (hu.contDiffAt.comp x hi)

private lemma kelvin_linear (hx : x ≠ 0) (L : X →L[ℝ] ℝ) : Δ (kelvin L) x = 0 := by
  have h : kelvin L =ᶠ[𝓝 x] fun y => ‖y‖ ^ (-(N : ℝ)) * L y := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    change ‖y‖ ^ (2 - N : ℝ) * L (inversion 0 1 y) = _
    rw [inversion_at, map_smul, smul_eq_mul, ← mul_assoc, one_div, inv_pow,
      ← Real.rpow_two, ← Real.rpow_neg (norm_nonneg _), ← Real.rpow_add (norm_pos_iff.mpr hy),
      show (2 - N : ℝ) + -2 = -N by ring]
  rw [(laplacian_congr_nhds h).self_of_nhds, laplacian_power_mul _ hx L.contDiff.contDiffAt,
    laplacian_linear, L.fderiv]
  ring

private lemma kelvin_critical (hx : x ≠ 0) (hu : ContDiff ℝ 2 u)
    (hc : fderiv ℝ u (inversion 0 1 x) = 0) :
    Δ (kelvin u) x = ‖x‖ ^ (-(N : ℝ) - 2) * Δ u (inversion 0 1 x) := by
  have hi : ContDiffAt ℝ 2 (inversion (0 : X) 1) x :=
    contDiffAt_const.inversion contDiffAt_const contDiffAt_id hx
  have hd : fderiv ℝ (u ∘ inversion 0 1) x = 0 := by
    rw [fderiv_comp x (hu.differentiable (by norm_num) _) (hi.differentiableAt (by norm_num)), hc]
    simp
  change Δ (fun y => ‖y‖ ^ (2 - N : ℝ) * (u ∘ inversion 0 1) y) x = _
  rw [laplacian_power_mul _ hx (hu.contDiffAt.comp x hi), hd,
    laplacian_critical_comp hx hu hc]
  have h : ‖x‖ ^ (2 - N : ℝ) * (1 / ‖x‖) ^ 4 = ‖x‖ ^ (-(N : ℝ) - 2) := by
    rw [one_div, inv_pow, show ‖x‖ ^ 4 = ‖x‖ ^ (4 : ℝ) by norm_num,
      ← Real.rpow_neg (norm_nonneg _), ← Real.rpow_add (norm_pos_iff.mpr hx)]
    congr 1
    ring
  rw [← mul_assoc, h, zero_apply]
  ring

private lemma kelvin_laplacian (hu : ContDiff ℝ 2 u) (hx : x ≠ 0) :
    Δ (kelvin u) x = ‖x‖ ^ (-(N : ℝ) - 2) * Δ u (inversion 0 1 x) := by
  let L := fderiv ℝ u (inversion 0 1 x)
  have h : fderiv ℝ (u - ⇑L) (inversion 0 1 x) = 0 := by
    rw [fderiv_sub (hu.differentiable (by norm_num) _) L.differentiableAt, L.fderiv]
    exact sub_self L
  have h₁ := kelvin_critical (u := u - ⇑L) hx (hu.sub L.contDiff) h
  have h₂ : kelvin (u - ⇑L) = kelvin u - kelvin L := by
    ext y
    simp [kelvin, mul_sub]
  rwa [h₂, (kelvin_smooth hu hx).laplacian_sub (kelvin_smooth L.contDiff hx),
    kelvin_linear hx, sub_zero, hu.contDiffAt.laplacian_sub L.contDiff.contDiffAt,
    laplacian_linear, sub_zero] at h₁

/-- The Kelvin transform of a nonnegative entire `C²` solution to `-Δu = u^p` satisfies
the weighted equation with exponent `p (N-2) - N - 2` at each point different from zero. -/
public theorem kelvin_equation {p : ℝ} (hu : ContDiff ℝ 2 u) (hn : ∀ x, 0 ≤ u x)
    (he : ∀ x, -Δ u x = u x ^ p) (hx : x ≠ 0) :
    -Δ (kelvin u) x = ‖x‖ ^ (p * (N - 2 : ℝ) - N - 2) * kelvin u x ^ p := by
  rw [kelvin_laplacian hu hx, ← mul_neg, he, kelvin, Real.mul_rpow (by positivity) (hn _),
    ← Real.rpow_mul (norm_nonneg _), ← mul_assoc, ← Real.rpow_add (norm_pos_iff.mpr hx)]
  ring_nf

private lemma exterior (hu : ContDiff ℝ 2 u) (hn : ∀ x, 0 ≤ u x) (hs : ∀ x, Δ u x ≤ 0)
    {r : ℝ} (hr : 0 < r) (hb : ∀ x, ‖x‖ ≤ r → 1 / 2 ≤ u x) {a : ℝ}
    (ha : a < 0) (hd : a + N < 2) (hx : r < ‖x‖) :
    1 / 2 * (‖x‖ / r) ^ a ≤ u x := by
  let c := (1 / 2 : ℝ) / r ^ a
  have hc : 0 < c := by unfold c; positivity
  let g : X → ℝ := fun z => ‖z‖ ^ a
  let f := c • g - u
  rw [Real.div_rpow (norm_nonneg _) hr.le, ← mul_div_assoc, mul_comm (1 / 2 : ℝ),
    mul_div_assoc, mul_comm]
  by_contra! h
  have hfx : 0 < f x := sub_pos.mpr h
  have ht : Tendsto (fun R : ℝ => c * R ^ a) atTop (𝓝 0) := by
    simpa only [neg_neg, mul_zero] using (tendsto_const_nhds (x := c)).mul
      (tendsto_rpow_neg_atTop (neg_pos.mpr ha))
  obtain ⟨R, hR, hsmall⟩ := ((eventually_gt_atTop ‖x‖).and (ht.eventually_lt_const hfx)).exists
  let K := closedBall (0 : X) R ∩ {y : X | r ≤ ‖y‖}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  have cx : x ∈ K := ⟨mem_closedBall.mpr (by rw [dist_zero_right]; exact hR.le), hx.le⟩
  have cn : ∀ y ∈ K, y ≠ 0 := fun y hy => norm_pos_iff.mp (hr.trans_le hy.2)
  have cf : ContinuousOn f K := fun y hy =>
    (((power_smooth a (cn y hy)).continuousAt.const_smul c).sub
      hu.continuous.continuousAt).continuousWithinAt
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨x, cx⟩ cf
  have hlt : f x ≤ f y := hmax cx
  have hy' := mem_closedBall.mp hy.1
  rw [dist_zero_right] at hy'
  have hl : r < ‖y‖ := by
    rcases (show r ≤ ‖y‖ from hy.2).eq_or_lt with h | h
    · have he : c * g y = 1 / 2 := by
        unfold c g
        rw [← h, div_mul_cancel₀ _ (by positivity)]
      have hm := hb y h.ge
      change f x ≤ c * g y - u y at hlt
      linarith
    exact h
  have hh : ‖y‖ < R := by
    rcases hy'.eq_or_lt with h | h
    · change f x ≤ c * ‖y‖ ^ a - u y at hlt
      rw [h] at hlt
      linarith [hn y]
    exact h
  have hmem : K ∈ 𝓝 y := inter_mem
    (mem_of_superset (isOpen_ball.mem_nhds (mem_ball.mpr (by rwa [dist_zero_right])))
      ball_subset_closedBall) (continuous_norm.continuousAt.eventually (le_mem_nhds hl))
  have hg : ContDiffAt ℝ 2 g y := power_smooth _ (cn _ hy)
  have hcg : ContDiffAt ℝ 2 (c • g) y := hg.const_smul c
  have hcrit : Δ f y ≤ 0 := laplacian_nonpos_of_isLocalMax (hcg.sub hu.contDiffAt)
    (hmax.isLocalMax hmem)
  unfold f at hcrit
  rw [hcg.laplacian_sub hu.contDiffAt, laplacian_smul c hg, smul_eq_mul,
    show Δ g y = _ from laplacian_power a (cn _ hy)] at hcrit
  have hprod := mul_pos hc (mul_pos (mul_pos_of_neg_of_neg ha
    (show a + N - 2 < 0 by linarith)) (Real.rpow_pos_of_pos (hr.trans hl) (a - 2)))
  linarith [hs y]

private lemma core_ball (hu : ContDiff ℝ 2 u) (h0 : u 0 = 1) :
    ∃ r > (0 : ℝ), ∀ x, ‖x‖ ≤ r → 1 / 2 ≤ u x := by
  have he : ∀ᶠ x in 𝓝 (0 : X), 1 / 2 ≤ u x :=
    hu.continuous.continuousAt.eventually (le_mem_nhds (by rw [h0]; norm_num))
  obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp he
  exact ⟨r, hr, fun x hx => hb (mem_closedBall.mpr (by rwa [dist_zero_right]))⟩

/-- A nonnegative `C²` field with nonpositive Laplacian everywhere and value one at zero
is positive on all of Euclidean space. -/
public theorem positive_of_superharmonic (hu : ContDiff ℝ 2 u) (hn : ∀ x, 0 ≤ u x)
    (hs : ∀ x, Δ u x ≤ 0) (h0 : u 0 = 1) (x : X) : 0 < u x := by
  obtain ⟨r, hr, hb⟩ := core_ball hu h0
  rcases le_or_gt ‖x‖ r with hx | hx
  · exact lt_of_lt_of_le (by norm_num) (hb _ hx)
  have h := exterior hu hn hs hr hb (a := -(N : ℝ) - 1) (by linarith) (by linarith) hx
  have hx0 := hr.trans hx
  exact lt_of_lt_of_le (by positivity) h

private lemma no_uniform_source (hu : ContDiff ℝ 2 u) (hn : ∀ x, 0 ≤ u x)
    (h0 : u 0 = 1) {c : ℝ} (hc : 0 < c) (he : ∀ x, c ≤ -Δ u x) : False := by
  let d := c / (2 * N + 1 : ℝ)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d * (2 * N : ℝ) < c := by
    unfold d
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith
  let g : X → ℝ := fun y => ‖y‖ ^ 2
  let f := -u - d • g
  have hg : ContDiff ℝ 2 g := contDiff_norm_sq ℝ
  have hf : ContDiff ℝ 2 f := hu.neg.sub (hg.const_smul d)
  let R := 1 / d + 1
  have hR : 0 < R := by unfold R; positivity
  have hR' : 1 < d * R ^ 2 := by
    have h1 : 1 < R := by unfold R; exact lt_add_of_pos_left _ (by positivity)
    have h2 : d * R = 1 + d := by unfold R; field_simp
    nlinarith [mul_lt_mul_of_pos_left (show R < R ^ 2 by nlinarith) hd]
  obtain ⟨y, hy, hm⟩ := (isCompact_closedBall (0 : X) R).exists_isMaxOn
    ⟨0, mem_closedBall_self hR.le⟩ hf.continuous.continuousOn
  have hle : f 0 ≤ f y := hm (mem_closedBall_self hR.le)
  have hi : y ∈ ball (0 : X) R := by
    rw [mem_ball, dist_zero_right]
    have hb := mem_closedBall.mp hy
    rw [dist_zero_right] at hb
    refine hb.lt_of_ne fun heq => ?_
    simp only [f, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, g, h0, norm_zero,
      heq] at hle
    linarith [hn y]
  have hmax : Δ f y ≤ 0 := laplacian_nonpos_of_isLocalMax hf.contDiffAt
    (hm.isLocalMax (mem_of_superset (isOpen_ball.mem_nhds hi) ball_subset_closedBall))
  have hg' : ContDiffAt ℝ 2 (d • g) y := hg.contDiffAt.const_smul d
  have hu' : ContDiffAt ℝ 2 (-u) y := hu.contDiffAt.neg
  unfold f at hmax
  rw [hu'.laplacian_sub hg', laplacian_neg, Pi.neg_apply, laplacian_smul d hg.contDiffAt,
    smul_eq_mul, show Δ g y = 2 * (N : ℝ) by simp [g, laplacian_norm_sq]] at hmax
  linarith [he y]

/-- In dimensions at most two there is no bounded nonnegative entire `C²` solution of
`-Δu = u^p` with `u 0 = 1` for `p > 1`. -/
public theorem noSteady_low {p : ℝ} (hp : 1 < p) (hN : N ≤ 2) : NoSteady N p := by
  intro v hv h0 hn _ he
  have hs (x) : Δ v x ≤ 0 := neg_nonneg.mp ((he x).symm ▸ Real.rpow_nonneg (hn x) p)
  obtain ⟨r, hr, hb⟩ := core_ball hv h0
  apply no_uniform_source hv hn h0 (c := (1 / 2 : ℝ) ^ p) (by positivity)
  intro y
  rw [he]
  apply Real.rpow_le_rpow (by norm_num) _ (by linarith)
  rcases le_or_gt ‖y‖ r with hy | hy
  · exact hb _ hy
  have hdim : (N : ℝ) ≤ 2 := by exact_mod_cast hN
  have hlim : Tendsto (fun a : ℝ => 1 / 2 * (‖y‖ / r) ^ a) (𝓝[<] 0) (𝓝 (1 / 2 : ℝ)) := by
    have h : Continuous (fun a : ℝ => 1 / 2 * (‖y‖ / r) ^ a) := by
      have hpos : 0 < ‖y‖ / r := div_pos (hr.trans hy) hr
      fun_prop (disch := positivity)
    simpa using h.continuousWithinAt (x := 0) (s := Iio 0) |>.tendsto
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact exterior hv hn hs hr hb ha (by have : a < 0 := ha; linarith) hy

end MathlibExt.Analysis.PDE.EntireHeatThreshold
