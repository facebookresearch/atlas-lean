/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.EntireHeatThreshold.Dissipation
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Analysis.Calculus.Deriv.Prod
import MathlibExt.Analysis.PDE.LaplaceMaximumPrinciple
import MathlibExt.Analysis.Complex.LogNormHarmonicPlane
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interior estimates for the heat operator

Reflecting a field across a plane through the center of a cylinder reduces a directional
estimate to comparison with a quadratic barrier on a half cylinder. Applying the same estimate
to spatial differences controls the second derivative without a mixed derivative assumption.
-/

noncomputable section

open Filter Metric Topology Set Laplacian InnerProductSpace
open MathlibExt.Analysis.PDE.LaplaceMaximumPrinciple
open MathlibExt.Analysis.Complex.LogNormHarmonicPlaneWanted (laplacian_comp_linearIsometryEquiv)
open scoped RealInnerProductSpace

namespace MathlibExt.Analysis.PDE.EntireHeatThreshold

variable {N : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin N)
local notation "Z" => EuclideanSpace ℝ (Fin N) × ℝ

/-- Spatial Fréchet derivative at fixed time. -/
@[expose] public def spatial {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : Z → F) (q : Z) : X →L[ℝ] F := fderiv ℝ (fun x => u (x, q.2)) q.1

/-- Time derivative minus the spatial Laplacian. -/
@[expose] public def heatOp (u : Z → ℝ) (q : Z) : ℝ :=
  deriv (fun t => u (q.1, t)) q.2 - Δ (fun x => u (x, q.2)) q.1

/-- A continuous field with twice continuously differentiable spatial slices and
pointwise differentiable time slices. -/
public structure Regular (u : Z → ℝ) : Prop where
  continuous : Continuous u
  space : ∀ t, ContDiff ℝ 2 (fun x => u (x, t))
  time : ∀ x, Differentiable ℝ (fun t => u (x, t))

variable {u v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {M : ℝ}

private def barrier (e : X) (M : ℝ) (z : Z) : ℝ :=
  2 * M * (‖z.1‖ ^ 2 + z.2 ^ 2) +
    (2 * N + 4 : ℝ) * M * (1 - (⟪e, z.1⟫ - 1) ^ 2)

private lemma laplacian_cap (e x : X) :
    Δ ((fun y => 1 - (⟪e, y⟫ - 1) ^ 2) : X → ℝ) x = -2 * ‖e‖ ^ 2 := by
  let f : X → ℝ := fun y => 1 - (⟪e, y⟫ - 1) ^ 2
  have hf : ContDiff ℝ 2 f := contDiff_const.sub (((innerSL ℝ e).contDiff.sub contDiff_const).pow 2)
  have hs (v : X) : iteratedFDeriv ℝ 2 f x ![v, v] = -2 * ⟪e, v⟫ ^ 2 := by
    rw [iteratedFDeriv_two_apply_eq_deriv_deriv hf.contDiffAt v]
    let g := fun t : ℝ => ⟪e, x⟫ + t * ⟪e, v⟫ - 1
    have hg (t : ℝ) : HasDerivAt g ⟪e, v⟫ t := by
      simpa [g] using ((((hasDerivAt_id' t).mul_const ⟪e, v⟫).const_add ⟪e, x⟫).sub_const 1)
    have h₁ : deriv (fun t : ℝ => f (x + t • v)) = fun t => -2 * g t * ⟪e, v⟫ := by
      funext t
      have heq : (fun s : ℝ => f (x + s • v)) = fun s => 1 - g s ^ 2 := by
        ext s
        simp [f, g, inner_add_right, real_inner_smul_right]
      rw [heq]
      simpa [neg_mul] using (((hg t).pow 2).const_sub 1).deriv
    rw [h₁]
    exact (((hg 0).const_mul (-2)).mul_const ⟪e, v⟫).deriv.trans (by ring)
  change Δ f x = _
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp_rw [hs, ← Finset.mul_sum, OrthonormalBasis.sum_sq_inner_left]

private lemma barrier_space (e : X) (M t : ℝ) :
    ContDiff ℝ 2 (fun x => barrier e M (x, t)) := by
  unfold barrier
  dsimp only
  apply ContDiff.add
  · exact contDiff_const.mul ((contDiff_norm_sq ℝ).add contDiff_const)
  · exact contDiff_const.mul
      (contDiff_const.sub (((innerSL ℝ e).contDiff.sub contDiff_const).pow 2))

private lemma heat_barrier {e : X} (he : ‖e‖ = 1) (M : ℝ) (z : Z) :
    heatOp (barrier e M) z = 4 * M * z.2 + 8 * M := by
  let f : X → ℝ := fun x => ‖x‖ ^ 2
  let g : X → ℝ := fun x => 1 - (⟪e, x⟫ - 1) ^ 2
  let c : ℝ := (2 * N + 4 : ℝ) * M
  have hf : ContDiffAt ℝ 2 f z.1 := (contDiff_norm_sq ℝ).contDiffAt
  have hg : ContDiffAt ℝ 2 g z.1 :=
    (contDiff_const.sub (((innerSL ℝ e).contDiff.sub contDiff_const).pow 2)).contDiffAt
  have ht : deriv (fun t => barrier e M (z.1, t)) z.2 = 4 * M * z.2 := by
    have h := ((((hasDerivAt_id' z.2).pow 2).const_add (f z.1)).const_mul
      (2 * M)).add_const (c * g z.1)
    exact h.deriv.trans (by norm_num; ring)
  let k : X → ℝ := fun _ => z.2 ^ 2
  have hk : ContDiffAt ℝ 2 k z.1 := contDiffAt_const
  unfold heatOp
  rw [ht]
  change 4 * M * z.2 - Δ ((2 * M) • (f + k) + c • g) z.1 = _
  have hfk : ContDiffAt ℝ 2 (f + k) z.1 := hf.add hk
  have h₁ : ContDiffAt ℝ 2 ((2 * M) • (f + k)) z.1 := hfk.const_smul (2 * M)
  have h₂ : ContDiffAt ℝ 2 (c • g) z.1 := hg.const_smul c
  rw [h₁.laplacian_add h₂, laplacian_smul _ hfk, laplacian_smul _ hg, hf.laplacian_add hk,
    show Δ f z.1 = 2 * (N : ℝ) by simp [f, laplacian_norm_sq],
    show Δ g z.1 = -2 * ‖e‖ ^ 2 from laplacian_cap _ _, he]
  simp [k, c, smul_eq_mul]
  ring

private lemma Regular.sub (hu : Regular u) (hv : Regular v) : Regular (u - v) :=
  ⟨hu.continuous.sub hv.continuous, fun t => (hu.space t).sub (hv.space t),
    fun x => (hu.time x).sub (hv.time x)⟩

private lemma Regular.heat_sub (hu : Regular u) (hv : Regular v) (z : Z) :
    heatOp (u - v) z = heatOp u z - heatOp v z := by
  have ht := ((hu.time z.1 z.2).hasDerivAt.sub (hv.time z.1 z.2).hasDerivAt).deriv
  have hx := ((hu.space z.2).contDiffAt (x := z.1)).laplacian_sub (hv.space z.2).contDiffAt
  unfold heatOp
  change deriv ((fun t => u (z.1, t)) - (fun t => v (z.1, t))) z.2 -
    Δ ((fun x => u (x, z.2)) - (fun x => v (x, z.2))) z.1 = _
  rw [ht, hx]
  ring

private lemma Regular.space_sub (hu : Regular u) (hv : Regular v) (z : Z) :
    spatial (u - v) z = spatial u z - spatial v z := by
  exact (((hu.space z.2).differentiable (by norm_num) z.1).hasFDerivAt.sub
    ((hv.space z.2).differentiable (by norm_num) z.1).hasFDerivAt).fderiv

private lemma max_heat_nonneg (hu : Regular u) {z : Z} (h : IsLocalMax u z) :
    0 ≤ heatOp u z := by
  have ht : IsLocalMax (fun t => u (z.1, t)) z.2 :=
    h.comp_continuous (g := fun t => (z.1, t)) (by fun_prop)
  have hx : IsLocalMax (fun x => u (x, z.2)) z.1 :=
    h.comp_continuous (g := fun x => (x, z.2)) (by fun_prop)
  unfold heatOp
  rw [ht.hasDerivAt_eq_zero (hu.time z.1 z.2).hasDerivAt]
  exact sub_nonneg.mpr (laplacian_nonpos_of_isLocalMax (hu.space _).contDiffAt hx)

private lemma compare_half (hu : Regular u) {e : X} (he : ‖e‖ = 1) (hM : 0 < M)
    (h0 : ∀ z, ⟪e, z.1⟫ = 0 → u z = 0)
    (hb : ∀ z ∈ closedBall (0 : Z) 1, u z ≤ 2 * M ∧ heatOp u z ≤ 2 * M) :
    ∀ z ∈ closedBall (0 : Z) 1, 0 ≤ ⟪e, z.1⟫ → u z ≤ barrier e M z := by
  intro y hy hy'
  have hreg : Regular (barrier e M) := by
    refine ⟨?_, barrier_space _ _, ?_⟩
    · unfold barrier
      fun_prop
    · intro x
      unfold barrier
      dsimp only
      fun_prop
  let K := closedBall (0 : Z) 1 ∩ {z : Z | 0 ≤ ⟪e, z.1⟫}
  have hcont : Continuous (fun z : Z => ⟪e, z.1⟫) := by fun_prop
  have hc : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const hcont)
  obtain ⟨x, hx, hmax⟩ := hc.exists_isMaxOn ⟨y, hy, hy'⟩
    (hu.sub hreg).continuous.continuousOn
  suffices u x ≤ barrier e M x by
    exact sub_nonpos.mp ((hmax (show y ∈ K from ⟨hy, hy'⟩)).trans (sub_nonpos.mpr this))
  obtain ⟨hx, hx'⟩ := hx
  change 0 ≤ ⟪e, x.1⟫ at hx'
  have hnorm := mem_closedBall.mp hx
  rw [dist_zero_right, Prod.norm_def] at hnorm
  have hleft := (max_le_iff.mp hnorm).1
  have hright := (max_le_iff.mp hnorm).2
  have hinner : ⟪e, x.1⟫ ≤ 1 := (real_inner_le_norm _ _).trans (by simpa [he] using hleft)
  have hcap : 0 ≤ (2 * N + 4 : ℝ) * M * (1 - (⟪e, x.1⟫ - 1) ^ 2) :=
    mul_nonneg (by positivity) (by nlinarith)
  obtain ⟨hb₁, hb₂⟩ := hb x hx
  rcases hx'.eq_or_lt with hz | hp
  · rw [h0 x hz.symm]
    exact add_nonneg (by positivity) hcap
  rcases hnorm.eq_or_lt with hz | hl
  · have hsq : 1 ≤ ‖x.1‖ ^ 2 + x.2 ^ 2 := by
      rw [Real.norm_eq_abs] at hz
      rcases max_choice ‖x.1‖ |x.2| with h | h
      · rw [h] at hz
        nlinarith [sq_nonneg x.2]
      · rw [h] at hz
        nlinarith [sq_abs x.2, sq_nonneg ‖x.1‖]
    exact hb₁.trans ((le_mul_of_one_le_right (by positivity) hsq).trans
      (le_add_of_nonneg_right hcap))
  have hK : K ∈ 𝓝 x := by
    refine inter_mem (mem_of_superset (isOpen_ball.mem_nhds ?_) ball_subset_closedBall)
      (hcont.continuousAt.eventually (le_mem_nhds hp))
    rwa [mem_ball, dist_zero_right, Prod.norm_def]
  have h := max_heat_nonneg (hu.sub hreg) (hmax.isLocalMax hK)
  rw [hu.heat_sub hreg, heat_barrier he] at h
  rw [Real.norm_eq_abs] at hright
  nlinarith [(abs_le.mp hright).1]

private lemma Regular.translate (hu : Regular u) (q : Z) : Regular (fun z => u (z + q)) := by
  refine ⟨hu.continuous.comp (continuous_id.add continuous_const), ?_, ?_⟩
  · intro t
    exact (hu.space (t + q.2)).comp (contDiff_id.add contDiff_const)
  · intro x
    exact (hu.time (x + q.1)).comp (differentiable_id.add (differentiable_const _))

private lemma heat_translate (u : Z → ℝ) (q z : Z) :
    heatOp (fun a => u (a + q)) z = heatOp u (z + q) := by
  let f := fun t => u (z.1 + q.1, t)
  let g := fun x => u (x, z.2 + q.2)
  change deriv (fun t => f (t + q.2)) z.2 - Δ (fun y => g (y + q.1)) z.1 =
    deriv f (z.2 + q.2) - Δ g (z.1 + q.1)
  simp only [deriv, fderiv_comp_add_right, laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    iteratedFDeriv_comp_add_right]

private lemma slope_bound (hu : Regular u) (hM : 0 < M)
    (hb : ∀ z ∈ closedBall (0 : Z) 1, ‖u z‖ ≤ M ∧ ‖heatOp u z‖ ≤ M)
    {e : X} (he : ‖e‖ = 1) : spatial u 0 e ≤ (2 * N + 4 : ℝ) * M := by
  let R := (ℝ ∙ e)ᗮ.reflection
  let v : Z → ℝ := fun z => u (R z.1, z.2)
  have hv : Regular v :=
    ⟨hu.continuous.comp ((R.continuous.comp continuous_fst).prodMk continuous_snd),
      fun t => (hu.space t).comp R.contDiff, fun x => hu.time (R x)⟩
  have hheat (z : Z) : heatOp v z = heatOp u (R z.1, z.2) := by
    let f := fun y => u (y, z.2)
    change deriv (fun t => u (R z.1, t)) z.2 - Δ (f ∘ R) z.1 = _
    rw [laplacian_comp_linearIsometryEquiv]
    rfl
  have hzero (z : Z) (hz : ⟪e, z.1⟫ = 0) : (u - v) z = 0 := by
    have hr : R z.1 = z.1 := Submodule.reflection_mem_subspace_eq_self
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hz)
    simp [v, hr]
  have hbound (z : Z) (hz : z ∈ closedBall 0 1) :
      (u - v) z ≤ 2 * M ∧ heatOp (u - v) z ≤ 2 * M := by
    have hR : (R z.1, z.2) ∈ closedBall (0 : Z) 1 := by
      simpa only [mem_closedBall, dist_zero_right, Prod.norm_def, LinearIsometryEquiv.norm_map]
        using hz
    obtain ⟨h₁, h₂⟩ := hb z hz
    obtain ⟨h₃, h₄⟩ := hb _ hR
    rw [hu.heat_sub hv, hheat, Pi.sub_apply]
    unfold v
    simp only [Real.norm_eq_abs, abs_le] at h₁ h₂ h₃ h₄
    constructor <;> linarith
  have hcomp := compare_half (hu.sub hv) he hM hzero hbound
  let f : X → ℝ := fun x => u (x, 0)
  let L := spatial u 0
  have hdf : HasFDerivAt f L 0 := ((hu.space 0).differentiable (by norm_num) 0).hasFDerivAt
  have line (v : X) : HasDerivAt (fun t : ℝ => f (t • v)) (L v) 0 := by
    have h : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v
    exact (show HasFDerivAt f L ((0 : ℝ) • v) by simpa using hdf).comp_hasDerivAt 0 h
  have hlim := ((line e).sub (line (-e))).tendsto_slope_zero_right
  suffices L e - L (-e) ≤ 2 * ((2 * N + 4 : ℝ) * M) by
    rw [map_neg] at this
    change L e ≤ _
    linarith
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin, Icc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r hr hr'
  have hr0 : 0 < r := hr
  have hn : ‖r • e‖ = r := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg hr0.le]
  have hin : ⟪e, r • e⟫ = r := by rw [real_inner_smul_right, real_inner_self_eq_norm_sq, he]; ring
  have h := hcomp (r • e, 0) (by simpa [Prod.norm_def, hn] using hr'.2) (hin.symm ▸ hr0.le)
  have hRe : R e = -e := Submodule.reflection_orthogonalComplement_singleton_eq_neg _
  simp only [barrier, Pi.sub_apply, v, map_smul, hRe, hn, hin] at h
  simp only [Pi.sub_apply, zero_add, zero_smul, sub_self, sub_zero, smul_eq_mul, inv_mul_eq_div]
  rw [div_le_iff₀ hr0]
  unfold f
  nlinarith only [h, mul_nonneg (show 0 ≤ (2 * N + 4 : ℝ) * M - 2 * M by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hM.le]) (sq_nonneg r)]

/-- For a regular field, a common positive bound `M` on the absolute values of the field and
its heat operator on the closed unit ball in the product norm gives the spatial derivative
bound `(2N+4)M` at the center. -/
public theorem spatial_bound (hu : Regular u) (hM : 0 < M) {q : Z}
    (hb : ∀ z ∈ closedBall q 1, ‖u z‖ ≤ M ∧ ‖heatOp u z‖ ≤ M) :
    ‖spatial u q‖ ≤ (2 * N + 4 : ℝ) * M := by
  let w := fun z => u (z + q)
  have hw : ∀ z ∈ closedBall (0 : Z) 1, ‖w z‖ ≤ M ∧ ‖heatOp w z‖ ≤ M := by
    intro z hz
    unfold w
    rw [heat_translate]
    exact hb (z + q) (by simpa [mem_closedBall, dist_eq_norm_sub] using hz)
  have eq : spatial w 0 = spatial u q := by
    let f := fun y => u (y, q.2)
    change fderiv ℝ (fun x => u (x + q.1, (0 : ℝ) + q.2)) 0 = fderiv ℝ f q.1
    rw [zero_add]
    change fderiv ℝ (fun x => f (x + q.1)) 0 = _
    rw [fderiv_comp_add_right, zero_add]
  rw [← eq]
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun e he => ?_
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨?_, slope_bound (hu.translate q) hM hw he⟩
  have h : spatial w 0 (-e) ≤ _ := slope_bound (hu.translate q) hM hw (by simpa using he)
  rw [map_neg] at h
  linarith

private lemma translate_bound (hu : ∀ t, Differentiable ℝ (fun x => u (x, t))) {q : Z}
    (hb : ∀ z ∈ closedBall q 2, ‖spatial u z‖ ≤ M) {a : X} (ha : ‖a‖ ≤ 1)
    {z : Z} (hz : z ∈ closedBall q 1) : ‖u (z + (a, 0)) - u z‖ ≤ M * ‖a‖ := by
  have hs : ∀ y ∈ closedBall z.1 1, ‖fderiv ℝ (fun x => u (x, z.2)) y‖ ≤ M := by
    intro y hy
    apply hb (y, z.2)
    rw [mem_closedBall]
    apply (dist_triangle _ z _).trans
    have h₁ : dist (y, z.2) z ≤ 1 := by
      rw [Prod.dist_eq, max_le_iff, dist_self]
      exact ⟨mem_closedBall.mp hy, zero_le_one⟩
    linarith [mem_closedBall.mp hz]
  have h := (convex_closedBall z.1 (1 : ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hu z.2 x) hs (mem_closedBall_self zero_le_one)
    (show z.1 + a ∈ closedBall z.1 1 by simpa [mem_closedBall, dist_eq_norm_sub] using ha)
  rw [add_sub_cancel_left] at h
  change ‖u (z.1 + a, z.2 + 0) - u (z.1, z.2)‖ ≤ _
  rwa [add_zero]

private lemma spatial_difference (hu : Regular u) (hM : 0 < M) {q : Z}
    (hf : ∀ t, Differentiable ℝ (fun x => heatOp u (x, t)))
    (hb : ∀ z ∈ closedBall q 2, ‖spatial u z‖ ≤ M ∧ ‖spatial (heatOp u) z‖ ≤ M)
    {a : X} (ha : 0 < ‖a‖) (ha' : ‖a‖ ≤ 1) :
    ‖spatial u (q + (a, 0)) - spatial u q‖ ≤ (2 * N + 4 : ℝ) * (M * ‖a‖) := by
  let w := fun z => u (z + (a, 0))
  have hw : Regular w := hu.translate _
  have hdiff : ∀ t, Differentiable ℝ (fun x => u (x, t)) :=
    fun t => (hu.space t).differentiable (by norm_num)
  have h : ∀ z ∈ closedBall q 1, ‖(w - u) z‖ ≤ M * ‖a‖ ∧ ‖heatOp (w - u) z‖ ≤ M * ‖a‖ := by
    intro z hz
    rw [hw.heat_sub hu]
    unfold w
    rw [heat_translate]
    exact ⟨translate_bound hdiff (fun x hx => (hb x hx).1) ha' hz,
      translate_bound hf (fun x hx => (hb x hx).2) ha' hz⟩
  have H := spatial_bound (hw.sub hu) (mul_pos hM ha) h
  have heq : spatial w q = spatial u (q + (a, 0)) := by
    let f := fun y => u (y, q.2 + 0)
    change fderiv ℝ (fun x => f (x + a)) q.1 = fderiv ℝ f (q.1 + a)
    rw [fderiv_comp_add_right]
  rwa [hw.space_sub hu, heq] at H

/-- If `u` is regular with spatially differentiable heat operator, and both spatial derivatives
are bounded in norm by a positive `M` on the closed product ball of radius two, then the second
spatial derivative of `u` has norm at most `(2N+4)M` at its center. -/
public theorem second_spatial_bound (hu : Regular u) (hM : 0 < M) {q : Z}
    (hf : ∀ t, Differentiable ℝ (fun x => heatOp u (x, t)))
    (hb : ∀ z ∈ closedBall q 2, ‖spatial u z‖ ≤ M ∧ ‖spatial (heatOp u) z‖ ≤ M) :
    ‖spatial (spatial u) q‖ ≤ (2 * N + 4 : ℝ) * M := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun e he => ?_
  have h : Differentiable ℝ (fun x => spatial u (x, q.2)) :=
    ((hu.space q.2).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hd : HasDerivAt (fun s : ℝ => spatial u (q.1 + s • e, q.2))
      (spatial (spatial u) q e) 0 := by
    have hline : HasDerivAt (fun s : ℝ => q.1 + s • e) e 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add q.1)
    simpa [spatial, Function.comp_def] using
      ((h _).hasFDerivAt.comp_hasDerivAt 0 hline)
  apply le_of_tendsto hd.tendsto_slope_zero_right.norm
  filter_upwards [self_mem_nhdsWithin, Icc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r hr hr'
  have hr0 : 0 < r := hr
  have hn : ‖r • e‖ = r := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg hr0.le]
  have hle := spatial_difference hu hM hf hb (a := r • e) (by rwa [hn]) (by rw [hn]; exact hr'.2)
  rw [show q + (r • e, 0) = (q.1 + r • e, q.2) by ext <;> simp, hn] at hle
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, inv_mul_eq_div, div_le_iff₀ hr0]
  simpa only [zero_add, zero_smul, add_zero, Prod.mk.eta, ← mul_assoc] using hle

/-! ## Compactness on expanding cylinders -/

/-- A nonnegative entire field of class `C¹` with `C²` spatial slices, continuous spatial
Hessian and heat operator equal to its `p`-th power. -/
public structure Solution (p : ℝ) (u : Z → ℝ) : Prop where
  smooth : ContDiff ℝ 1 u
  twice : ∀ t, ContDiff ℝ 2 (fun x => u (x, t))
  hessian : Continuous (spatial (spatial u))
  nonneg : ∀ z, 0 ≤ u z
  equation : ∀ z, heatOp u z = u z ^ p

variable {p : ℝ}

private lemma Solution.regular (hu : Solution p u) : Regular u := by
  refine ⟨hu.smooth.continuous, hu.twice, fun x => ?_⟩
  exact (hu.smooth.differentiable one_ne_zero).comp
    ((differentiable_const x).prodMk differentiable_id)

private lemma Solution.source (hu : Solution p u) (hp : 1 < p) (z : Z) :
    HasFDerivAt (fun x => heatOp u (x, z.2))
      ((p * u z ^ (p - 1)) • spatial u z) z.1 := by
  simp only [hu.equation]
  exact ((hu.twice z.2).differentiable (by norm_num) z.1).hasFDerivAt.rpow_const (Or.inr hp.le)

private lemma joint_formula (h : ContDiff ℝ 1 u) (z : Z) :
    heatOp u z = fderiv ℝ u z (0, 1) -
      ∑ i : Fin N, spatial (spatial u) z (EuclideanSpace.basisFun (Fin N) ℝ i)
        (EuclideanSpace.basisFun (Fin N) ℝ i) := by
  have ht : HasDerivAt (fun t : ℝ => (z.1, t)) ((0, 1) : Z) z.2 :=
    HasDerivAt.prodMk (hasDerivAt_const z.2 z.1) (hasDerivAt_id' z.2)
  have hd : HasDerivAt (fun t => u (z.1, t)) (fderiv ℝ u z (0, 1)) z.2 :=
    (h.differentiable one_ne_zero z).hasFDerivAt.comp_hasDerivAt z.2 ht
  unfold heatOp
  rw [hd.deriv, laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin N) ℝ)]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, spatial]

private lemma joint_norm (h : ContDiff ℝ 1 u) (z : Z) :
    ‖fderiv ℝ u z‖ ≤ ‖spatial u z‖ + ‖heatOp u z‖ + N * ‖spatial (spatial u) z‖ := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  let H := spatial (spatial u) z
  let L := fderiv ℝ u z
  have ht : ‖L (0, 1)‖ ≤ ‖heatOp u z‖ + N * ‖H‖ := by
    have eq : L (0, 1) = heatOp u z + ∑ i, H (b i) (b i) :=
      (sub_eq_iff_eq_add.mp (joint_formula h z).symm)
    rw [eq]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans ?_))
    calc
      _ ≤ ∑ _ : Fin N, ‖H‖ := by
        apply Finset.sum_le_sum
        intro i _
        have h₁ := (H (b i)).le_opNorm (b i)
        have h₂ := H.le_opNorm (b i)
        simp only [OrthonormalBasis.norm_eq_one, mul_one] at h₁ h₂
        exact h₁.trans h₂
      _ = _ := by simp
  have hx (x : X) : L (x, 0) = spatial u z x := by
    have hd : HasFDerivAt (fun x => u (x, z.2))
        (L.comp (ContinuousLinearMap.inl ℝ X ℝ)) z.1 :=
      (h.differentiable one_ne_zero z).hasFDerivAt.comp z.1 (hasFDerivAt_prodMk_left z.1 z.2)
    unfold spatial
    rw [hd.fderiv]
    rfl
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun y hy => ?_
  have heq : L y = spatial u z y.1 + y.2 • L (0, 1) := by
    rw [← hx, ← map_smul, ← map_add, show (y.1, (0 : ℝ)) + y.2 • ((0, 1) : Z) = y by
      ext <;> simp]
  change ‖L y‖ ≤ _
  rw [heq, add_assoc]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · exact ((spatial u z).le_opNorm y.1).trans
      (mul_le_of_le_one_right (norm_nonneg _) ((show ‖y.1‖ ≤ ‖y‖ from le_max_left _ _).trans hy.le))
  · rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      ((show ‖y.2‖ ≤ ‖y‖ from le_max_right _ _).trans hy.le)).trans ht

private lemma hessian_sub (hu : Regular u) (hv : Regular v) (z : Z) :
    spatial (spatial (u - v)) z = spatial (spatial u) z - spatial (spatial v) z := by
  have hg : spatial (u - v) = spatial u - spatial v := funext (hu.space_sub hv)
  rw [hg]
  exact ((((hu.space z.2).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
    z.1).hasFDerivAt.sub (((hv.space z.2).fderiv_right (m := 1) (by norm_num)).differentiable
      one_ne_zero z.1).hasFDerivAt).fderiv

/-- For `p > 1`, a bound `M` on a nonnegative entire solution in a closed product ball of
radius three controls both its joint first derivative and its spatial Hessian at the center
by a common positive constant depending only on `p`, `N` and `M`. -/
public theorem local_bounds (hp : 1 < p) (N : ℕ) (M : ℝ) :
    ∃ C > (0 : ℝ), ∀ (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ), Solution p u →
      ∀ z, (∀ x ∈ closedBall z 3, u x ≤ M) →
        ‖fderiv ℝ u z‖ ≤ C ∧ ‖spatial (spatial u) z‖ ≤ C := by
  let A := |M| + 1
  let B := A + A ^ p
  let D := (2 * N + 4 : ℝ) * B
  let E := D + p * A ^ (p - 1) * D
  let G := (2 * N + 4 : ℝ) * E
  have hp0 := zero_lt_one.trans hp
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  have hD : 0 < D := by unfold D; positivity
  have hE : 0 < E := by unfold E; positivity
  have hG : 0 < G := by unfold G; positivity
  refine ⟨D + B + N * G + G, by positivity, ?_⟩
  intro u hu z hz
  have hM : M ≤ A := (le_abs_self M).trans (le_add_of_nonneg_right zero_le_one)
  have h₁ (x) (hx : x ∈ closedBall z 3) : ‖u x‖ ≤ B ∧ ‖heatOp u x‖ ≤ B := by
    rw [Real.norm_of_nonneg (hu.nonneg x), hu.equation,
      Real.norm_of_nonneg (Real.rpow_nonneg (hu.nonneg x) _)]
    have h := (hz x hx).trans hM
    exact ⟨h.trans (le_add_of_nonneg_right (by positivity)),
      (Real.rpow_le_rpow (hu.nonneg x) h hp0.le).trans (le_add_of_nonneg_left hA.le)⟩
  have hd (x) (hx : x ∈ closedBall z 2) : ‖spatial u x‖ ≤ D := by
    apply spatial_bound hu.regular hB
    exact fun y hy => h₁ y (closedBall_subset_closedBall'
      (by linarith [mem_closedBall.mp hx] : 1 + dist x z ≤ 3) hy)
  have h₂ : ‖spatial (spatial u) z‖ ≤ G := by
    apply second_spatial_bound hu.regular hE (fun t x => (hu.source hp (x, t)).differentiableAt)
    intro x hx
    have h := (hz x (closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 3) hx)).trans hM
    refine ⟨(hd x hx).trans (le_add_of_nonneg_right (by positivity)), ?_⟩
    have hs : spatial (heatOp u) x = (p * u x ^ (p - 1)) • spatial u x := (hu.source hp x).fderiv
    rw [hs, norm_smul, Real.norm_of_nonneg (mul_nonneg hp0.le (Real.rpow_nonneg (hu.nonneg x) _))]
    apply le_trans _ (le_add_of_nonneg_left hD.le)
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hu.nonneg x) h (sub_nonneg.mpr hp.le)) hp0.le)
        (hd x hx) (norm_nonneg _) (by positivity)
  refine ⟨(joint_norm hu.smooth z).trans ?_, h₂.trans (le_add_of_nonneg_left (by positivity))⟩
  apply le_trans _ (le_add_of_nonneg_right hG.le)
  exact add_le_add (add_le_add (hd z (mem_closedBall_self (by norm_num)))
    (h₁ z (mem_closedBall_self (by norm_num))).2) (mul_le_mul_of_nonneg_left h₂ (by positivity))

section Convergence

variable {A F : Type} [MetricSpace A] [NormedAddCommGroup F]

private def LocalLimit (f : ℕ → A → F) (g : A → F) : Prop :=
  ∀ x, Tendsto (fun a : ℕ × A => f a.1 a.2) (atTop ×ˢ 𝓝 x) (𝓝 (g x))

private def Vanishes (f : ℕ × ℕ → A → F) : Prop :=
  ∀ x, Tendsto (fun a : (ℕ × ℕ) × A => f a.1 a.2) (atTop ×ˢ 𝓝 x) (𝓝 0)

private lemma on_compact {ι : Type} {l : Filter ι} {P : ι → A → Prop}
    (h : ∀ x, ∀ᶠ a : ι × A in l ×ˢ 𝓝 x, P a.1 a.2) {s : Set A} (hs : IsCompact s) :
    ∀ᶠ i in l, ∀ x ∈ s, P i x := by
  have hh : ∀ᶠ a : ι × A in l ×ˢ 𝓝ˢ s, P a.1 a.2 :=
    hs.mem_prod_nhdsSet_of_forall fun x _ => h x
  obtain ⟨p, hp, q, hq, h'⟩ := eventually_prod_iff.mp hh
  exact hp.mono fun _ hi x hx => h' hi (subset_of_mem_nhdsSet hq hx)

private lemma LocalLimit.diff {f : ℕ → A → F} {g : A → F} (h : LocalLimit f g) :
    Vanishes (fun i => f i.1 - f i.2) := by
  intro x
  let l := (atTop : Filter (ℕ × ℕ)) ×ˢ 𝓝 x
  have hi : Tendsto (@Prod.fst ℕ ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_fst
  have hj : Tendsto (@Prod.snd ℕ ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_snd
  have hx : Tendsto (@Prod.snd (ℕ × ℕ) A) l (𝓝 x) := tendsto_snd
  have h₁ := (h x).comp ((hi.comp tendsto_fst).prodMk hx)
  have h₂ := (h x).comp ((hj.comp tendsto_fst).prodMk hx)
  simpa only [sub_self, Function.comp_def, Pi.sub_apply] using h₁.sub h₂

private lemma LocalLimit.locally {f : ℕ → A → F} {g : A → F} (h : LocalLimit f g)
    (hg : Continuous g) : TendstoLocallyUniformly f g atTop := by
  apply tendstoLocallyUniformly_iff_forall_tendsto.mpr
  intro x
  apply tendsto_uniformity_iff_dist_tendsto_zero.mpr
  have h₁ : Tendsto (fun a : ℕ × A => g a.2) (atTop ×ˢ 𝓝 x) (𝓝 (g x)) :=
    hg.continuousAt.tendsto.comp tendsto_snd
  simpa using h₁.dist (h x)

private lemma local_of_locally {f : ℕ → A → F} {g : A → F}
    (h : TendstoLocallyUniformly f g atTop) (hg : Continuous g) : LocalLimit f g := by
  intro x
  have h₁ : Tendsto (fun a : ℕ × A => g a.2) (atTop ×ˢ 𝓝 x) (𝓝 (g x)) :=
    hg.continuousAt.tendsto.comp tendsto_snd
  have h₂ := tendsto_uniformity_iff_dist_tendsto_zero.mp
    (tendstoLocallyUniformly_iff_forall_tendsto.mp h x)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (show Tendsto (fun a : ℕ × A => dist (g a.2) (f a.1 a.2) + dist (g a.2) (g x))
      (atTop ×ˢ 𝓝 x) (𝓝 0) from by simpa using h₂.add (tendsto_iff_dist_tendsto_zero.mp h₁))
  filter_upwards with a
  simpa only [dist_comm (f a.1 a.2) (g a.2)] using dist_triangle (f a.1 a.2) (g a.2) (g x)

private lemma limit_of_diff [ProperSpace A] [CompleteSpace F] {f : ℕ → A → F}
    (hf : ∀ n, Continuous (f n))
    (h : Vanishes (fun i => f i.1 - f i.2)) : ∃ g, Continuous g ∧ LocalLimit f g := by
  have hc (K : Set A) (hK : IsCompact K) : UniformCauchySeqOn f atTop K := by
    refine Metric.uniformCauchySeqOn_iff.mpr fun ε hε => ?_
    refine (eventually_atTop_prod_self' (p := fun i : ℕ × ℕ =>
      ∀ x ∈ K, dist (f i.1 x) (f i.2 x) < ε)).mp ?_
    refine on_compact (P := fun i : ℕ × ℕ => fun y => dist (f i.1 y) (f i.2 y) < ε) ?_ hK
    intro y
    simpa only [dist_eq_norm_sub, Pi.sub_apply] using
      (tendsto_zero_iff_norm_tendsto_zero.mp (h y)).eventually_lt_const hε
  choose g hg using fun x => cauchySeq_tendsto_of_complete
    ((hc {x} isCompact_singleton).cauchySeq (mem_singleton x))
  have hlim : TendstoLocallyUniformly f g atTop := by
    apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
    exact fun K hK => (hc K hK).tendstoUniformlyOn_of_tendsto fun x _ => hg x
  have cg := hlim.continuous (Eventually.of_forall hf).frequently
  exact ⟨g, cg, local_of_locally hlim cg⟩

private lemma Vanishes.eventually_bound [ProperSpace A] {f : ℕ × ℕ → A → F} (h : Vanishes f)
    {B : ℝ} (hB : 0 < B) (x : A) (r : ℝ) :
    ∀ᶠ i in atTop, ∀ y ∈ closedBall x r, ‖f i y‖ ≤ B := by
  exact on_compact (P := fun i y => ‖f i y‖ ≤ B)
    (fun y => (tendsto_zero_iff_norm_tendsto_zero.mp (h y)).eventually_le_const hB)
    (isCompact_closedBall x r)

end Convergence

variable {U : ℕ → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

private lemma local_selection (hu : ∀ n, ContDiff ℝ 1 (U n))
    (hb : ∀ z, ∀ᶠ n in atTop, U n z ∈ Icc 0 M)
    {C : ℝ} (hC : 0 < C) (hd : ∀ z, ∀ᶠ n in atTop, ∀ y ∈ closedBall z 1,
      ‖fderiv ℝ (U n) y‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (v : Z → ℝ), StrictMono φ ∧ Continuous v ∧ LocalLimit (U ∘ φ) v := by
  have eq : Equicontinuous U := by
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := eventually_atTop.mp (hd x)
    have small : ∀ᶠ y in 𝓝 x, ∀ i ∈ Iio n, dist (U i x) (U i y) < ε := by
      rw [eventually_all_finite (finite_Iio n)]
      intro i _
      exact ((continuous_const.dist (hu i).continuous).continuousAt (x := x)).eventually
        (gt_mem_nhds (by simpa))
    obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp small
    refine ⟨min r (min 1 (ε / C)), by positivity, ?_⟩
    intro y hy i
    obtain ⟨hyr, hy1, hyC⟩ := (show dist y x < r ∧ dist y x < 1 ∧ dist y x < ε / C by
      simpa only [lt_min_iff] using hy)
    rcases lt_or_ge i n with hi | hi
    · exact h (mem_ball.mpr hyr) i hi
    have hle := (convex_closedBall x (1 : ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (hu i).differentiable one_ne_zero z) (hn i hi)
      (mem_closedBall_self zero_le_one) (mem_closedBall.mpr hy1.le)
    rw [dist_comm, dist_eq_norm_sub]
    exact hle.trans_lt (by rw [mul_comm, ← dist_eq_norm_sub]; exact (lt_div_iff₀ hC).mp hyC)
  let f : ℕ → C(Z, ℝ) := fun n => ⟨U n, (hu n).continuous⟩
  let S := range f
  have hs : Equicontinuous (fun g : S => (g.1 : Z → ℝ)) := by
    choose i hi using fun g : S => g.property
    have he : U ∘ i = fun g : S => (g.1 : Z → ℝ) := by
      funext g
      change (f (i g) : Z → ℝ) = g.1
      rw [hi]
    rw [← he]
    exact eq.comp i
  let 𝔖 := {K : Set Z | IsCompact K}
  have cover : ⋃₀ 𝔖 = univ := eq_univ_iff_forall.mpr fun x =>
    mem_sUnion.mpr ⟨{x}, isCompact_singleton, rfl⟩
  have : T2Space (UniformOnFun Z ℝ 𝔖) := UniformOnFun.t2Space_of_covering cover
  have hS : IsCompact (closure S) := by
    refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (𝔖 := 𝔖)
      (F := fun f : C(Z, ℝ) => (f : Z → ℝ)) (fun K h => h)
      ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
      (fun K _ => hs.equicontinuousOn K) ?_
    intro K _ x _
    obtain ⟨n, hn⟩ := eventually_atTop.mp (hb x)
    refine ⟨Icc 0 M ∪ (fun i => U i x) '' Iio n,
      isCompact_Icc.union ((finite_Iio n).image _).isCompact, ?_⟩
    rintro _ ⟨i, rfl⟩
    rcases lt_or_ge i n with hi | hi
    · exact Or.inr ⟨i, hi, rfl⟩
    · exact Or.inl (hn i hi)
  obtain ⟨v, _, φ, hm, hlim⟩ := hS.tendsto_subseq (x := f) (fun i => subset_closure ⟨i, rfl⟩)
  exact ⟨φ, v, hm, v.continuous, local_of_locally
    (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hlim) v.continuous⟩

private lemma spatial_limit (hp : 1 < p) (hu : ∀ n, Solution p (U n))
    (hv : LocalLimit U v) :
    ∃ g : Z → X →L[ℝ] ℝ, Continuous g ∧ LocalLimit (fun n => spatial (U n)) g := by
  have cg (n : ℕ) : Continuous (spatial (U n)) := by
    have eq : spatial (U n) = fun z => (fderiv ℝ (U n) z).comp
        (ContinuousLinearMap.inl ℝ X ℝ) := by
      funext z
      exact (((hu n).smooth.differentiable one_ne_zero z).hasFDerivAt.comp z.1
        (hasFDerivAt_prodMk_left z.1 z.2)).fderiv
    rw [eq]
    exact ((hu n).smooth.continuous_fderiv one_ne_zero).clm_comp continuous_const
  have hs : LocalLimit (fun n => heatOp (U n)) (fun z => v z ^ p) := by
    intro z
    simp only [(hu _).equation]
    exact (hv z).rpow_const (Or.inr (by linarith))
  apply limit_of_diff cg
  intro z
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let B := ε / (2 * N + 4 : ℝ) / 2
  have hB : 0 < B := by unfold B; positivity
  have hsmall : (2 * N + 4 : ℝ) * B < ε := by
    unfold B
    field_simp
    linarith
  have h := (hv.diff.eventually_bound hB z 2).and (hs.diff.eventually_bound hB z 2)
  have hz : ∀ᶠ y in 𝓝 z, y ∈ closedBall z 1 := closedBall_mem_nhds z zero_lt_one
  filter_upwards [h.prod_mk hz] with a ha
  obtain ⟨⟨h₁, h₂⟩, ha⟩ := ha
  have hi : closedBall a.2 1 ⊆ closedBall z 2 := closedBall_subset_closedBall'
    (by linarith [mem_closedBall.mp ha])
  have hr := (hu a.1.1).regular
  have hr' := (hu a.1.2).regular
  rw [dist_zero_right, Pi.sub_apply, ← hr.space_sub hr']
  apply lt_of_le_of_lt _ hsmall
  apply spatial_bound (hr.sub hr') hB
  intro y hy
  rw [hr.heat_sub hr']
  exact ⟨h₁ y (hi hy), h₂ y (hi hy)⟩

private lemma second_limit (hp : 1 < p) (hu : ∀ n, Solution p (U n))
    (hv : LocalLimit U v) {g : Z → X →L[ℝ] ℝ} (hg : LocalLimit (fun n => spatial (U n)) g) :
    ∃ H : Z → X →L[ℝ] X →L[ℝ] ℝ, Continuous H ∧
      LocalLimit (fun n => spatial (spatial (U n))) H := by
  have hs : LocalLimit (fun n => spatial (heatOp (U n)))
      (fun z => (p * v z ^ (p - 1)) • g z) := by
    intro z
    have eq (n : ℕ) (x : Z) : spatial (heatOp (U n)) x =
        (p * U n x ^ (p - 1)) • spatial (U n) x := ((hu n).source hp x).fderiv
    simp only [eq]
    exact (tendsto_const_nhds.mul ((hv z).rpow_const (Or.inr (sub_nonneg.mpr hp.le)))).smul (hg z)
  apply limit_of_diff (fun n => (hu n).hessian)
  intro z
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let B := ε / (2 * N + 4 : ℝ) / 2
  have hB : 0 < B := by unfold B; positivity
  have hsmall : (2 * N + 4 : ℝ) * B < ε := by
    unfold B
    field_simp
    linarith
  have h := (hg.diff.eventually_bound hB z 3).and (hs.diff.eventually_bound hB z 3)
  have hz : ∀ᶠ y in 𝓝 z, y ∈ closedBall z 1 := closedBall_mem_nhds z zero_lt_one
  filter_upwards [h.prod_mk hz] with a ha
  obtain ⟨⟨h₁, h₂⟩, ha⟩ := ha
  have hi : closedBall a.2 2 ⊆ closedBall z 3 := closedBall_subset_closedBall'
    (by linarith [mem_closedBall.mp ha])
  have hr := (hu a.1.1).regular
  have hr' := (hu a.1.2).regular
  rw [dist_zero_right, Pi.sub_apply, ← hessian_sub hr hr']
  apply lt_of_le_of_lt _ hsmall
  apply second_spatial_bound (hr.sub hr') hB
  · intro t x
    simp only [hr.heat_sub hr']
    exact ((hu a.1.1).source hp (x, t)).differentiableAt.sub
      ((hu a.1.2).source hp (x, t)).differentiableAt
  intro y hy
  have hsource : heatOp (U a.1.1 - U a.1.2) = heatOp (U a.1.1) - heatOp (U a.1.2) :=
    funext (hr.heat_sub hr')
  have hc : spatial (heatOp (U a.1.1) - heatOp (U a.1.2)) y =
      spatial (heatOp (U a.1.1)) y - spatial (heatOp (U a.1.2)) y :=
    (((hu a.1.1).source hp y).differentiableAt.hasFDerivAt.sub
      ((hu a.1.2).source hp y).differentiableAt.hasFDerivAt).fderiv
  rw [hr.space_sub hr', hsource, hc]
  exact ⟨h₁ y (hi hy), h₂ y (hi hy)⟩

private lemma joint_limit (hp : 1 < p) (hu : ∀ n, Solution p (U n))
    (hv : LocalLimit U v) {g : Z → X →L[ℝ] ℝ} (hg : LocalLimit (fun n => spatial (U n)) g)
    {H : Z → X →L[ℝ] X →L[ℝ] ℝ} (hH : LocalLimit (fun n => spatial (spatial (U n))) H) :
    ∃ L : Z → Z →L[ℝ] ℝ, Continuous L ∧ LocalLimit (fun n => fderiv ℝ (U n)) L := by
  have hs : LocalLimit (fun n => heatOp (U n)) (fun z => v z ^ p) := by
    intro z
    have hlim := (hv z).rpow_const (p := p) (Or.inr (by linarith))
    exact hlim.congr' (Eventually.of_forall fun a => ((hu a.1).equation a.2).symm)
  apply limit_of_diff (fun n => (hu n).smooth.continuous_fderiv one_ne_zero)
  intro z
  have h₁ := tendsto_zero_iff_norm_tendsto_zero.mp (hg.diff z)
  have h₂ := tendsto_zero_iff_norm_tendsto_zero.mp (hs.diff z)
  have h₃ := tendsto_zero_iff_norm_tendsto_zero.mp (hH.diff z)
  have hlim := (h₁.add h₂).add ((tendsto_const_nhds (x := (N : ℝ))).mul h₃)
  rw [zero_add, mul_zero, add_zero] at hlim
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun a => norm_nonneg _) (fun a => ?_) hlim
  have hr := (hu a.1.1).regular
  have hr' := (hu a.1.2).regular
  have h := joint_norm ((hu a.1.1).smooth.sub (hu a.1.2).smooth) a.2
  change ‖fderiv ℝ (U a.1.1 - U a.1.2) a.2‖ ≤ ‖spatial (U a.1.1 - U a.1.2) a.2‖ +
    ‖heatOp (U a.1.1 - U a.1.2) a.2‖ + N * ‖spatial (spatial (U a.1.1 - U a.1.2)) a.2‖ at h
  rw [hr.space_sub hr', hr.heat_sub hr', hessian_sub hr hr',
    (((hu a.1.1).smooth.differentiable one_ne_zero a.2).hasFDerivAt.sub
      ((hu a.1.2).smooth.differentiable one_ne_zero a.2).hasFDerivAt).fderiv] at h
  exact h

private lemma solution_limit (hp : 1 < p) (hu : ∀ n, Solution p (U n))
    (hv : LocalLimit U v) : Solution p v := by
  obtain ⟨g, cg, hg⟩ := spatial_limit hp hu hv
  obtain ⟨H, cH, hH⟩ := second_limit hp hu hv hg
  obtain ⟨L, cL, hL⟩ := joint_limit hp hu hv hg hH
  have pt {F : Type} [NormedAddCommGroup F] {f : ℕ → Z → F} {g : Z → F}
      (h : LocalLimit f g) (x : Z) : Tendsto (fun n => f n x) atTop (𝓝 (g x)) :=
    (h x).comp (tendsto_id.prodMk tendsto_const_nhds)
  have hd (x : Z) : HasFDerivAt v (L x) x := by
    refine hasFDerivAt_of_tendstoLocallyUniformlyOn (f := U) isOpen_univ
      (hL.locally cL).tendstoLocallyUniformlyOn ?_ (fun y _ => pt hv y) (mem_univ x)
    exact fun n y _ => ((hu n).smooth.differentiable one_ne_zero y).hasFDerivAt
  have h₁ : ContDiff ℝ 1 v := contDiff_one_iff_hasFDerivAt.mpr ⟨L, cL, hd⟩
  have hdx (t : ℝ) (x : X) : HasFDerivAt (fun y => v (y, t)) (g (x, t)) x := by
    refine hasFDerivAt_of_tendstoLocallyUniformlyOn (f := fun n y => U n (y, t))
      isOpen_univ ((hg.locally cg).comp (fun y => (y, t))
        (by fun_prop)).tendstoLocallyUniformlyOn ?_ (fun y _ => pt hv (y, t)) (mem_univ x)
    exact fun n y _ => ((hu n).twice t |>.differentiable (by norm_num) y).hasFDerivAt
  have hxx (t : ℝ) (x : X) : HasFDerivAt (fun y => g (y, t)) (H (x, t)) x := by
    refine hasFDerivAt_of_tendstoLocallyUniformlyOn (f := fun n y => spatial (U n) (y, t))
      isOpen_univ ((hH.locally cH).comp (fun y => (y, t))
        (by fun_prop)).tendstoLocallyUniformlyOn ?_ (fun y _ => pt hg (y, t)) (mem_univ x)
    exact fun n y _ => ((((hu n).twice t).fderiv_right (m := 1) (by norm_num)).differentiable
      one_ne_zero y).hasFDerivAt
  have hreg (t : ℝ) : ContDiff ℝ 2 (fun y => v (y, t)) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_fderiv]
    refine ⟨fun y => (hdx t y).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (fun y => v (y, t)) = fun y => g (y, t) from
      funext fun y => (hdx t y).fderiv]
    exact contDiff_one_iff_hasFDerivAt.mpr
      ⟨_, cH.comp (continuous_id.prodMk continuous_const), hxx t⟩
  have hHeq : spatial (spatial v) = H := by
    rw [show spatial v = g from funext fun z => (hdx z.2 z.1).fderiv]
    exact funext fun z => (hxx z.2 z.1).fderiv
  refine ⟨h₁, hreg, by rwa [hHeq], ?_, ?_⟩
  · intro z
    exact ge_of_tendsto (pt hv z) (Eventually.of_forall fun i => (hu i).nonneg z)
  intro z
  have hlim : Tendsto (fun i => heatOp (U i) z) atTop (𝓝 (v z ^ p)) := by
    exact ((pt hv z).rpow_const (Or.inr (by linarith : 0 ≤ p))).congr'
      (Eventually.of_forall fun i => ((hu i).equation _).symm)
  refine tendsto_nhds_unique ?_ hlim
  simp only [joint_formula h₁, joint_formula (hu _).smooth, hHeq, (hd z).fderiv]
  apply Tendsto.sub
  · have c : Continuous (fun f : Z →L[ℝ] ℝ => f (0, 1)) := by fun_prop
    exact c.continuousAt.tendsto.comp (pt hL z)
  · apply tendsto_finsetSum
    intro i _
    let e := EuclideanSpace.basisFun (Fin N) ℝ i
    have c : Continuous (fun f : X →L[ℝ] X →L[ℝ] ℝ => f e e) := by fun_prop
    exact c.continuousAt.tendsto.comp (pt hH z)

/-- For `p > 1`, a sequence of nonnegative entire solutions eventually bounded by `M`
locally near every point has a locally convergent subsequence. Its limit is a solution
bounded above by `M`. -/
public theorem solution_compact (hp : 1 < p) (hu : ∀ n, Solution p (U n))
    (hb : ∀ z : Z, ∀ᶠ a in (atTop : Filter ℕ) ×ˢ 𝓝 z, U a.1 a.2 ≤ M) :
    ∃ (φ : ℕ → ℕ) (v : Z → ℝ), StrictMono φ ∧ Solution p v ∧ (∀ z, v z ≤ M) ∧
      ∀ z, Tendsto (fun a : ℕ × Z => U (φ a.1) a.2) (atTop ×ˢ 𝓝 z) (𝓝 (v z)) := by
  obtain ⟨C, hC, hlocal⟩ := local_bounds hp N M
  have hpt (z : Z) : ∀ᶠ n in atTop, U n z ∈ Icc 0 M := by
    filter_upwards [on_compact (P := fun n x => U n x ≤ M) hb
      (isCompact_singleton (x := z))] with n hn
    exact ⟨(hu n).nonneg z, hn _ rfl⟩
  have hd (z : Z) : ∀ᶠ n in atTop, ∀ y ∈ closedBall z 1, ‖fderiv ℝ (U n) y‖ ≤ C := by
    filter_upwards [on_compact (P := fun n x => U n x ≤ M) hb
      (isCompact_closedBall z 4)] with n hn
    intro y hy
    exact (hlocal _ (hu n) y fun x hx => hn _ (closedBall_subset_closedBall'
      (by linarith [mem_closedBall.mp hy] : 3 + dist y z ≤ 4) hx)).1
  obtain ⟨φ, v, hm, _, hv⟩ := local_selection (fun n => (hu n).smooth) hpt hC hd
  refine ⟨φ, v, hm, solution_limit hp (fun i => hu (φ i)) hv, ?_, hv⟩
  intro z
  apply le_of_tendsto (hv z)
  exact ((hm.tendsto_atTop.comp tendsto_fst).prodMk tendsto_snd).eventually (hb z)

end MathlibExt.Analysis.PDE.EntireHeatThreshold
