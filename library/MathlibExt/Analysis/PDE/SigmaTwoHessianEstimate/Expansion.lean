/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.SigmaTwoHessianEstimate.TouchingMeasure
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Quadratic approximation of limits of solutions

A sequence of solutions of the sigma-2 equation with a common $C^1$ bound has a subsequence which
converges uniformly on the closed ball of radius $1/2$ (`exists_subseq`). Let $v$ be the limit of
such a subsequence, and let $S$ be the set of points of the closed ball of radius $1/4$ at which
infinitely many of its terms are touched by paraboloids of a fixed opening from both sides. At each
point of $S$ the graph of $v$ lies between two paraboloids with a common tangent plane
(`limitTouch_slope`). If $x_0 \in S$ is a density point of $S$ at which the slope of this plane is
differentiable along $S$, then for every $\varepsilon > 0$ there is a radius $0 < r \le 1/8$ such
that $v$ is within $\varepsilon r^2$ of a quadratic polynomial, which does not depend on
$\varepsilon$, on the closed ball of radius $r$ about $x_0$ (`second_order`).
-/

@[expose] public section

open Set Metric Filter ContDiff MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal

namespace MathlibExt.Analysis.PDE.SigmaTwo.Internal

local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)

local notation "𝔹" => ball (0 : ℝ⁴) 1

/-! ### Uniform convergence of a subsequence -/

private lemma IsSolution.lipschitz {u : ℝ⁴ → ℝ} {Λ : ℝ} (h : IsSolution u Λ) {x y : ℝ⁴}
    (hx : x ∈ 𝔹) (hy : y ∈ 𝔹) : |u x - u y| ≤ Λ * ‖x - y‖ :=
  (convex_ball (0 : ℝ⁴) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun _ hz => (h.smooth.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp))
    h.grad_le hy hx

/-- Solutions with a common bound `Λ` have a subsequence converging uniformly for `‖x‖ ≤ 1 / 2`. -/
lemma exists_subseq {Λ : ℝ} (hΛ : 0 < Λ) {U : ℕ → ℝ⁴ → ℝ} (hU : ∀ n, IsSolution (U n) Λ) :
    ∃ (φ : ℕ → ℕ) (v : ℝ⁴ → ℝ), StrictMono φ ∧ ∀ ε > 0, ∀ᶠ k in atTop,
      ∀ x ∈ closedBall (0 : ℝ⁴) (1 / 2), |U (φ k) x - v x| ≤ ε := by
  classical
  let X := closedBall (0 : ℝ⁴) (1 / 2)
  have : CompactSpace X := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hsub : X ⊆ 𝔹 := closedBall_subset_ball (by norm_num)
  have hc : ∀ n, Continuous (fun x : X => U n x) := fun n =>
    ((hU n).smooth.continuousOn.mono hsub).domRestrict
  let F : ℕ → BoundedContinuousFunction X ℝ := fun n =>
    BoundedContinuousFunction.mkOfCompact ⟨fun x : X => U n x, hc n⟩
  have hF : ∀ n (x : X), F n x = U n x := fun n x => rfl
  have hcomp : IsCompact (closure (range F)) := by
    refine BoundedContinuousFunction.arzela_ascoli (closedBall (0 : ℝ) Λ)
      (isCompact_closedBall _ _) _ ?_ ?_
    · rintro f x ⟨n, rfl⟩
      rw [mem_closedBall_zero_iff, hF]
      exact (hU n).abs_le x (hsub x.2)
    · refine (LipschitzWith.uniformEquicontinuous _ (Real.toNNReal Λ) ?_).equicontinuous
      rintro ⟨f, n, rfl⟩
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [Real.coe_toNNReal _ hΛ.le, Real.dist_eq, Subtype.dist_eq, dist_eq_norm]
      exact (hU n).lipschitz (hsub x.2) (hsub y.2)
  obtain ⟨f, -, φ, hφ, hlim⟩ := hcomp.tendsto_subseq (x := F)
    fun n => subset_closure (mem_range_self n)
  refine ⟨φ, fun x => if h : x ∈ X then f ⟨x, h⟩ else 0, hφ, fun ε hε => ?_⟩
  filter_upwards [(Metric.tendsto_nhds.mp hlim) ε hε] with k hk x hx
  have h1 : x ∈ X := hx
  simp only [h1, dite_true]
  have h2 := (BoundedContinuousFunction.dist_coe_le_dist (f := F (φ k)) (g := f) ⟨x, h1⟩).trans
    hk.le
  rwa [Real.dist_eq] at h2

/-! ### The limit of the touching sets -/

/-- The points which belong to `touchBoth (U k) K` for infinitely many `k`. -/
def limitTouch (U : ℕ → ℝ⁴ → ℝ) (K : ℝ) : Set ℝ⁴ := ⋂ n : ℕ, ⋃ k ≥ n, touchBoth (U k) K

/-- For solutions `U n` with a common bound `Λ`, the set `limitTouch U K` is measurable. -/
lemma measurableSet_limitTouch {Λ : ℝ} {U : ℕ → ℝ⁴ → ℝ} (hU : ∀ n, IsSolution (U n) Λ) (K : ℝ) :
    MeasurableSet (limitTouch U K) :=
  MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
    (isClosed_touchBoth (hU k).smooth K).measurableSet

/-- For solutions `U n` with a common bound `Λ`, if every `touchBoth (U n) K` has measure at least
`c`, so has `limitTouch U K`. -/
lemma measure_limitTouch {Λ : ℝ} {U : ℕ → ℝ⁴ → ℝ} (hU : ∀ n, IsSolution (U n) Λ) {K c : ℝ}
    (hc : ∀ n, ENNReal.ofReal c ≤ volume (touchBoth (U n) K)) :
    ENNReal.ofReal c ≤ volume (limitTouch U K) := by
  set s : ℕ → Set ℝ⁴ := fun n => ⋃ k ≥ n, touchBoth (U k) K with hs
  have hsub : ∀ n, s n ⊆ closedBall 0 (1 / 4) := fun n =>
    iUnion₂_subset fun k _ => inter_subset_left.trans touchAbove_subset
  have hmeas : ∀ n, MeasurableSet (s n) := fun n =>
    MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
      (isClosed_touchBoth (hU k).smooth K).measurableSet
  have hanti : Antitone s := fun m n hmn =>
    iUnion₂_subset fun k hk => subset_iUnion₂_of_subset k (hmn.trans hk) subset_rfl
  have h1 : Tendsto (volume ∘ s) atTop (𝓝 (volume (⋂ n, s n))) :=
    tendsto_measure_iInter_atTop (fun n => (hmeas n).nullMeasurableSet) hanti
      ⟨0, ((measure_mono (hsub 0)).trans_lt measure_closedBall_lt_top).ne⟩
  refine ge_of_tendsto' h1 fun n => (hc n).trans (measure_mono ?_)
  exact subset_iUnion₂_of_subset n le_rfl subset_rfl

/-- The set `limitTouch U K` lies in the closed ball of radius `1 / 4` about the origin. -/
lemma limitTouch_subset {U : ℕ → ℝ⁴ → ℝ} {K : ℝ} : limitTouch U K ⊆ closedBall 0 (1 / 4) :=
  fun x hx => by
    have h1 := mem_iInter.mp hx 0
    simp only [mem_iUnion] at h1
    obtain ⟨k, _, hk⟩ := h1
    exact hk.1.1

/-- Let solutions `U k` with a common bound `Λ` converge pointwise to `v` on `closedBall 0 (1 / 2)`.
At `x ∈ limitTouch U K`, `v` is affine up to `K / 2 * ‖z - x‖ ^ 2` for `z` in this ball. -/
lemma limitTouch_slope {Λ : ℝ} {U : ℕ → ℝ⁴ → ℝ} (hU : ∀ n, IsSolution (U n) Λ) {K : ℝ}
    {v : ℝ⁴ → ℝ}
    (hv : ∀ z ∈ closedBall (0 : ℝ⁴) (1 / 2), Tendsto (fun k => U k z) atTop (𝓝 (v z)))
    {x : ℝ⁴} (hx : x ∈ limitTouch U K) :
    ∃ p : ℝ⁴ →L[ℝ] ℝ, ∀ z ∈ closedBall (0 : ℝ⁴) (1 / 2),
      |v z - v x - p (z - x)| ≤ K / 2 * ‖z - x‖ ^ 2 := by
  have hxq := limitTouch_subset hx
  have hxh : x ∈ closedBall (0 : ℝ⁴) (1 / 2) := closedBall_subset_closedBall (by norm_num) hxq
  have h1 : ∃ᶠ k in atTop, x ∈ touchBoth (U k) K := by
    rw [frequently_atTop]
    intro n
    have h2 := mem_iInter.mp hx n
    simp only [mem_iUnion] at h2
    obtain ⟨k, hk, hk'⟩ := h2
    exact ⟨k, hk, hk'⟩
  obtain ⟨ψ, hψ, hψg⟩ := extraction_of_frequently_atTop h1
  have h3 : ∀ j, fderiv ℝ (U (ψ j)) x ∈ closedBall (0 : ℝ⁴ →L[ℝ] ℝ) Λ := fun j => by
    rw [mem_closedBall_zero_iff]
    exact (hU _).grad_le x (closedBall_subset_ball (by norm_num) hxq)
  have : ProperSpace (ℝ⁴ →L[ℝ] ℝ) := FiniteDimensional.proper_real _
  obtain ⟨p, -, χ, hχ, hp⟩ := (isCompact_closedBall (0 : ℝ⁴ →L[ℝ] ℝ) Λ).tendsto_subseq h3
  refine ⟨p, fun z hz => ?_⟩
  have h4 : Tendsto (fun j => U (ψ (χ j)) z) atTop (𝓝 (v z)) :=
    (hv z hz).comp (hψ.tendsto_atTop.comp hχ.tendsto_atTop)
  have h5 : Tendsto (fun j => U (ψ (χ j)) x) atTop (𝓝 (v x)) :=
    (hv x hxh).comp (hψ.tendsto_atTop.comp hχ.tendsto_atTop)
  have h6 : Tendsto (fun j => fderiv ℝ (U (ψ (χ j))) x (z - x)) atTop (𝓝 (p (z - x))) :=
    ((ContinuousLinearMap.apply ℝ ℝ (z - x)).continuous.tendsto p).comp hp
  exact le_of_tendsto' ((h4.sub h5).sub h6).abs fun j => touchBoth_bound (hψg _) hz

/-- Let `S ⊆ closedBall 0 (1 / 4)`. If `v z` is `κ * ‖z - x‖ ^ 2`-close to `v x + P x (z - x)` for
`x ∈ S` and `‖z‖ ≤ 1 / 2`, the slopes `P x` are Lipschitz in `x ∈ S` with the constant `7 * κ`. -/
lemma slope_lipschitz {S : Set ℝ⁴} (hS : S ⊆ closedBall 0 (1 / 4)) {v : ℝ⁴ → ℝ} {κ : ℝ}
    {P : ℝ⁴ → ℝ⁴ →L[ℝ] ℝ} (hP : ∀ x ∈ S, ∀ z ∈ closedBall (0 : ℝ⁴) (1 / 2),
      |v z - v x - P x (z - x)| ≤ κ * ‖z - x‖ ^ 2) {x y : ℝ⁴} (hx : x ∈ S) (hy : y ∈ S) :
    ‖P x - P y‖ ≤ 7 * κ * ‖x - y‖ := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hδ : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hx4 := mem_closedBall_zero_iff.mp (hS hx)
  have hy4 := mem_closedBall_zero_iff.mp (hS hy)
  have hyh : y ∈ closedBall (0 : ℝ⁴) (1 / 2) := by rw [mem_closedBall_zero_iff]; linarith
  have hδ2 : ‖x - y‖ ≤ 1 / 2 := (norm_sub_le x y).trans (by linarith)
  have hκ : 0 ≤ κ := by
    have h1 := (abs_nonneg _).trans (hP x hx y hyh)
    have h2 : 0 < ‖y - x‖ ^ 2 := by rw [norm_sub_rev]; positivity
    exact nonneg_of_mul_nonneg_left h1 h2
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr hw
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ‖x - y‖ / (2 * ‖w‖) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have htw : t * ‖w‖ = ‖x - y‖ / 2 := by rw [ht]; field_simp
  have hnorm : ‖t • w‖ = ‖x - y‖ / 2 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0, htw]
  have hz : y + t • w ∈ closedBall (0 : ℝ⁴) (1 / 2) := by
    rw [mem_closedBall_zero_iff]
    refine (norm_add_le _ _).trans ?_
    rw [hnorm]
    linarith
  have h1 := hP y hy _ hz
  have h2 := hP x hx _ hz
  have h3 := hP x hx y hyh
  have e1 : y + t • w - y = t • w := by abel
  have e2 : y + t • w - x = t • w + (y - x) := by abel
  rw [e1, hnorm] at h1
  have h4 : ‖y + t • w - x‖ ≤ 3 * ‖x - y‖ / 2 := by
    rw [e2]
    refine (norm_add_le _ _).trans ?_
    rw [hnorm, norm_sub_rev y x]
    linarith
  have h5 : |v (y + t • w) - v x - P x (t • w + (y - x))| ≤ κ * (3 * ‖x - y‖ / 2) ^ 2 := by
    rw [← e2]
    refine h2.trans ?_
    gcongr
  rw [norm_sub_rev y x] at h3
  rw [map_smul, smul_eq_mul] at h1
  rw [map_add, map_smul, smul_eq_mul] at h5
  have h6 : |t * (P x - P y) w| ≤ 7 / 2 * κ * ‖x - y‖ ^ 2 := by
    rw [sub_apply]
    rw [abs_le] at h1 h3 h5 ⊢
    constructor <;> nlinarith [h1.1, h1.2, h3.1, h3.2, h5.1, h5.2]
  rw [abs_mul, abs_of_pos ht0] at h6
  rw [Real.norm_eq_abs]
  have h7 : ‖x - y‖ * (|(P x - P y) w|) ≤ ‖x - y‖ * (7 * κ * ‖x - y‖ * ‖w‖) := by
    calc ‖x - y‖ * (|(P x - P y) w|) = 2 * ‖w‖ * (t * |(P x - P y) w|) := by
          have : ‖x - y‖ = 2 * (t * ‖w‖) := by rw [htw]; ring
          rw [this]
          ring
      _ ≤ 2 * ‖w‖ * (7 / 2 * κ * ‖x - y‖ ^ 2) := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left h7 hδ

/-! ### Quadratic approximation at a density point -/

-- Near a density point, the set is dense at every fixed relative scale.
private lemma density_net {S : Set ℝ⁴} {x₀ : ℝ⁴}
    (hd : Tendsto (fun r => volume (S ∩ closedBall x₀ r) / volume (closedBall x₀ r)) (𝓝[>] 0)
      (𝓝 1)) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ R₀ > 0, ∀ R, 0 < R → R < R₀ → ∀ z ∈ closedBall x₀ R, ∃ x ∈ S, ‖x - z‖ ≤ θ * R := by
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (θ / 2) ^ 4 := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hκ1 : κ < 1 := by
    rw [hκ]
    exact pow_lt_one₀ (by positivity) (by linarith) (by norm_num)
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (1 - κ) < volume (S ∩ closedBall x₀ r) / volume (closedBall x₀ r) := by
    refine hd.eventually (lt_mem_nhds ?_)
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by linarith)
  obtain ⟨r₀, hr₀, hr⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h1
  refine ⟨r₀ / 2, by simpa using hr₀, fun R hR hR2 z hz => ?_⟩
  by_contra hcon
  push Not at hcon
  have h2 := hr (show 2 * R ∈ Ioo 0 r₀ from ⟨by positivity, by linarith⟩)
  have hz' : ‖z - x₀‖ ≤ R := by rwa [mem_closedBall, dist_eq_norm] at hz
  have hsub : closedBall z (θ * R) ⊆ closedBall x₀ (2 * R) := by
    refine closedBall_subset_closedBall' ?_
    rw [dist_eq_norm]
    nlinarith
  have hdisj : S ∩ closedBall x₀ (2 * R) ⊆ closedBall x₀ (2 * R) \ closedBall z (θ * R) := by
    rintro x ⟨hxS, hx⟩
    refine ⟨hx, fun hx' => ?_⟩
    have h3 := hcon x hxS
    rw [mem_closedBall, dist_eq_norm] at hx'
    linarith
  have hvol : volume (closedBall z (θ * R))
      = ENNReal.ofReal κ * volume (closedBall x₀ (2 * R)) := by
    rw [Measure.addHaar_closedBall _ _ (by positivity), Measure.addHaar_closedBall _ _
      (by positivity), finrank_euclideanSpace_fin, ← mul_assoc, ← ENNReal.ofReal_mul hκ0.le]
    congr 2
    rw [hκ]
    ring
  have hfin : volume (closedBall x₀ (2 * R)) ≠ ⊤ := measure_closedBall_lt_top.ne
  have h4 : volume (S ∩ closedBall x₀ (2 * R))
      ≤ ENNReal.ofReal (1 - κ) * volume (closedBall x₀ (2 * R)) := by
    refine (measure_mono hdisj).trans ?_
    rw [measure_sdiff hsub isClosed_closedBall.measurableSet.nullMeasurableSet
      measure_closedBall_lt_top.ne, hvol, ENNReal.ofReal_sub _ hκ0.le, ENNReal.ofReal_one,
      ENNReal.sub_mul (fun _ _ => hfin), one_mul]
  have h5 : volume (S ∩ closedBall x₀ (2 * R)) / volume (closedBall x₀ (2 * R))
      ≤ ENNReal.ofReal (1 - κ) := ENNReal.div_le_of_le_mul h4
  exact absurd h2 (not_lt.mpr h5)

/-- On a measurable non-null `S`, a Lipschitz `P` is differentiable along `S` at a density point. -/
lemma exists_density_point {S : Set ℝ⁴} (hm : MeasurableSet S) (hpos : volume S ≠ 0)
    {P : ℝ⁴ → ℝ⁴ →L[ℝ] ℝ} {C : NNReal} (hP : LipschitzOnWith C P S) :
    ∃ x ∈ S, DifferentiableWithinAt ℝ P S x ∧
      Tendsto (fun r => volume (S ∩ closedBall x r) / volume (closedBall x r)) (𝓝[>] 0)
        (𝓝 1) := by
  have h1 : (ae (volume.restrict S)).NeBot := ae_restrict_neBot.mpr hpos
  have h2 := hP.ae_differentiableWithinAt (μ := (volume : Measure ℝ⁴)) hm
  have h3 := Besicovitch.ae_tendsto_measure_inter_div (volume : Measure ℝ⁴) S
  obtain ⟨x, h4, h5, h6⟩ := ((ae_restrict_mem hm).and (h2.and h3)).exists
  exact ⟨x, h4, h5, h6⟩

-- Quadratic approximation at a density point `x₀` of `S` where the slopes `P` are differentiable
-- along `S`: for every `ε > 0`, the error is at most `ε r ^ 2` on the closed ball about `x₀` of one
-- radius `r ≤ 1 / 8`.
/-- For `ε > 0` and slopes `P` of `v` on `S` (`hS`, `hP`) with derivative `A` along `S` at a density
point `x₀ ∈ S`, `v` is `ε * r ^ 2`-close to a quadratic for `‖z - x₀‖ ≤ r`, some `0 < r ≤ 1 / 8`. -/
lemma second_order {S : Set ℝ⁴} (hS : S ⊆ closedBall 0 (1 / 4)) {v : ℝ⁴ → ℝ} {κ : ℝ} (hκ : 0 ≤ κ)
    {P : ℝ⁴ → ℝ⁴ →L[ℝ] ℝ} (hP : ∀ x ∈ S, ∀ z ∈ closedBall (0 : ℝ⁴) (1 / 2),
      |v z - v x - P x (z - x)| ≤ κ * ‖z - x‖ ^ 2) {x₀ : ℝ⁴} (hx₀ : x₀ ∈ S)
    {A : ℝ⁴ →L[ℝ] ℝ⁴ →L[ℝ] ℝ} (hA : HasFDerivWithinAt P A S x₀)
    (hd : Tendsto (fun r => volume (S ∩ closedBall x₀ r) / volume (closedBall x₀ r)) (𝓝[>] 0)
      (𝓝 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r, 0 < r ∧ r ≤ 1 / 8 ∧ ∀ z ∈ closedBall x₀ r,
      |v z - (v x₀ + P x₀ (z - x₀) + A (z - x₀) (z - x₀) / 2)| ≤ ε * r ^ 2 := by
  -- the number of steps
  obtain ⟨m, hm⟩ := exists_nat_gt ((10 * κ + 3 * ‖A‖) / ε)
  have hm0 : 0 < (m : ℝ) := lt_of_le_of_lt (by positivity) hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by
    rintro rfl
    simp at hm0)
  rw [div_lt_iff₀ hε] at hm
  -- the scale
  obtain ⟨R₀, hR₀, hnet⟩ := density_net hd (θ := 1 / m) (by positivity)
    (by rw [div_le_one hm0]; exact hm1)
  have h1 : ∀ᶠ x in 𝓝[S] x₀, ‖P x - P x₀ - A (x - x₀)‖ ≤ ε / 4 * ‖x - x₀‖ :=
    hA.isLittleO.def (by positivity)
  obtain ⟨R₁, hR₁, hR₁'⟩ := Metric.mem_nhdsWithin_iff.mp h1
  obtain ⟨r, hr0, hrR₀, hrR₁, hr8⟩ : ∃ r : ℝ, 0 < r ∧ r < R₀ ∧ 2 * r < R₁ ∧ r ≤ 1 / 8 := by
    refine ⟨min (R₀ / 2) (min (R₁ / 4) (1 / 8)), by positivity, ?_, ?_, ?_⟩
    · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    · have := (min_le_right (R₀ / 2) (min (R₁ / 4) (1 / 8))).trans (min_le_left _ _)
      linarith
    · exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r, hr0, hr8, fun z hz => ?_⟩
  have hx₀4 := mem_closedBall_zero_iff.mp (hS hx₀)
  obtain ⟨w, hw⟩ : ∃ w, w = z - x₀ := ⟨_, rfl⟩
  have hwr : ‖w‖ ≤ r := by rw [hw]; rwa [mem_closedBall, dist_eq_norm] at hz
  -- the function along the segment
  set k : ℕ → ℝ := fun j => v (x₀ + ((j : ℝ) / m) • w) - v x₀ - (j : ℝ) / m * P x₀ w
    - ((j : ℝ) / m) ^ 2 * (A w w / 2) with hk
  have hstep : ∀ j ∈ Finset.range m, |k (j + 1) - k j| ≤
      r ^ 2 / m * (5 * κ / m + ε / 2 + 3 / 2 * ‖A‖ / m) := by
    intro j hj
    have hjm : (j : ℝ) + 1 ≤ m := by exact_mod_cast Finset.mem_range.mp hj
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (j : ℝ) / m := ⟨_, rfl⟩
    have hs0 : 0 ≤ s := by rw [hs]; positivity
    have hs1 : s + 1 / m ≤ 1 := by
      rw [hs, ← add_div, div_le_one hm0]; exact hjm
    have hm' : 0 < 1 / (m : ℝ) := by positivity
    have hs' : ((j + 1 : ℕ) : ℝ) / m = s + 1 / m := by rw [hs]; push_cast; ring
    have hzj : x₀ + s • w ∈ closedBall x₀ r := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hs0]
      calc s * ‖w‖ ≤ 1 * r := by gcongr; linarith
        _ = r := one_mul r
    obtain ⟨x, hxS, hxz⟩ := hnet r hr0 hrR₀ _ hzj
    obtain ⟨q, hq⟩ : ∃ q, q = x - (x₀ + s • w) := ⟨_, rfl⟩
    have hqr : ‖q‖ ≤ r / m := by
      rw [hq]
      calc _ ≤ 1 / m * r := hxz
        _ = r / m := by ring
    have hrm : r / m ≤ r := div_le_self hr0.le hm1
    have hxe : x - x₀ = s • w + q := by rw [hq]; abel
    have hxx₀ : ‖x - x₀‖ ≤ 2 * r := by
      rw [hxe]
      refine (norm_add_le _ _).trans ?_
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left] at hzj
      linarith
    -- both endpoints lie in the ball of radius `1 / 2`
    have hball : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → x₀ + t • w ∈ closedBall (0 : ℝ⁴) (1 / 2) := by
      intro t ht0 ht1
      rw [mem_closedBall_zero_iff]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
      have : t * ‖w‖ ≤ 1 * r := by gcongr
      linarith
    have e1 := hP x hxS _ (hball s hs0 (by linarith))
    have e2 := hP x hxS _ (hball (s + 1 / m) (by positivity) hs1)
    have d1 : x₀ + s • w - x = -q := by rw [hq]; abel
    have d2 : x₀ + (s + 1 / m) • w - x = (1 / (m : ℝ)) • w - q := by rw [hq]; module
    rw [d1] at e1
    rw [d2] at e2
    have n1 : ‖-q‖ ^ 2 ≤ (r / m) ^ 2 := by rw [norm_neg]; gcongr
    have n2 : ‖(1 / (m : ℝ)) • w - q‖ ^ 2 ≤ (2 * (r / m)) ^ 2 := by
      have : ‖(1 / (m : ℝ)) • w - q‖ ≤ 2 * (r / m) := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hm']
        have : 1 / (m : ℝ) * ‖w‖ ≤ 1 / m * r := by gcongr
        calc _ ≤ 1 / (m : ℝ) * r + r / m := add_le_add this hqr
          _ = _ := by ring
      gcongr
    have e1' := e1.trans (mul_le_mul_of_nonneg_left n1 hκ)
    have e2' := e2.trans (mul_le_mul_of_nonneg_left n2 hκ)
    -- the slope at `x`
    have hxR₁ : x ∈ ball x₀ R₁ ∩ S := ⟨by rw [mem_ball, dist_eq_norm]; linarith, hxS⟩
    have e3 : ‖P x - P x₀ - A (x - x₀)‖ ≤ ε / 4 * ‖x - x₀‖ := hR₁' hxR₁
    have e4 : |(P x - P x₀ - A (x - x₀)) w| ≤ ε / 4 * (2 * r) * r := by
      refine ((P x - P x₀ - A (x - x₀)).le_opNorm w).trans ?_
      have : ‖P x - P x₀ - A (x - x₀)‖ ≤ ε / 4 * (2 * r) := e3.trans (by gcongr)
      gcongr
    have e5 : |A q w| ≤ ‖A‖ * (r / m) * r := by
      refine (A.le_opNorm₂ q w).trans ?_
      gcongr
    have e6 : |A w w| ≤ ‖A‖ * r * r := by
      refine (A.le_opNorm₂ w w).trans ?_
      gcongr
    have e7 : (P x - P x₀ - A (x - x₀)) w = P x w - P x₀ w - s * A w w - A q w := by
      rw [hxe]
      simp only [sub_apply, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      ring
    rw [e7] at e4
    have hkdiff : k (j + 1) - k j
        = (v (x₀ + (s + 1 / m) • w) - v x - P x ((1 / (m : ℝ)) • w - q))
          - (v (x₀ + s • w) - v x - P x (-q))
          + 1 / m * (P x w - P x₀ w - s * A w w - A q w) + 1 / m * A q w
          - (1 / m) ^ 2 / 2 * A w w := by
      simp only [hk]
      rw [hs', ← hs]
      simp only [map_sub, map_neg, map_smul, smul_eq_mul]
      ring
    rw [hkdiff]
    have f1 : |1 / (m : ℝ) * (P x w - P x₀ w - s * A w w - A q w)|
        ≤ 1 / m * (ε / 4 * (2 * r) * r) := by
      rw [abs_mul, abs_of_pos hm']
      gcongr
    have f2 : |1 / (m : ℝ) * A q w| ≤ 1 / m * (‖A‖ * (r / m) * r) := by
      rw [abs_mul, abs_of_pos hm']
      gcongr
    have f3 : |(1 / (m : ℝ)) ^ 2 / 2 * A w w| ≤ (1 / m) ^ 2 / 2 * (‖A‖ * r * r) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < (1 / (m : ℝ)) ^ 2 / 2)]
      gcongr
    have f4 : r ^ 2 / m * (5 * κ / m + ε / 2 + 3 / 2 * ‖A‖ / m)
        = κ * (2 * (r / m)) ^ 2 + κ * (r / m) ^ 2 + 1 / m * (ε / 4 * (2 * r) * r)
          + 1 / m * (‖A‖ * (r / m) * r) + (1 / m) ^ 2 / 2 * (‖A‖ * r * r) := by
      field_simp
      ring
    rw [f4]
    rw [abs_le] at e1' e2' f1 f2 f3 ⊢
    constructor <;> linarith [e1'.1, e1'.2, e2'.1, e2'.2, f1.1, f1.2, f2.1, f2.2, f3.1, f3.2]
  -- summation
  have hk0 : k 0 = 0 := by simp [hk]
  have hkm : k m = v z - (v x₀ + P x₀ (z - x₀) + A (z - x₀) (z - x₀) / 2) := by
    simp only [hk]
    rw [div_self hm0.ne', one_smul, ← hw, one_mul, one_pow, one_mul,
      show x₀ + w = z by rw [hw]; abel]
    ring
  rw [← hkm]
  have h2 : k m = ∑ j ∈ Finset.range m, (k (j + 1) - k j) := by
    rw [Finset.sum_range_sub, hk0, sub_zero]
  rw [h2]
  calc |∑ j ∈ Finset.range m, (k (j + 1) - k j)|
      ≤ ∑ j ∈ Finset.range m, |k (j + 1) - k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range m, r ^ 2 / m * (5 * κ / m + ε / 2 + 3 / 2 * ‖A‖ / m) :=
        Finset.sum_le_sum hstep
    _ = r ^ 2 * (5 * κ / m + ε / 2 + 3 / 2 * ‖A‖ / m) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp
    _ ≤ r ^ 2 * ε := by
        have : 5 * κ / m + 3 / 2 * ‖A‖ / m ≤ ε / 2 := by
          rw [← add_div, div_le_iff₀ hm0]
          linarith
        gcongr
        linarith
    _ = ε * r ^ 2 := mul_comm _ _

end MathlibExt.Analysis.PDE.SigmaTwo.Internal
