/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MaynardSieve.Defs
public import MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradovDefs
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Group.Pointwise
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Smooth profiles approximate Maynard's `M_k`

Maynard's variational quantity `MathlibExt.NumberTheory.GPYMaynard.maynardM k` is a supremum of
the ratio `(∑_m J_k^{(m)}(F)) / I_k(F)` over bounded measurable profiles vanishing off the simplex
`R_k`. The sieve asymptotics (the conclusion of Maynard's Proposition 4.1,
`MathlibExt.NumberTheory.MaynardSieve.MaynardAsymptotics`) are stated for smooth profiles whose
closed support lies in the interior of `R_k`. This file shows that such profiles already come
arbitrarily close to `M_k` (`exists_isSmoothMaynardProfile_lt_maynardRatio`).

## Proof

* `√I_k` is the `L²` norm on the unit cube, so `|√I(F) - √I(G)| ≤ √I(F - G)` (Minkowski).
  `J_k^{(m)}(F)` is `I_k` of the line average `x ↦ ∫₀¹ F(x with xₘ = t) dt`, which is linear and,
  by Cauchy–Schwarz and Fubini, satisfies `J_k^{(m)}(F) ≤ I_k(F)`; hence
  `|√J(F) - √J(G)| ≤ √I(F - G)`. So `I_k` and every `J_k^{(m)}` are `L²`-continuous on bounded
  measurable functions.
* Given an admissible `G` with ratio above `r`, the boundary of the convex simplex is
  Lebesgue-null (`Convex.addHaar_frontier`), so `G` is the `L²` limit of its restrictions to the
  compact sets of points at distance at least `1 / (j + 1)` from the complement of the interior
  (dominated convergence).
* Each restriction is the `L²` limit of its mollifications by normalised bump functions of
  shrinking radius: they are smooth, supported in a small thickening of the compact set (still
  inside the interior), bounded by the same constant, and converge almost everywhere by
  Lebesgue's differentiation theorem
  (`ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable`).

The bound `J_k^{(m)} ≤ I_k` and the Fubini lemmas behind it are adapted from the private lemmas of
`MathlibExt.NumberTheory.MaynardVariationalBounds`.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), 383-413 (numbering of
arXiv:1311.4600v3), Propositions 4.1 and 4.2.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSmallGaps

open MathlibExt.NumberTheory.GPYMaynard MeasureTheory Set Filter Topology
open scoped Pointwise

/-- Bounded measurable functions. -/
private abbrev BM {k : ℕ} (f : (Fin k → ℝ) → ℝ) : Prop := Measurable f ∧ ∃ C, ∀ x, |f x| ≤ C

private instance isFiniteMeasure_restrict_cube (k : ℕ) :
    IsFiniteMeasure (volume.restrict (Icc (0 : Fin k → ℝ) 1)) :=
  isFiniteMeasure_restrict.2 isCompact_Icc.measure_lt_top.ne

private theorem memLp_of_bm {k : ℕ} {f : (Fin k → ℝ) → ℝ} (hf : BM f) :
    MemLp f 2 (volume.restrict (Icc (0 : Fin k → ℝ) 1)) := by
  obtain ⟨hm, C, hC⟩ := hf
  exact MemLp.of_bound hm.aestronglyMeasurable C
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hC x)

private theorem bm_sub {k : ℕ} {f g : (Fin k → ℝ) → ℝ} (hf : BM f) (hg : BM g) :
    BM (f - g) := by
  obtain ⟨hfm, C, hC⟩ := hf
  obtain ⟨hgm, D, hD⟩ := hg
  refine ⟨hfm.sub hgm, C + D, fun x => ?_⟩
  simp only [Pi.sub_apply]
  exact (abs_sub _ _).trans (add_le_add (hC x) (hD x))

/-- `√(I_k f)` is the `L²` norm of `f` on the unit cube. -/
private theorem sqrt_maynardI_eq_norm {k : ℕ} {f : (Fin k → ℝ) → ℝ} (hf : BM f) :
    Real.sqrt (maynardI k f) = ‖(memLp_of_bm hf).toLp f‖ := by
  rw [Lp.norm_toLp, (memLp_of_bm hf).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _),
    Real.sqrt_eq_rpow]
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs, one_div]
  rfl

/-- Minkowski's inequality for `√I_k`: `|√I(f) - √I(g)| ≤ √I(f - g)`. -/
private theorem abs_sqrt_maynardI_sub_le {k : ℕ} {f g : (Fin k → ℝ) → ℝ} (hf : BM f)
    (hg : BM g) :
    |Real.sqrt (maynardI k f) - Real.sqrt (maynardI k g)| ≤ Real.sqrt (maynardI k (f - g)) := by
  rw [sqrt_maynardI_eq_norm hf, sqrt_maynardI_eq_norm hg, sqrt_maynardI_eq_norm (bm_sub hf hg),
    MemLp.toLp_sub (memLp_of_bm hf) (memLp_of_bm hg)]
  exact abs_norm_sub_norm_le _ _

/-- The average of `F` along the segment through `x` in the direction `m`. -/
private noncomputable def lineAvg {k : ℕ} (m : Fin k) (F : (Fin k → ℝ) → ℝ) (x : Fin k → ℝ) :
    ℝ :=
  ∫ t in (0 : ℝ)..1, F (Function.update x m t)

private theorem maynardJ_eq_maynardI_lineAvg {k : ℕ} (m : Fin k) (F : (Fin k → ℝ) → ℝ) :
    maynardJ k m F = maynardI k (lineAvg m F) := rfl

private theorem intervalIntegrable_update {k : ℕ} (m : Fin k) {F : (Fin k → ℝ) → ℝ} (hF : BM F)
    (x : Fin k → ℝ) : IntervalIntegrable (fun t => F (Function.update x m t)) volume 0 1 := by
  obtain ⟨hm, C, hC⟩ := hF
  exact IntervalIntegrable.mono_fun (intervalIntegrable_const (c := C))
    (hm.comp (measurable_update x)).aestronglyMeasurable
    (ae_of_all _ fun t => by
      simpa [Real.norm_eq_abs] using (hC _).trans (le_abs_self C))

private theorem bm_lineAvg {k : ℕ} (m : Fin k) {F : (Fin k → ℝ) → ℝ} (hF : BM F) :
    BM (lineAvg m F) := by
  obtain ⟨hm, C, hC⟩ := hF
  refine ⟨?_, C, fun x => ?_⟩
  · have h : lineAvg m F = fun x =>
        ∫ t, F (Function.update x m t) ∂(volume.restrict (Ioc (0 : ℝ) 1)) := by
      funext x
      exact intervalIntegral.integral_of_le zero_le_one
    rw [h]
    exact (StronglyMeasurable.integral_prod_right'
      (f := fun p : (Fin k → ℝ) × ℝ => F (Function.update p.1 m p.2))
      (hm.comp measurable_update').stronglyMeasurable).measurable
  · have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun t => F (Function.update x m t)) (C := C) (fun t _ => by
        simpa [Real.norm_eq_abs] using hC _)
    simpa [Real.norm_eq_abs, lineAvg] using h

private theorem lineAvg_sub {k : ℕ} (m : Fin k) {F G : (Fin k → ℝ) → ℝ} (hF : BM F)
    (hG : BM G) : lineAvg m (F - G) = lineAvg m F - lineAvg m G := by
  funext x
  simp only [lineAvg, Pi.sub_apply]
  exact intervalIntegral.integral_sub (intervalIntegrable_update m hF x)
    (intervalIntegrable_update m hG x)

/-! ### `J_k^{(m)} ≤ I_k` (adapted from `MathlibExt.NumberTheory.MaynardVariationalBounds`) -/

/-- Lebesgue measure on `[0, 1]`. -/
private noncomputable abbrev μ₁ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

private theorem isProbabilityMeasure_μ₁ : IsProbabilityMeasure μ₁ :=
  ⟨by simp [Real.volume_Icc]⟩

attribute [local instance] isProbabilityMeasure_μ₁

private theorem restrict_Icc_eq_pi (N : ℕ) :
    volume.restrict (Icc (0 : Fin N → ℝ) 1) = Measure.pi fun _ => μ₁ := by
  have h : Icc (0 : Fin N → ℝ) 1 = Set.univ.pi fun _ => Icc (0 : ℝ) 1 := by
    rw [← Set.pi_univ_Icc]
    rfl
  rw [h, volume_pi, Measure.restrict_pi_pi]

private theorem measurePreserving_removeNth {n : ℕ} (m : Fin (n + 1)) :
    MeasurePreserving (fun x : Fin (n + 1) → ℝ => Fin.removeNth m x)
      (Measure.pi fun _ => μ₁) (Measure.pi fun _ => μ₁) :=
  measurePreserving_snd.comp (measurePreserving_piFinSuccAbove (fun _ => μ₁) m)

private theorem integral_comp_removeNth {n : ℕ} (m : Fin (n + 1)) {K : (Fin n → ℝ) → ℝ}
    (hK : AEStronglyMeasurable K (Measure.pi fun _ => μ₁)) :
    ∫ x, K (Fin.removeNth m x) ∂(Measure.pi fun _ => μ₁) = ∫ y, K y ∂(Measure.pi fun _ => μ₁) := by
  have h := measurePreserving_removeNth m
  rw [← h.map_eq] at hK ⊢
  exact (integral_map h.measurable.aemeasurable hK).symm

/-- Measurability of a line integral in the direction `m`. -/
private theorem stronglyMeasurable_lineIntegral {n : ℕ} (m : Fin (n + 1))
    {H : (Fin (n + 1) → ℝ) → ℝ} (hH : Measurable H) :
    StronglyMeasurable fun x : Fin (n + 1) → ℝ => ∫ t, H (Function.update x m t) ∂μ₁ :=
  StronglyMeasurable.integral_prod_right'
    (f := fun p : (Fin (n + 1) → ℝ) × ℝ => H (Function.update p.1 m p.2))
    (hH.comp measurable_update').stronglyMeasurable

/-- Fubini in the direction `m` for a bounded measurable function on the cube. -/
private theorem integral_lineIntegral {n : ℕ} (m : Fin (n + 1)) {G : (Fin (n + 1) → ℝ) → ℝ}
    (hG : Measurable G) {C : ℝ} (hC : ∀ x, |G x| ≤ C) :
    ∫ x, (∫ t, G (Function.update x m t) ∂μ₁) ∂(Measure.pi fun _ => μ₁) =
      ∫ x, G x ∂(Measure.pi fun _ => μ₁) := by
  set K : (Fin n → ℝ) → ℝ := fun y => ∫ t, G (Fin.insertNth m t y) ∂μ₁ with hK
  have hKm : StronglyMeasurable K :=
    StronglyMeasurable.integral_prod_right'
      (f := fun p : (Fin n → ℝ) × ℝ => G (Fin.insertNth m p.2 p.1))
      (hG.comp ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) m).symm.measurable.comp
        measurable_swap)).stronglyMeasurable
  have h1 : (fun x : Fin (n + 1) → ℝ => ∫ t, G (Function.update x m t) ∂μ₁) =
      fun x => K (Fin.removeNth m x) := by
    funext x
    simp only [hK, Fin.insertNth_removeNth]
  rw [h1, integral_comp_removeNth m hKm.aestronglyMeasurable]
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ₁) m
  have h2 := hmp.integral_comp'
    (fun p => G ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) m).symm p))
  simp only [MeasurableEquiv.symm_apply_apply] at h2
  rw [h2, integral_prod_symm]
  · rfl
  · refine Integrable.of_bound ((hG.comp (MeasurableEquiv.measurable _)).aestronglyMeasurable) C
      (ae_of_all _ fun p => ?_)
    simpa [Real.norm_eq_abs] using hC _

/-! ### `J_k^{(m)} ≤ I_k`, so the ratios defining `M_k` are bounded -/

/-- For `f` bounded and measurable, `(∫₀¹ f)² ≤ ∫₀¹ f²`. -/
private theorem sq_integral_le {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ t, |f t| ≤ C) :
    (∫ t, f t ∂μ₁) ^ 2 ≤ ∫ t, f t ^ 2 ∂μ₁ := by
  have hfi : Integrable f μ₁ := Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun t => by simpa [Real.norm_eq_abs] using hC t)
  have hgi : Integrable ((fun x : ℝ => x ^ 2) ∘ f) μ₁ := Integrable.of_bound
    (hf.pow_const 2).aestronglyMeasurable (C ^ 2) (ae_of_all _ fun t => by
      simp only [Function.comp, Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC t) 2)
  exact (even_two.convexOn_pow : ConvexOn ℝ univ fun x : ℝ => x ^ 2).map_integral_le
    (continuous_pow 2).continuousOn isClosed_univ (ae_of_all _ fun _ => mem_univ _) hfi hgi

private theorem intervalIntegral_eq_μ₁ (f : ℝ → ℝ) :
    ∫ t in (0 : ℝ)..1, f t = ∫ t, f t ∂μ₁ := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]

private theorem maynardJ_eq {n : ℕ} (m : Fin (n + 1)) (F : (Fin (n + 1) → ℝ) → ℝ) :
    maynardJ (n + 1) m F =
      ∫ x, (∫ t, F (Function.update x m t) ∂μ₁) ^ 2 ∂(Measure.pi fun _ => μ₁) := by
  unfold maynardJ
  simp_rw [intervalIntegral_eq_μ₁]
  rw [restrict_Icc_eq_pi]

private theorem maynardI_eq (N : ℕ) (F : (Fin N → ℝ) → ℝ) :
    maynardI N F = ∫ x, F x ^ 2 ∂(Measure.pi fun _ => μ₁) := by
  unfold maynardI
  rw [restrict_Icc_eq_pi]

/-- **`J_k^{(m)}(F) ≤ I_k(F)`** for bounded measurable `F` (Cauchy–Schwarz in the `m`-th
coordinate, then Fubini). -/
private theorem maynardJ_le_maynardI {n : ℕ} (m : Fin (n + 1)) {F : (Fin (n + 1) → ℝ) → ℝ}
    (hF : Measurable F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) :
    maynardJ (n + 1) m F ≤ maynardI (n + 1) F := by
  rw [maynardJ_eq, maynardI_eq]
  have hC2 : ∀ x, |F x ^ 2| ≤ C ^ 2 := fun x => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2
  rw [← integral_lineIntegral m (hF.pow_const 2) hC2]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) ?_ (ae_of_all _ fun x => ?_)
  · refine Integrable.of_bound
      (stronglyMeasurable_lineIntegral m (hF.pow_const 2)).aestronglyMeasurable (C ^ 2)
      (ae_of_all _ fun x => ?_)
    have h := norm_integral_le_of_norm_le_const (μ := μ₁)
      (f := fun t => F (Function.update x m t) ^ 2) (C := C ^ 2)
      (ae_of_all _ fun t => by simpa [Real.norm_eq_abs] using hC2 _)
    simpa using h
  · exact sq_integral_le (hF.comp (measurable_update x)) (fun t => hC _)

private theorem abs_sqrt_maynardJ_sub_le {n : ℕ} (m : Fin (n + 1))
    {f g : (Fin (n + 1) → ℝ) → ℝ} (hf : BM f) (hg : BM g) :
    |Real.sqrt (maynardJ (n + 1) m f) - Real.sqrt (maynardJ (n + 1) m g)| ≤
      Real.sqrt (maynardI (n + 1) (f - g)) := by
  rw [maynardJ_eq_maynardI_lineAvg, maynardJ_eq_maynardI_lineAvg]
  refine (abs_sqrt_maynardI_sub_le (bm_lineAvg m hf) (bm_lineAvg m hg)).trans ?_
  rw [← lineAvg_sub m hf hg, ← maynardJ_eq_maynardI_lineAvg]
  obtain ⟨hm, C, hC⟩ := bm_sub hf hg
  exact Real.sqrt_le_sqrt (maynardJ_le_maynardI m hm hC)

private theorem tendsto_of_abs_sqrt_sub_le {a : ℕ → ℝ} {b : ℝ} {e : ℕ → ℝ}
    (ha : ∀ n, 0 ≤ a n) (hb : 0 ≤ b) (h : ∀ n, |Real.sqrt (a n) - Real.sqrt b| ≤ e n)
    (he : Tendsto e atTop (𝓝 0)) : Tendsto a atTop (𝓝 b) := by
  have hs : Tendsto (fun n => Real.sqrt (a n)) atTop (𝓝 (Real.sqrt b)) :=
    tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero (fun _ => dist_nonneg) (fun n => by rw [Real.dist_eq]; exact h n) he)
  have h2 := hs.pow 2
  rw [Real.sq_sqrt hb] at h2
  exact h2.congr fun n => Real.sq_sqrt (ha n)

private theorem maynardI_nonneg (k : ℕ) (F : (Fin k → ℝ) → ℝ) : 0 ≤ maynardI k F :=
  integral_nonneg fun _ => sq_nonneg _

/-- If `I_k(F_j - G) → 0`, then eventually `I_k(F_j) ≠ 0` and the ratio of `F_j` exceeds any
`r` below the ratio of `G`. -/
private theorem eventually_lt_maynardRatio {n : ℕ} {G : (Fin (n + 1) → ℝ) → ℝ} (hG : BM G)
    (hI : 0 < maynardI (n + 1) G) {r : ℝ} (hr : r < maynardRatio (n + 1) G)
    {F : ℕ → (Fin (n + 1) → ℝ) → ℝ} (hF : ∀ j, BM (F j))
    (hlim : Tendsto (fun j => Real.sqrt (maynardI (n + 1) (F j - G))) atTop (𝓝 0)) :
    ∀ᶠ j in atTop, maynardI (n + 1) (F j) ≠ 0 ∧ r < maynardRatio (n + 1) (F j) := by
  have hIt : Tendsto (fun j => maynardI (n + 1) (F j)) atTop (𝓝 (maynardI (n + 1) G)) :=
    tendsto_of_abs_sqrt_sub_le (fun _ => maynardI_nonneg _ _) (maynardI_nonneg _ _)
      (fun j => abs_sqrt_maynardI_sub_le (hF j) hG) hlim
  have hJt : ∀ m, Tendsto (fun j => maynardJ (n + 1) m (F j)) atTop
      (𝓝 (maynardJ (n + 1) m G)) := fun m =>
    tendsto_of_abs_sqrt_sub_le (fun _ => maynardI_nonneg _ _) (maynardI_nonneg _ _)
      (fun j => abs_sqrt_maynardJ_sub_le m (hF j) hG) hlim
  have hRt : Tendsto (fun j => maynardRatio (n + 1) (F j)) atTop
      (𝓝 (maynardRatio (n + 1) G)) :=
    (tendsto_finsetSum _ fun m _ => hJt m).div hIt hI.ne'
  filter_upwards [hIt.eventually_ne hI.ne', hRt.eventually (lt_mem_nhds hr)] with j h1 h2
  exact ⟨h1, h2⟩

private theorem convex_maynardSimplex (k : ℕ) : Convex ℝ (maynardSimplex k) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := hx.1 i
    have := hy.1 i
    positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    nlinarith [hx.2, hy.2]

private theorem isClosed_maynardSimplex (k : ℕ) : IsClosed (maynardSimplex k) := by
  have h : maynardSimplex k = (⋂ i, {x : Fin k → ℝ | 0 ≤ x i}) ∩ {x | ∑ i, x i ≤ 1} := by
    ext x
    simp [maynardSimplex]
  rw [h]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

private theorem maynardSimplex_subset_Icc (k : ℕ) : maynardSimplex k ⊆ Icc 0 1 := by
  intro x hx
  refine ⟨fun i => hx.1 i, fun i => ?_⟩
  exact (Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)).trans hx.2

/-- The boundary of the (convex) simplex is Lebesgue-null. -/
private theorem volume_diff_interior (k : ℕ) :
    volume (maynardSimplex k \ interior (maynardSimplex k)) = 0 := by
  have h := (convex_maynardSimplex k).addHaar_frontier volume
  rwa [frontier, (isClosed_maynardSimplex k).closure_eq] at h

private theorem ae_indicator_interior_eq {k : ℕ} {G : (Fin k → ℝ) → ℝ}
    (hG0 : ∀ x ∉ maynardSimplex k, G x = 0) :
    ∀ᵐ x, (interior (maynardSimplex k)).indicator G x = G x := by
  have h := volume_diff_interior k
  rw [← compl_mem_ae_iff] at h
  filter_upwards [h] with x hx
  by_cases hU : x ∈ interior (maynardSimplex k)
  · exact indicator_of_mem hU G
  · rw [indicator_of_notMem hU]
    have : x ∉ maynardSimplex k := fun hS => hx ⟨hS, hU⟩
    exact (hG0 x this).symm

/-- Compact sets exhausting the interior of the simplex: the points at distance at least
`1 / (j + 1)` from its complement. -/
private noncomputable def innerSet (k j : ℕ) : Set (Fin k → ℝ) :=
  {x | 1 / ((j : ℝ) + 1) ≤ Metric.infDist x (interior (maynardSimplex k))ᶜ}

private theorem innerSet_subset (k j : ℕ) : innerSet k j ⊆ interior (maynardSimplex k) := by
  intro x hx
  by_contra h
  have h0 : Metric.infDist x (interior (maynardSimplex k))ᶜ = 0 :=
    Metric.infDist_zero_of_mem h
  have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
  simp only [innerSet, mem_ofPred_eq, h0] at hx
  linarith

private theorem isCompact_innerSet (k j : ℕ) : IsCompact (innerSet k j) := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le continuous_const (Metric.continuous_infDist_pt _)) ?_
  exact (Metric.isBounded_Icc (0 : Fin k → ℝ) 1).subset
    ((innerSet_subset k j).trans (interior_subset.trans (maynardSimplex_subset_Icc k)))

private theorem eventually_mem_innerSet {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : x ∈ interior (maynardSimplex (n + 1))) :
    ∀ᶠ j in atTop, x ∈ innerSet (n + 1) j := by
  have hne : ((interior (maynardSimplex (n + 1)))ᶜ).Nonempty := by
    refine ⟨fun _ => 2, fun h => ?_⟩
    have h2 := (interior_subset h).2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    push_cast at h2
    linarith
  have hpos : 0 < Metric.infDist x (interior (maynardSimplex (n + 1)))ᶜ :=
    (isOpen_interior.isClosed_compl.notMem_iff_infDist_pos hne).1 (fun h => h hx)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hpos
  filter_upwards [eventually_ge_atTop N] with j hj
  refine le_trans ?_ hN.le
  gcongr

private theorem tendsto_maynardI_indicator_innerSet_sub {n : ℕ} {G : (Fin (n + 1) → ℝ) → ℝ}
    (hG : BM G) (hG0 : ∀ x ∉ maynardSimplex (n + 1), G x = 0) :
    Tendsto (fun j => maynardI (n + 1) ((innerSet (n + 1) j).indicator G - G)) atTop
      (𝓝 0) := by
  obtain ⟨hm, C, hC⟩ := hG
  have h := tendsto_integral_of_dominated_convergence
    (μ := volume.restrict (Icc (0 : Fin (n + 1) → ℝ) 1))
    (F := fun j x => ((innerSet (n + 1) j).indicator G - G) x ^ 2) (f := fun _ => 0)
    (fun _ => C ^ 2)
    (fun j => (((hm.indicator (isCompact_innerSet _ j).isClosed.measurableSet).sub
      hm).pow_const 2).aestronglyMeasurable)
    (integrable_const _)
    (fun j => ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_pow, Pi.sub_apply]
      by_cases hx : x ∈ innerSet (n + 1) j
      · rw [indicator_of_mem hx, sub_self, abs_zero]
        exact pow_le_pow_left₀ le_rfl ((abs_nonneg _).trans (hC x)) 2
      · rw [indicator_of_notMem hx, zero_sub, abs_neg]
        exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2)
    (ae_restrict_of_ae ((ae_indicator_interior_eq hG0).mono fun x hx => by
      by_cases hU : x ∈ interior (maynardSimplex (n + 1))
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_mem_innerSet hU] with j hj
        simp [indicator_of_mem hj]
      · rw [indicator_of_notMem hU] at hx
        refine tendsto_const_nhds.congr fun j => ?_
        have : x ∉ innerSet (n + 1) j := fun h => hU (innerSet_subset _ _ h)
        simp [indicator_of_notMem this, ← hx]))
  simpa [maynardI] using h

/-- Mollifying a bounded measurable function supported in a compact subset of the interior of the
simplex gives smooth functions, still supported in the interior, that converge to it in `L²`. -/
private theorem exists_smooth_near_indicator {n : ℕ} {G : (Fin (n + 1) → ℝ) → ℝ} (hG : BM G)
    {K : Set (Fin (n + 1) → ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ interior (maynardSimplex (n + 1))) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : (Fin (n + 1) → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧
      tsupport F ⊆ interior (maynardSimplex (n + 1)) ∧ BM F ∧
      Real.sqrt (maynardI (n + 1) (F - K.indicator G)) < ε := by
  obtain ⟨hm, C, hC⟩ := hG
  set H := K.indicator G with hHdef
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hHC : ∀ x, |H x| ≤ C := fun x => by
    by_cases hx : x ∈ K
    · rw [hHdef, indicator_of_mem hx]
      exact hC x
    · rw [hHdef, indicator_of_notMem hx, abs_zero]
      exact hC0
  have hHm : Measurable H := hm.indicator hK.measurableSet
  have hHi : Integrable H := by
    rw [hHdef, integrable_indicator_iff hK.measurableSet]
    have : IsFiniteMeasure (volume.restrict K) :=
      isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    exact Integrable.of_bound hm.aestronglyMeasurable C
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hC x)
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open isOpen_interior hKU
  let φ : ℕ → ContDiffBump (0 : Fin (n + 1) → ℝ) := fun j =>
    ⟨δ / (2 * ((j : ℝ) + 2)), δ / ((j : ℝ) + 2), by positivity, by
      apply div_lt_div_of_pos_left hδ (by positivity)
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith⟩
  let F : ℕ → (Fin (n + 1) → ℝ) → ℝ := fun j =>
    convolution ((φ j).normed volume) H (ContinuousLinearMap.lsmul ℝ ℝ) volume
  have hFsmooth : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (F j) := fun j =>
    (φ j).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (φ j).contDiff_normed hHi.locallyIntegrable
  have hFbound : ∀ j x, |F j x| ≤ C := by
    intro j x
    simp only [F, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← Real.norm_eq_abs]
    calc ‖∫ t, (φ j).normed volume t * H (x - t)‖ ≤ ∫ t, (φ j).normed volume t * C :=
          norm_integral_le_of_norm_le ((φ j).integrable_normed.mul_const C)
            (ae_of_all _ fun t => by
              rw [norm_mul, Real.norm_of_nonneg ((φ j).nonneg_normed t), Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left (hHC _) ((φ j).nonneg_normed t))
      _ = C := by rw [integral_mul_const, (φ j).integral_normed, one_mul]
  have hFsupp : ∀ j, tsupport (F j) ⊆ interior (maynardSimplex (n + 1)) := by
    intro j
    have h1 : Function.support (F j) ⊆ Metric.thickening (δ / ((j : ℝ) + 2)) K := by
      refine (support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ)).trans ?_
      rw [(φ j).support_normed_eq]
      refine (add_subset_add_left (support_indicator_subset)).trans ?_
      rw [ball_add]
      intro y hy
      rw [Set.mem_vadd_set] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      simpa using hz
    refine (closure_mono h1).trans ((Metric.closure_thickening_subset_cthickening _ _).trans
      ((Metric.cthickening_mono ?_ K).trans hδU))
    exact div_le_self hδ.le (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  have hφ0 : Tendsto (fun j => (φ j).rOut) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hφK : ∀ᶠ j in atTop, (φ j).rOut ≤ 2 * (φ j).rIn :=
    Eventually.of_forall fun j => le_of_eq (by
      change δ / ((j : ℝ) + 2) = 2 * (δ / (2 * ((j : ℝ) + 2)))
      field_simp)
  have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume)
    hφ0 hφK hHi.locallyIntegrable
  have hI : Tendsto (fun j => maynardI (n + 1) (F j - H)) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence
      (μ := volume.restrict (Icc (0 : Fin (n + 1) → ℝ) 1))
      (F := fun j x => (F j - H) x ^ 2) (f := fun _ => 0)
      (fun _ => (2 * C) ^ 2)
      (fun j => (((hFsmooth j).continuous.measurable.sub hHm).pow_const
        2).aestronglyMeasurable)
      (integrable_const _)
      (fun j => ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_pow, Pi.sub_apply]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        calc |F j x - H x| ≤ |F j x| + |H x| := abs_sub _ _
          _ ≤ C + C := add_le_add (hFbound j x) (hHC x)
          _ = 2 * C := by ring)
      (ae_restrict_of_ae (hae.mono fun x hx => by
        have h2 := ((hx.sub_const (H x)).pow 2)
        simpa using h2))
    simpa [maynardI] using h
  have hs : Tendsto (fun j => Real.sqrt (maynardI (n + 1) (F j - H))) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hI
    rwa [Real.sqrt_zero] at this
  obtain ⟨j, hj⟩ := (hs.eventually (gt_mem_nhds hε)).exists
  exact ⟨F j, hFsmooth j, hFsupp j, ⟨(hFsmooth j).continuous.measurable, C, hFbound j⟩, hj⟩

/-- Every bounded measurable `G` vanishing off the simplex is an `L²` limit on the cube of
smooth functions whose closed supports lie in the interior of the simplex. -/
private theorem exists_smooth_approx {n : ℕ} {G : (Fin (n + 1) → ℝ) → ℝ} (hG : BM G)
    (hG0 : ∀ x ∉ maynardSimplex (n + 1), G x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : (Fin (n + 1) → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧
      tsupport F ⊆ interior (maynardSimplex (n + 1)) ∧ BM F ∧
      Real.sqrt (maynardI (n + 1) (F - G)) < ε := by
  have hs : Tendsto (fun j => Real.sqrt (maynardI (n + 1)
      ((innerSet (n + 1) j).indicator G - G))) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp
      (tendsto_maynardI_indicator_innerSet_sub hG hG0)
    rwa [Real.sqrt_zero] at this
  obtain ⟨j, hj⟩ := (hs.eventually (gt_mem_nhds (half_pos hε))).exists
  set H := (innerSet (n + 1) j).indicator G with hHdef
  have hHbm : BM H := by
    obtain ⟨hm, C, hC⟩ := hG
    refine ⟨hm.indicator (isCompact_innerSet _ j).measurableSet, C, fun x => ?_⟩
    by_cases hx : x ∈ innerSet (n + 1) j
    · rw [hHdef, indicator_of_mem hx]
      exact hC x
    · rw [hHdef, indicator_of_notMem hx, abs_zero]
      exact (abs_nonneg _).trans (hC x)
  obtain ⟨F, hFs, hFt, hFbm, hF⟩ := exists_smooth_near_indicator hG
    (isCompact_innerSet _ j) (innerSet_subset _ j) (half_pos hε)
  refine ⟨F, hFs, hFt, hFbm, ?_⟩
  have htri := abs_sqrt_maynardI_sub_le (bm_sub hFbm hG) (bm_sub hHbm hG)
  rw [sub_sub_sub_cancel_right] at htri
  have := (abs_le.1 htri).2
  linarith

/-- **Smooth profiles approximate Maynard's `M_k`.** For every `k` and every real `r < M_k` there
is a smooth Maynard profile `F` (infinitely differentiable, closed support in the interior of
Maynard's simplex `R_k`, and `I_k(F) ≠ 0`) with
`(∑_m J_k^{(m)}(F)) / I_k(F) > r`.

The proof makes Maynard's approximation step precise: `√I_k` and each `√J_k^{(m)}` are
`L²`-continuous (Minkowski's inequality and `J_k^{(m)} ≤ I_k`), and smooth functions with compact
support in the interior of `R_k` are `L²`-dense among profiles vanishing off `R_k`, since the
boundary of the convex set `R_k` is Lebesgue-null and mollification converges almost everywhere
(Lebesgue's differentiation theorem).

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), 383-413
(arXiv:1311.4600v3), proof of Proposition 4.2 (a Riemann-integrable `F₀` is replaced by a smooth
`F₁` whose ratio is almost as large); the argument above, for the bounded measurable profiles of
`maynardM`, is derived here. -/
theorem exists_isSmoothMaynardProfile_lt_maynardRatio (k : ℕ) (r : ℝ)
    (hr : r < MathlibExt.NumberTheory.GPYMaynard.maynardM k) :
    ∃ F : (Fin k → ℝ) → ℝ, MathlibExt.NumberTheory.MaynardSieve.IsSmoothMaynardProfile k F ∧
      r < MathlibExt.NumberTheory.GPYMaynard.maynardRatio k F := by
  obtain ⟨G₀, hG₀⟩ := exists_isMaynardProfile k
  have hne : (maynardRatio k '' {F | IsMaynardProfile k F}).Nonempty := ⟨_, G₀, hG₀, rfl⟩
  cases k with
  | zero =>
    have hM : maynardM 0 ≤ 0 :=
      csSup_le hne (by rintro _ ⟨F, -, rfl⟩; simp [maynardRatio])
    refine ⟨fun _ => 1, ⟨contDiff_const, ?_, ?_⟩, ?_⟩
    · have : maynardSimplex 0 = univ := by
        ext x
        simp [maynardSimplex]
      rw [this, interior_univ]
      exact subset_univ _
    · simp only [maynardI, one_pow, setIntegral_const, smul_eq_mul, mul_one]
      rw [measureReal_def, Real.volume_Icc_pi]
      simp
    · simp only [maynardRatio, Finset.univ_eq_empty, Finset.sum_empty, zero_div]
      linarith
  | succ n =>
    obtain ⟨_, ⟨G, hG, rfl⟩, hrG⟩ := exists_lt_of_lt_csSup hne hr
    have hI := maynardI_pos hG
    obtain ⟨hGm, hGb, hG0, -, -⟩ := hG
    have hGbm : BM G := ⟨hGm, hGb⟩
    choose F hFs hFt hFbm hF using fun j : ℕ =>
      exists_smooth_approx hGbm hG0 (Nat.one_div_pos_of_nat (n := j) (α := ℝ))
    have hlim : Tendsto (fun j => Real.sqrt (maynardI (n + 1) (F j - G))) atTop (𝓝 0) :=
      squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun j => (hF j).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨j, hj1, hj2⟩ := (eventually_lt_maynardRatio hGbm hI hrG hFbm hlim).exists
    exact ⟨F j, ⟨hFs j, hFt j, hj1⟩, hj2⟩

end MathlibExt.NumberTheory.MaynardSmallGaps
