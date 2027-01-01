/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.NeumannTimeGrid

/-!
# Sampling space-time tests on a backward grid

Reconstruct a continuous function on each time cell from its value at the later
endpoint. The resulting space-time L² classes converge strongly when the mesh
tends to zero on a bounded cylinder. The same assertion applies to the spatial
partial derivatives of smooth tests.
-/

open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted

namespace MathlibExt.Analysis.PDE.NeumannCylinder.Neumann

noncomputable section

variable {n : ℕ} {U : Set (E n)} {T : ℝ}
  {S : Set (E n × ℝ)} {ψ : E n × ℝ → ℝ}

local notation "I" => Ioo (0 : ℝ) T
local notation "μ" => Measure.prod (Measure.restrict volume U) (Measure.restrict volume I)

/-- The time section of a smooth space-time test is a smooth compactly supported
spatial test on the whole ambient space. -/
public theorem section_test (h : IsSpaceTimeTestFunction S ψ) (t : ℝ) :
    IsTestFunctionOn univ (fun x => ψ (x, t)) := by
  refine ⟨h.1.comp (contDiff_id.prodMk contDiff_const), ?_, subset_univ _⟩
  apply IsCompact.of_isClosed_subset (h.2.1.isCompact.image continuous_fst) (isClosed_tsupport _)
  intro x hx
  exact ⟨(x, t), tsupport_comp_subset_preimage (f := fun x => (x, t)) ψ (by fun_prop) hx, rfl⟩

/-- For a test supported in the cylinder, every time section has support in `U`. -/
public theorem section_interior (h : IsSpaceTimeTestFunction (cylinder U T) ψ) (t : ℝ) :
    IsTestFunctionOn U (fun x => ψ (x, t)) :=
  ⟨(section_test h t).1, (section_test h t).2.1, fun _ hx =>
    (h.2.2 (tsupport_comp_subset_preimage (f := fun x => (x, t)) ψ (by fun_prop) hx)).1⟩

/-- The partial derivatives of spatial sections are space-time derivatives along
the corresponding spatial coordinate directions. -/
public theorem section_partial (h : IsSpaceTimeTestFunction S ψ)
    (t : ℝ) (j : Fin n) (x : E n) :
    partialDeriv j (fun y => ψ (y, t)) x =
      fderiv ℝ ψ (x, t) (EuclideanSpace.single j 1, 0) := by
  have ht := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const t x (𝕜 := ℝ))
  have he := (((h.1.differentiable (by simp)) (x, t)).hasFDerivAt.comp x ht).fderiv
  change fderiv ℝ (ψ ∘ fun y => (id y, t)) x _ = _
  rw [he]
  rfl

/-- The space-time L² class of the test on the cylinder. -/
public def joint (U : Set (E n)) (T : ℝ) (h : IsSpaceTimeTestFunction S ψ) : SpaceTimeL2 U T :=
  (h.1.continuous.memLp_of_hasCompactSupport h.2.1).toLp ψ

/-- The L² class of the directional derivative of the test on the cylinder. -/
public def jointD (U : Set (E n)) (T : ℝ) (h : IsSpaceTimeTestFunction S ψ) (v : E n × ℝ) :
    SpaceTimeL2 U T :=
  (((h.1.continuous_fderiv (by simp)).clm_apply
    (continuous_const (y := v))).memLp_of_hasCompactSupport
    ((h.2.1.fderiv ℝ).comp_left (g := fun L : E n × ℝ →L[ℝ] ℝ => L v) rfl)).toLp _

/-- The test class agrees almost everywhere on the cylinder with the original
test by `MemLp.coeFn_toLp`. -/
public theorem joint_ae (U : Set (E n)) (T : ℝ) (h : IsSpaceTimeTestFunction S ψ) :
    ⇑(joint U T h) =ᵐ[(volume.restrict U).prod (volume.restrict (Ioo 0 T))] ψ := by
  unfold joint
  exact MemLp.coeFn_toLp _

/-- The derivative class agrees almost everywhere on the cylinder with the
directional derivative of the test by `MemLp.coeFn_toLp`. -/
public theorem jointD_ae (U : Set (E n)) (T : ℝ) (h : IsSpaceTimeTestFunction S ψ)
    (v : E n × ℝ) : ⇑(jointD U T h v) =ᵐ[(volume.restrict U).prod (volume.restrict (Ioo 0 T))]
      fun z => fderiv ℝ ψ z v := by
  unfold jointD
  exact MemLp.coeFn_toLp _

private theorem pointwise_error (G : Grid T) (hc : Continuous ψ)
    {δ ε : ℝ} (hδ : G.h < δ)
    (hu : ∀ ⦃x⦄, x ∈ closure U ×ˢ Icc 0 T → ∀ ⦃y⦄, y ∈ closure U ×ˢ Icc 0 T →
      dist x y < δ → dist (ψ x) (ψ y) < ε)
    (v : ℝ → ScalarL2 U) (hv : ∀ t, ⇑(v t) =ᵐ[volume.restrict U] fun x => ψ (x, t)) :
    ∀ᵐ z ∂μ, dist (G.piece (fun i => v (G.time i)) z) (ψ z) < ε := by
  let u := G.piece fun i => v (G.time i)
  have H : ∀ᵐ z ∂(volume.restrict I).prod (volume.restrict U), dist (u z.swap) (ψ z.swap) < ε := by
    have hm : MeasurableSet {z : ℝ × E n | dist (u z.swap) (ψ z.swap) < ε} :=
      measurableSet_lt (((Lp.stronglyMeasurable u).measurable.comp measurable_swap).dist
        (hc.measurable.comp measurable_swap)) measurable_const
    apply (Measure.ae_prod_iff_ae_ae hm).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioo, slice_ae u,
      G.slice_piece fun i => v (G.time i)] with t ht hs hp
    obtain ⟨i, hi, hx, hy⟩ := G.cover ht
    have he : slice u t = v (G.time i) := hp _ hi ⟨hx, hy⟩
    rw [he] at hs
    have hcl : ∀ᵐ x ∂volume.restrict U, x ∈ closure U :=
      (ae_restrict_mem isClosed_closure.measurableSet).filter_mono
        (ae_mono (Measure.restrict_mono subset_closure le_rfl))
    filter_upwards [hs.symm.trans (hv _), hcl] with x hz hU
    change dist (u (x, t)) (ψ (x, t)) < ε
    rw [hz]
    have hh : G.time i ≤ T := by simpa [Grid.time] using G.decreasing.antitone (Nat.zero_le i)
    apply hu ⟨hU, ht.1.le.trans hy, hh⟩ ⟨hU, ht.1.le, ht.2.le⟩
    rw [Prod.dist_eq, dist_self, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy)]
    simp only [Grid.time, Nat.cast_succ] at hx ⊢
    exact max_lt (G.pos.trans hδ) (by linarith)
  exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae H

variable {ι : Type*} {l : Filter ι} {G : ι → Grid T}

private theorem sampling_limit (hU : Bornology.IsBounded U)
    (hm : Tendsto (fun k => (G k).h) l (𝓝 0)) (hc : Continuous ψ)
    (v : ℝ → ScalarL2 U) (hv : ∀ t, ⇑(v t) =ᵐ[volume.restrict U] fun x => ψ (x, t))
    {w : SpaceTimeL2 U T} (hw : ⇑w =ᵐ[μ] ψ) :
    Tendsto (fun k => (G k).piece fun i => v ((G k).time i)) l (𝓝 w) := by
  let : IsFiniteMeasure ((volume : Measure (E n)).restrict U) :=
    isFiniteMeasure_restrict.mpr hU.measure_lt_top.ne
  let h1 : MemLp (fun _ : E n × ℝ => (1 : ℝ)) 2 μ := memLp_const 1
  let e := h1.toLp _
  rw [Metric.tendsto_nhds]
  intro ε hε
  let s := ε / (‖e‖ + 1)
  have hs : 0 < s := by unfold s; positivity
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp
    ((hU.isCompact_closure.prod (isCompact_Icc (a := 0) (b := T))).uniformContinuousOn_of_continuous
      hc.continuousOn) s hs
  filter_upwards [hm.eventually (gt_mem_nhds hδ)] with k hk
  let p := (G k).piece fun i => v ((G k).time i)
  have hb := pointwise_error (G k) hc hk hu v hv
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (b := ‖s • e‖) (Lp.norm_le_norm_of_ae_le ?_) ?_
  · filter_upwards [hb, hw, h1.coeFn_toLp, Lp.coeFn_smul s e, Lp.coeFn_sub p w]
      with z hz hw' he hse hp
    change ‖(p - w) z‖ ≤ _
    change e z = 1 at he
    rw [hp, hse, Pi.sub_apply, Pi.smul_apply, he, hw', smul_eq_mul, mul_one, Real.norm_eq_abs s,
      abs_of_pos hs, ← dist_eq_norm]
    exact hz.le
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    have he : s * (‖e‖ + 1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith

/-- On a bounded spatial set, sampling a smooth compactly supported space-time test
at the later end of each grid cell gives strong L² convergence to its restriction
on the cylinder as the step size tends to zero. -/
public theorem tendsto_sample (hU : Bornology.IsBounded U)
    (hm : Tendsto (fun k => (G k).h) l (𝓝 0)) (h : IsSpaceTimeTestFunction S ψ) :
    Tendsto (fun k => (G k).piece fun i => test U (section_test h ((G k).time i)))
      l (𝓝 (joint U T h)) :=
  sampling_limit hU hm h.1.continuous _ (fun t => test_ae U (section_test h t)) (joint_ae U T h)

/-- On a bounded spatial set, each spatial derivative of the smooth sections sampled
at the later endpoints converges in space-time L² to the corresponding directional
derivative of the smooth compactly supported test as the step tends to zero. -/
public theorem tendsto_sample_partial (hU : Bornology.IsBounded U)
    (hm : Tendsto (fun k => (G k).h) l (𝓝 0)) (h : IsSpaceTimeTestFunction S ψ) (j : Fin n) :
    Tendsto (fun k => (G k).piece fun i => testGrad U (section_test h ((G k).time i)) j)
      l (𝓝 (jointD U T h (EuclideanSpace.single j 1, 0))) := by
  refine sampling_limit hU hm ((h.1.continuous_fderiv (by simp)).clm_apply continuous_const)
    (fun t => testGrad U (section_test h t) j) (fun t => ?_) (jointD_ae _ _ _ _)
  exact (testGrad_ae U (section_test h t) j).trans (.of_forall (section_partial h t j))

end

end MathlibExt.Analysis.PDE.NeumannCylinder.Neumann
