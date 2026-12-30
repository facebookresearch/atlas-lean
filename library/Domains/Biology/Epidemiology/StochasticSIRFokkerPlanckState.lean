/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.StochasticSIRFokkerPlanckControl
public import MathlibExt.Analysis.Domain.BoundedLipschitzDomain

import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.ProjIcc
import MathlibExt.Analysis.Distribution.TestFunctionPartitionOfUnity
import MathlibExt.Analysis.FunctionalAnalysis.BanachSaks
import MathlibExt.Analysis.ODE.GronwallIntegral
import MathlibExt.Analysis.PDE.CylinderSobolev
import MathlibExt.Analysis.PDE.WeakMollification

/-!
# Weak states for the stochastic SIR Fokker–Planck equation

On a bounded Lipschitz domain `Ω ⊆ ℝ²` with `T > 0`, suppose the control is componentwise a.e.
strongly measurable on `(0, T)` and bounded on `[0, T]`, and the jointly `C²` squared intensities
have a uniform positive lower bound on `Ω` along the control on `[0, T]`; then every `L²(Ω)`
initial profile has a no-flux weak state, unique up to spatial a.e. equality at each `t ∈ [0, T]`.
Proposition 2.1 states positivity for unit-mass initial data; here any a.e. nonnegative initial
profile yields a spatially a.e. nonnegative state at each such time, without normalization.

## References

* [C. Parkinson and S. Roy, *A Fokker-Planck Framework for Control of Epidemics*
  (§2, Proposition 2.1)][parkinsonroy2026fokkerplanck].
-/

-- An orthonormal sequence dense in the values and first derivatives of smooth tests.
namespace TrialFamily

noncomputable section

open MeasureTheory Set Topology Filter TopologicalSpace Submodule InnerProductSpace
open scoped Distributions ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)

private abbrev Tests := 𝓓((⊤ : Opens (E 2)), ℝ)
private abbrev L2Ω (D : Set (E 2)) : Type := Lp ℝ 2 (volume.restrict D)
private abbrev JetΩ (D : Set (E 2)) := L2Ω D × (Fin 2 → L2Ω D)

private lemma test_two (D : Set (E 2)) (φ : Tests) : MemLp (φ : E 2 → ℝ) 2 (volume.restrict D) :=
  φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport

private noncomputable def R (D : Set (E 2)) : Tests →ₗ[ℝ] L2Ω D where
  toFun φ := (test_two D φ).toLp _
  map_add' φ ψ := MemLp.toLp_add (test_two D φ) (test_two D ψ)
  map_smul' c φ := MemLp.toLp_const_smul c (test_two D φ)

private noncomputable def dTest (j : Fin 2) : Tests →L[ℝ] Tests :=
  TestFunction.lineDerivCLM ℝ (EuclideanSpace.single j 1)

private lemma dTest_apply (j : Fin 2) (φ : Tests) (x : E 2) : dTest j φ x = partialDeriv j φ x := by
  rw [dTest, TestFunction.lineDerivCLM_apply_of_le (by simp)]
  exact (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv

private noncomputable def J (D : Set (E 2)) : Tests →ₗ[ℝ] JetΩ D :=
  (R D).prod (LinearMap.pi fun j => (R D).comp (dTest j).toLinearMap)

private lemma value_eq (D : Set (E 2)) {φ ψ : Tests} (h : R D φ = R D ψ) :
    (φ : E 2 → ℝ) =ᵐ[volume.restrict D] ψ := by
  have h₁ := (test_two D φ).coeFn_toLp
  have h₂ := (test_two D ψ).coeFn_toLp
  change ⇑(R D φ) =ᵐ[volume.restrict D] φ at h₁
  change ⇑(R D ψ) =ᵐ[volume.restrict D] ψ at h₂
  rw [h] at h₁
  exact h₁.symm.trans h₂

private lemma jet_eq {D : Set (E 2)} (hD : IsOpen D) {φ ψ : Tests} (he : R D φ = R D ψ) :
    J D φ = J D ψ := by
  have h := Measure.eqOn_open_of_ae_eq (value_eq D he) hD φ.continuous.continuousOn
      ψ.continuous.continuousOn
  apply Prod.ext he
  funext j
  apply Lp.ext
  filter_upwards [(test_two D (dTest j φ)).coeFn_toLp, (test_two D (dTest j ψ)).coeFn_toLp,
    ae_restrict_mem (μ := volume) hD.measurableSet] with x hx hy hxD
  change R D (dTest j φ) x = R D (dTest j ψ) x
  change R D (dTest j φ) x = _ at hx
  change R D (dTest j ψ) x = _ at hy
  have hh : (φ : E 2 → ℝ) =ᶠ[𝓝 x] ψ := by filter_upwards [hD.mem_nhds hxD] with y hy using h hy
  rw [hx, hy, dTest_apply, dTest_apply, partialDeriv, hh.fderiv_eq]; rfl

private lemma value_dense (D : Set (E 2)) : Dense ((R D).range : Set (L2Ω D)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff]
  apply eq_bot_iff.mpr
  intro z hz
  rw [Submodule.mem_bot]
  apply Lp.ext
  have hae := ae_eq_zero_of_integral_contDiff_smul_eq_zero ((Lp.memLp z).locallyIntegrable
      (by norm_num))
  have h : ∀ᵐ x ∂volume.restrict D, z x = 0 := by
    apply hae
    intro f hf hc
    let φ : Tests := ⟨f, hf, hc, subset_univ _⟩
    have ho : inner ℝ (R D φ) z = 0 := hz _ ⟨φ, rfl⟩
    rw [← ho, L2.inner_def]
    have hp : ⇑(R D φ) =ᵐ[volume.restrict D] φ := (test_two D φ).coeFn_toLp
    apply integral_congr_ae
    filter_upwards [hp] with x hx
    simp [hx, φ, smul_eq_mul, mul_comm]
  filter_upwards [h, Lp.coeFn_zero ℝ 2 (volume.restrict D)] with x hx hx' using hx.trans hx'.symm

private lemma value_proper {D : Set (E 2)} (hD : IsOpen D) (hb : Bornology.IsBounded D) (hne :
    D.Nonempty) :
    (R D).range ≠ ⊤ := by
  obtain ⟨x₀, hx₀⟩ := hne
  let f := fun x : E 2 => ‖x - x₀‖
  have hf : Continuous f := (continuous_id.sub continuous_const).norm
  have h₂ : MemLp f 2 (volume.restrict D) :=
      (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
    (((hf.pow 2).continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure)
  intro ht
  obtain ⟨ψ, he⟩ := LinearMap.range_eq_top.mp ht (h₂.toLp f)
  have he' : ⇑(R D ψ) =ᵐ[volume.restrict D] ψ := (test_two D ψ).coeFn_toLp
  rw [he] at he'
  have eqD := Measure.eqOn_open_of_ae_eq (he'.symm.trans h₂.coeFn_toLp) hD ψ.continuous.continuousOn
      hf.continuousOn
  have hn : (ψ : E 2 → ℝ) =ᶠ[𝓝 x₀] f := by filter_upwards [hD.mem_nhds hx₀] with y hy using eqD hy
  have hd := hn.differentiableAt_iff.mp (ψ.contDiff.differentiable (by simp) x₀)
  have htr : DifferentiableAt ℝ (fun x : E 2 => x + x₀) 0 := differentiableAt_id.add_const _
  apply not_differentiableAt_norm_zero (E 2)
  have hd' : DifferentiableAt ℝ f (0 + x₀) := by simpa only [zero_add] using hd
  simpa [Function.comp_def, f] using hd'.comp (0 : E 2) htr

private lemma dense_test_sequence (D : Set (E 2)) : ∃ a : ℕ → Tests,
    ∀ p : Tests, J D p ∈ closure (range (fun n => J D (a n))) := by
  classical
  have hne : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have hsep : SecondCountableTopology (Lp ℝ 2 (volume.restrict D)) := inferInstance
  have hjet : SecondCountableTopology (JetΩ D) := inferInstanceAs (SecondCountableTopology
      (L2Ω D × (Fin 2 → L2Ω D)))
  let S : Set (JetΩ D) := range (J D)
  have hS : Nonempty S := ⟨⟨_, mem_range_self (0 : Tests)⟩⟩
  obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq S
  choose a ha using fun n => (s n).property
  refine ⟨a, fun p => ?_⟩
  have h := closure_subtype.mp (hs (⟨J D p, p, rfl⟩ : S))
  simpa only [← range_comp, Function.comp_def, ← ha] using h

private lemma value_sequence_dense (D : Set (E 2)) {a : ℕ → Tests}
    (ha : ∀ p : Tests, J D p ∈ closure (range (fun n => J D (a n)))) :
    Dense (span ℝ (range (fun n => R D (a n))) : Set (L2Ω D)) := by
  have hsubset : ((R D).range : Set (L2Ω D)) ⊆ closure (range (fun n => R D (a n))) := by
    rintro _ ⟨p, rfl⟩
    have h := mem_closure_image continuous_fst.continuousAt (ha p)
    have hf (q : Tests) : (J D q).1 = R D q := rfl
    simpa only [← range_comp, Function.comp_def, hf] using h
  exact fun y => ((closure_minimal hsubset isClosed_closure).trans (closure_mono subset_span))
      (value_dense D y)

private lemma lift_span {D : Set (E 2)} (hD : IsOpen D) {p : Tests} {ι : Type*} (e : ι → Tests)
    (hp : R D p ∈ span ℝ (range (fun i => R D (e i)))) : J D p ∈ span ℝ (range (fun i => J D
        (e i))) := by
  have hL : (span ℝ (range e)).map (R D) = span ℝ (range (fun i => R D (e i))) := by
    rw [Submodule.map_span, ← range_comp]; rfl
  obtain ⟨q, hq, he⟩ := hL.symm ▸ hp
  rw [← jet_eq hD he]
  simpa only [← range_comp, Function.comp_def] using Submodule.apply_mem_span_image_of_mem_span
      (J D) hq

private theorem trial_sequence {D : Set (E 2)} (hD : IsOpen D) (hb : Bornology.IsBounded D) (hne :
    D.Nonempty) :
    ∃ e : ℕ → Tests, Orthonormal ℝ (fun k => R D (e k)) ∧ Dense (span ℝ (range (fun k => R D
        (e k))) : Set (L2Ω D)) ∧
      ∀ p : Tests, J D p ∈ (span ℝ (range (fun k => J D (e k)))).topologicalClosure := by
  classical
  obtain ⟨a, ha⟩ := dense_test_sequence D
  let f n := R D (a n)
  let v := gramSchmidtNormed ℝ f
  let I := {n : ℕ // v n ≠ 0}
  let v' : I → L2Ω D := fun i => v i.val
  have hspan : span ℝ (range v') = span ℝ (range f) := by
    rw [← span_gramSchmidt ℝ f, ← span_gramSchmidtNormed_range]
    change span ℝ (range v') = span ℝ (range v)
    have hvsub : range v' ⊆ range v := by rintro _ ⟨i, rfl⟩; exact ⟨i.val, rfl⟩
    apply le_antisymm (span_mono hvsub)
    apply span_le.mpr
    rintro _ ⟨n, rfl⟩
    by_cases h : v n = 0
    · rw [h]; exact zero_mem _
    · exact subset_span ⟨⟨n, h⟩, rfl⟩
  have hincl : span ℝ (range f) ≤ (R D).range := span_le.mpr (fun _ ⟨n, hn⟩ => ⟨a n, hn⟩)
  have htot : Dense (span ℝ (range v') : Set (L2Ω D)) := hspan ▸ value_sequence_dense D ha
  have hI : Infinite I := by
    by_contra! h
    have hfin : FiniteDimensional ℝ (span ℝ (range v')) := FiniteDimensional.span_of_finite ℝ
        (finite_range v')
    have hclosed := Submodule.isClosed_of_finiteDimensional (span ℝ (range v'))
    have hall := hclosed.closure_eq.symm.trans htot.closure_eq
    apply value_proper hD hb hne
    apply eq_top_iff.mpr
    intro y _
    apply hincl
    rw [← hspan]; change y ∈ (span ℝ (range v') : Set (L2Ω D)); rw [hall]; trivial
  let d : ℕ ≃ I := (nonempty_equiv_of_countable.some : I ≃ ℕ).symm
  have hsur : range (v' ∘ d) = range v' := d.surjective.range_comp _
  have hm (k : ℕ) : v' (d k) ∈ (R D).range := hincl (hspan ▸ (subset_span (mem_range_self (d k))))
  choose e he using hm
  have heq : (fun k => R D (e k)) = v' ∘ d := funext he
  have hv' : Orthonormal ℝ v' := gramSchmidtNormed_orthonormal' f
  refine ⟨e, heq ▸ hv'.comp d d.injective, ?_, ?_⟩
  · rw [heq, hsur]; exact htot
  · intro p
    apply closure_minimal (t := (span ℝ (range (fun k => J D (e k)))).topologicalClosure) _
      (span ℝ (range (fun k => J D (e k)))).isClosed_topologicalClosure (ha p)
    rintro _ ⟨n, rfl⟩
    apply (span ℝ (range (fun k => J D (e k)))).le_topologicalClosure
    apply lift_span hD e
    rw [heq, hsur, hspan]; exact subset_span (mem_range_self n)

end
end TrialFamily

-- One-sided mollification up to the boundary and the negative-part chain rule.
namespace SpatialDensity

open MeasureTheory Set Metric Filter ContinuousLinearMap Function
open scoped ENNReal NNReal Topology ContDiff Convolution
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
  (E partialDeriv mixedDeriv)
open MathlibExt.Analysis.PDE.CylinderSobolev
open MathlibExt.Analysis.Domain.BoundedLipschitzDomain (IsBoundedLipschitzDomain)
open MathlibExt.Analysis.PDE.WeakMollification
  (finite_cone_cover inward_kernel inward_kernel_properties inward_kernel_supported scale_sequence
    smooth_tendsto smooth_weak_mollification unit_mass_in_ball)

private lemma mixed_first (j : Fin 2) (v : E 2 → ℝ) :
    mixedDeriv (Pi.single j 1) v = partialDeriv j v := by
  fin_cases j <;> simp [mixedDeriv, List.finRange_succ, Pi.single_apply]

private lemma restrict_local_approx {S D : Set (E 2)} (hS : MeasurableSet S) (hSD : S ⊆ D)
    {u : E 2 → ℝ} {v w : ℕ → E 2 → ℝ} (hv : ∀ n, EqOn (v n) (w n) S)
    (hw : Tendsto (fun n => eLpNorm (w n - D.indicator u) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (v n - u) 2 (volume.restrict S)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hw
      (Eventually.of_forall fun _ => zero_le)
  apply Eventually.of_forall
  intro n
  have he : v n - u =ᵐ[volume.restrict S] w n - D.indicator u := by
    filter_upwards [ae_restrict_mem (μ := volume) hS] with x hx
    simp only [Pi.sub_apply, hv n hx, indicator_of_mem (hSD hx)]
  rw [eLpNorm_congr_ae he]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

private lemma local_first_approx {D U : Set (E 2)} (hD : IsOpen D) (hU : IsOpen U)
    {a : E 2} {δ : ℝ} (hδ : 0 < δ)
    (hcone : ∀ x ∈ closure D ∩ U, ∀ w ∈ ball a δ, ∀ t ∈ Ioc (0 : ℝ) 1, x + t • w ∈ D)
    {u : E 2 → ℝ} {g : Fin 2 → E 2 → ℝ} (hu : MemLp u 2 (volume.restrict D))
    (hg : ∀ j, MemLp (g j) 2 (volume.restrict D)) (hd : ∀ j, IsWeakDerivOn D (Pi.single j 1) u
        (g j)) :
    ∃ v : ℕ → E 2 → ℝ, (∀ n, ContDiff ℝ ∞ (v n)) ∧
      Tendsto (fun n => eLpNorm (v n - u) 2 (volume.restrict D)) atTop (𝓝 0) ∧
      ∀ j, Tendsto (fun n => eLpNorm (partialDeriv j (v n) - g j) 2 (volume.restrict (D ∩ U))) atTop
          (𝓝 0) := by
  obtain ⟨ψ, hψ, hcs, hpos, hunit, hsp⟩ := unit_mass_in_ball a hδ
  let e (n : ℕ) := ((n : ℝ) + 2)⁻¹
  let S (f : E 2 → ℝ) n := D.indicator f ⋆[lsmul ℝ ℝ] inward_kernel ψ (e n)
  have hK n := inward_kernel_properties hψ hcs hpos hunit (scale_sequence.1 n).1
  have hF {f : E 2 → ℝ} (hf : MemLp f 2 (volume.restrict D)) : MemLp (D.indicator f) 2 volume :=
    (memLp_indicator_iff_restrict hD.measurableSet.nullMeasurableSet).mpr hf
  have hlim {f : E 2 → ℝ} (hf : MemLp f 2 (volume.restrict D)) :
      Tendsto (fun n => eLpNorm (S f n - D.indicator f) 2 volume) atTop (𝓝 0) :=
    (smooth_tendsto (by norm_num) (by norm_num) (hF hf) hψ hcs hpos hunit hsp).comp scale_sequence.2
  refine ⟨S u, fun n => (hK n).2.1.contDiff_convolution_right _ ((hF hu).locallyIntegrable
      (by norm_num)) (hK n).1,
    restrict_local_approx hD.measurableSet Subset.rfl (fun _ _ _ => rfl) (hlim hu), fun j => ?_⟩
  apply restrict_local_approx (hD.measurableSet.inter hU.measurableSet) inter_subset_left _ (hlim
      (hg j))
  intro n x hx
  rw [← mixed_first]
  exact smooth_weak_mollification hD (by norm_num) hu (hd j) (hK n).1 (hK n).2.1 x
    (inward_kernel_supported (scale_sequence.1 n).1 (fun w hw => hcone x ⟨subset_closure hx.1,
        hx.2⟩ w hw
      (e n) ⟨(scale_sequence.1 n).1, (scale_sequence.1 n).2.trans (by norm_num)⟩) hsp)

private abbrev Vanish (D : Set (E 2)) (v : ℕ → E 2 → ℝ) :=
  Tendsto (fun n => eLpNorm (v n) 2 (volume.restrict D)) atTop (𝓝 0)

private lemma vanish_mul {D : Set (E 2)} {v : ℕ → E 2 → ℝ} (hv : Vanish D v) {χ : E 2 → ℝ}
    (hc : Continuous χ) (hs : HasCompactSupport χ) : Vanish D (fun n => χ * v n) := by
  have hχ := hc.memLp_top_of_hasCompactSupport hs (volume.restrict D)
  have h := ENNReal.Tendsto.const_mul hv (a := eLpNorm χ ⊤ (volume.restrict D)) (Or.inr hχ.ne)
  rw [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ => zero_le)
    (Eventually.of_forall fun n => eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm_of_pos 2 (by norm_num)
        (φ := χ) (f := v n))

private lemma vanish_cutoff {D U : Set (E 2)} (hU : MeasurableSet U) {v : ℕ → E 2 → ℝ}
    (hv : Vanish (D ∩ U) v) {χ : E 2 → ℝ} (hc : Continuous χ) (hs : HasCompactSupport χ)
    (hsU : tsupport χ ⊆ U) : Vanish D (fun n => χ * v n) := by
  have he (n) : χ * v n = χ * U.indicator (v n) := by
    funext x
    by_cases hx : x ∈ U
    · simp [hx]
    · simp [hx, image_eq_zero_of_notMem_tsupport (fun h => hx (hsU h))]
  simp_rw [he]
  apply vanish_mul _ hc hs
  simpa only [Vanish, eLpNorm_indicator_eq_eLpNorm_restrict hU.nullMeasurableSet,
    Measure.restrict_restrict hU, inter_comm U D] using! hv

private lemma vanish_add {D : Set (E 2)} {v w : ℕ → E 2 → ℝ} (hv : Vanish D v) (hw : Vanish D w) :
    Vanish D (fun n => v n + w n) := by
  have h := hv.add hw
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ => zero_le)
    (Eventually.of_forall fun _ => eLpNorm_add_le (by norm_num))

private lemma vanish_sum {ι : Type*} [Fintype ι] {D : Set (E 2)} {v : ι → ℕ → E 2 → ℝ}
    (hv : ∀ i, Vanish D (v i)) : Vanish D (fun n => ∑ i, v i n) := by
  have h := tendsto_finsetSum Finset.univ (fun i _ => hv i)
  simp only [Finset.sum_const_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ => zero_le)
    (Eventually.of_forall fun _ => eLpNorm_sum_le (by norm_num))

private lemma vanish_congr {D : Set (E 2)} (hD : MeasurableSet D) {v w : ℕ → E 2 → ℝ} (hv :
    Vanish D v)
    (he : ∀ n, EqOn (w n) (v n) D) : Vanish D w := by
  have hn n := eLpNorm_congr_ae (p := 2) (ae_restrict_of_forall_mem (μ :=
      volume) hD (fun _ hx => he n hx))
  simpa only [Vanish, hn] using! hv

private lemma pd_sum {ι : Type*} [Fintype ι] (j : Fin 2) {v : ι → E 2 → ℝ}
    (hv : ∀ i, ContDiff ℝ ∞ (v i)) (x : E 2) :
    partialDeriv j (fun y => ∑ i, v i y) x = ∑ i, partialDeriv j (v i) x := by
  simp only [partialDeriv, fderiv_fun_sum (fun i _ => (hv i).differentiable (by simp) x), sum_apply]

private lemma pd_mul (j : Fin 2) {v w : E 2 → ℝ} (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (x :
    E 2) :
    partialDeriv j (fun y => v y * w y) x = partialDeriv j v x * w x + v x * partialDeriv j w x :=
        by
  simp only [partialDeriv, fderiv_fun_mul (hv.differentiable (by simp) x) (hw.differentiable
      (by simp) x),
    add_apply, smul_apply, smul_eq_mul]; ring

private lemma partition_deriv_sum {ι : Type*} [Fintype ι] {χ : ι → E 2 → ℝ} (hc :
    ∀ i, ContDiff ℝ ∞ (χ i))
    {D : Set (E 2)} (hD : IsOpen D) (hχ : ∀ x ∈ D, ∑ i, χ i x = 1) (j : Fin 2)
        {x : E 2} (hx : x ∈ D) :
    ∑ i, partialDeriv j (χ i) x = 0 := by
  have he : (fun y => ∑ i, χ i y) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [hD.mem_nhds hx] with y hy using hχ y hy
  rw [← pd_sum j hc, partialDeriv, he.fderiv_eq]
  simp

open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open MathlibExt.Analysis.Distribution.TestFunctionPartitionOfUnityWanted
    (testFunction_partitionOfUnity)

private theorem smooth_tests_dense_h1 {D : Set (E 2)} (hD : IsBoundedLipschitzDomain D)
    {u : E 2 → ℝ} {g : Fin 2 → E 2 → ℝ} (hu : MemLp u 2 (volume.restrict D))
    (hg : ∀ j, MemLp (g j) 2 (volume.restrict D)) (hd : ∀ j, IsWeakDerivOn D (Pi.single j 1) u
        (g j)) :
    ∃ v : ℕ → E 2 → ℝ, (∀ n, IsTestFunctionOn univ (v n)) ∧
      Vanish D (fun n => v n - u) ∧ ∀ j, Vanish D (fun n => partialDeriv j (v n) - g j) := by
  classical
  obtain ⟨I, ρ, a, δ, hcover, hcone⟩ := finite_cone_cover hD
  let U (i : I) : TopologicalSpace.Opens (E 2) := ⟨ball (i.val : E 2) (ρ i), isOpen_ball⟩
  have hcov : closure D ⊆ ⋃ i : I, (U i : Set (E 2)) := by
    intro x hx
    obtain ⟨b, hb⟩ := mem_iUnion.mp (hcover hx)
    obtain ⟨hi, hxb⟩ := mem_iUnion.mp hb
    exact mem_iUnion.mpr ⟨⟨b, hi⟩, hxb⟩
  obtain ⟨χ, _, hχsp, hχ⟩ := testFunction_partitionOfUnity hD.2.1.isCompact_closure hcov
  have hlocal (i : I) := local_first_approx hD.1 (U i).isOpen (hcone i i.2).2.1
      (hcone i i.2).2.2 hu hg hd
  choose v hv hval hgrad using hlocal
  let w (n : ℕ) (x : E 2) := ∑ i : I, χ i x * v i n x
  have hwcs (n : ℕ) (S : Finset I) : HasCompactSupport (fun x => ∑ i ∈ S, χ i x * v i n x) := by
    induction S using Finset.induction_on with
    | empty => simp [HasCompactSupport, tsupport, support]
    | insert i S hi ih =>
      simp only [Finset.sum_insert hi]
      exact (χ i).hasCompactSupport.mul_right.add ih
  have hvw n : IsTestFunctionOn univ (w n) :=
      ⟨ContDiff.sum (fun i _ => (χ i).contDiff.mul (hv i n)),
    hwcs n Finset.univ, subset_univ _⟩
  refine ⟨w, hvw, ?_, fun j => ?_⟩
  · have h := vanish_sum (fun i => vanish_mul (hval i) (χ i).continuous (χ i).hasCompactSupport)
    apply vanish_congr hD.1.measurableSet h
    intro n x hx
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.mul_apply, w, mul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_mul,
      hχ x (subset_closure hx), one_mul]
  · have h (i : I) := vanish_add
      (vanish_mul (hval i) (((χ i).contDiff.continuous_fderiv (by simp)).clm_apply
        (continuous_const (y := EuclideanSpace.single j (1 : ℝ))))
            ((χ i).hasCompactSupport.fderiv_apply ℝ _))
      (vanish_cutoff (U i).isOpen.measurableSet (hgrad i j) (χ i).continuous (χ i).hasCompactSupport
          (hχsp i))
    apply vanish_congr hD.1.measurableSet (vanish_sum h)
    intro n x hx
    have hzero := partition_deriv_sum (fun i => (χ i).contDiff) hD.1 (fun y hy => hχ y
        (subset_closure hy)) j hx
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.add_apply, Pi.mul_apply]
    change partialDeriv j (fun y => ∑ i : I, χ i y * v i n y) x - g j x =
      ∑ i : I, (partialDeriv j (χ i) x * (v i n x - u x) + χ i x * (partialDeriv j
          (v i n) x - g j x))
    simp only [pd_sum j (fun i => (χ i).contDiff.mul (hv i n)), fun i => pd_mul j (χ i).contDiff
        (hv i n) x,
      mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hzero,
          hχ x (subset_closure hx)]
    ring

private lemma l2_tendsto_pair {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a g : X → ℝ} {v : ℕ → X → ℝ} (ha : MemLp a 2 μ) (hg : MemLp g 2 μ) (hv : ∀ n, MemLp (v n) 2 μ)
    (h : Tendsto (fun n => eLpNorm (v n - g) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, a x * v n x ∂μ) atTop (𝓝 (∫ x, a x * g x ∂μ)) := by
  have h' : Tendsto (fun n => (hv n).toLp (v n)) atTop (𝓝 (hg.toLp g)) := by
    simpa only [tendsto_iff_edist_tendsto_0, Lp.edist_toLp_toLp] using! h
  have eqn {v : X → ℝ} (h : MemLp v 2 μ) : inner ℝ (ha.toLp a) (h.toLp v) = ∫ x, a x * v x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ha.coeFn_toLp, h.coeFn_toLp] with x hx h'x
    simp [hx, h'x, mul_comm]
  simpa only [eqn] using (tendsto_const_nhds (x := ha.toLp a)).inner (𝕜 := ℝ) h'

private lemma dominated_l2_zero {X : Type*} [MeasurableSpace X] {μ : Measure X} {d : ℕ → X → ℝ} {b :
    X → ℝ}
    (hb : MemLp b 2 μ) (hd : ∀ n, AEStronglyMeasurable (d n) μ)
    (hbound : ∀ n, ∀ᵐ x ∂μ, |d n x| ≤ |b x|) (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => d n x) atTop
        (𝓝 0)) :
    Tendsto (fun n => eLpNorm (d n) 2 μ) atTop (𝓝 0) := by
  have hdn n : MemLp (d n) 2 μ := hb.mono (hd n) (hbound n)
  have hI := tendsto_integral_of_dominated_convergence (μ := μ) (F := fun n x => d n x ^ 2)
    (f := fun _ => (0 : ℝ)) (fun x => b x ^ 2) (fun n => (hd n).pow 2) hb.integrable_sq
    (fun n => (hbound n).mono fun x hx => by simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2)
    (hlim.mono fun x hx => by simpa using hx.pow 2)
  have he n : (∫ x, d n x ^ 2 ∂μ) = ‖(hdn n).toLp _‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hdn n).coeFn_toLp] with x hx
    simp [hx, sq]
  simp only [he, integral_zero] at hI
  have hnorm : Tendsto (fun n => ‖(hdn n).toLp (d n)‖) atTop (𝓝 0) := by simpa using hI.sqrt
  simpa only [Function.comp_def, Lp.norm_toLp, ENNReal.ofReal_toReal (hdn _).ne,
      ENNReal.ofReal_zero] using
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hnorm

private lemma vanish_of_bound {D : Set (E 2)} {a b : ℕ → E 2 → ℝ} {K : ℝ}
    (hb : Vanish D b) (hm : ∀ n, AEStronglyMeasurable (a n) (volume.restrict D))
    (h : ∀ n x, ‖a n x‖ ≤ K * ‖b n x‖) : Vanish D a := by
  have h' := ENNReal.Tendsto.const_mul hb (a := ENNReal.ofReal K) (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h'
      (Eventually.of_forall fun _ => zero_le)
    (Eventually.of_forall fun n => eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hm n) (ae_of_all _ (h n)) _)

private lemma weak_first_iff {D : Set (E 2)} {v d : E 2 → ℝ} (hv : MemLp v 2 (volume.restrict D))
    (hd : MemLp d 2 (volume.restrict D)) (j : Fin 2) : IsWeakDerivOn D (Pi.single j 1) v d ↔
    ∀ ψ : E 2 → ℝ, IsTestFunctionOn D ψ → (∫ x in D, v x * partialDeriv j ψ x) = -∫ x in D,
        d x * ψ x := by
  simp only [IsWeakDerivOn, locallyIntegrableOn_of_locallyIntegrable_restrict (hv.locallyIntegrable
      (by norm_num)),
    locallyIntegrableOn_of_locallyIntegrable_restrict (hd.locallyIntegrable (by norm_num)),
        true_and,
    mixed_first, Finset.sum_pi_single', Finset.mem_univ, ite_true, pow_one, neg_one_mul]

private lemma graph_closed {D : Set (E 2)} {v d : E 2 → ℝ} {vn dn : ℕ → E 2 → ℝ}
    (hv : MemLp v 2 (volume.restrict D)) (hd : MemLp d 2 (volume.restrict D))
    (hvn : ∀ n, MemLp (vn n) 2 (volume.restrict D)) (hdn : ∀ n, MemLp (dn n) 2 (volume.restrict D))
    (hlv : Vanish D (fun n => vn n - v)) (hld : Vanish D (fun n => dn n - d)) (j : Fin 2)
    (hwd : ∀ n ψ, IsTestFunctionOn D ψ → (∫ x in D, vn n x * partialDeriv j ψ x) = -∫ x in D,
        dn n x * ψ x) :
    IsWeakDerivOn D (Pi.single j 1) v d := by
  apply (weak_first_iff hv hd j).mpr
  intro ψ hψ
  have hp : MemLp ψ 2 (volume.restrict D) := hψ.1.continuous.memLp_of_hasCompactSupport hψ.2.1
  have hdp : MemLp (partialDeriv j ψ) 2 (volume.restrict D) :=
    ((hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hψ.2.1.fderiv_apply ℝ (EuclideanSpace.single j 1))
  have h₁ := l2_tendsto_pair hdp hv hvn hlv
  have h₂ := (l2_tendsto_pair hp hd hdn hld).neg
  simp only [mul_comm (partialDeriv j ψ _) _] at h₁
  simp only [mul_comm (ψ _) _] at h₂
  exact tendsto_nhds_unique (h₁.congr' (Eventually.of_forall fun n => hwd n ψ hψ)) h₂

private lemma c1_ibp {Ω : Set (E 2)} {v ψ : E 2 → ℝ} (hv : ContDiff ℝ 1 v)
    (hψ : IsTestFunctionOn Ω ψ) (k : Fin 2) : (∫ x in Ω, v x * partialDeriv k ψ x) =
      -(∫ x in Ω, partialDeriv k v x * ψ x) := by
  have hn (x) (hx : x ∉ Ω) : x ∉ tsupport ψ := fun h => hx (hψ.2.2 h)
  have h1 (x) (hx : x ∉ Ω) : v x * partialDeriv k ψ x = 0 := by
    simp [partialDeriv, fderiv_of_notMem_tsupport ℝ (hn x hx)]
  have h2 (x) (hx : x ∉ Ω) : partialDeriv k v x * ψ x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (hn x hx), mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h1,
      setIntegral_eq_integral_of_forall_compl_eq_zero h2]
  have hvc : Continuous (partialDeriv k v) :=
      (hv.continuous_fderiv (by simp)).clm_apply continuous_const
  have hψc : Continuous (partialDeriv k ψ) :=
      (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hvc.mul hψ.1.continuous).integrable_of_hasCompactSupport hψ.2.1.mul_left)
    ((hv.continuous.mul hψc).integrable_of_hasCompactSupport (hψ.2.1.fderiv_apply (𝕜 :=
        ℝ) _).mul_left)
    ((hv.continuous.mul hψ.1.continuous).integrable_of_hasCompactSupport hψ.2.1.mul_left)
    (fun x _ => hv.differentiable (by simp) x) (fun x _ => hψ.1.differentiable (by simp) x)

private lemma bounded_products {D : Set (E 2)} {v : ℕ → E 2 → ℝ} {u : E 2 → ℝ}
    {b : ℕ → E 2 → ℝ} {c : E 2 → ℝ} {K : ℝ≥0} (hv : ∀ n, MemLp (v n) 2 (volume.restrict D))
    (hu : MemLp u 2 (volume.restrict D)) (hconv : Vanish D (fun n => v n - u))
    (hb : ∀ n, AEStronglyMeasurable (b n) (volume.restrict D)) (hc : AEStronglyMeasurable c
        (volume.restrict D))
    (hB : ∀ n x, |b n x| ≤ K) (hC : ∀ x, |c x| ≤ K)
    (hbc : ∀ᵐ x ∂volume.restrict D, Tendsto (fun n => b n x) atTop (𝓝 (c x))) :
    Vanish D (fun n x => b n x * v n x - c x * u x) := by
  have h₁ : Vanish D (fun n x => b n x * (v n x - u x)) := by
    apply vanish_of_bound (K := (K : ℝ)) hconv
    · intro n; exact (hb n).mul ((hv n).aestronglyMeasurable.sub hu.aestronglyMeasurable)
    · intro n x; exact (norm_mul ..).trans_le (mul_le_mul_of_nonneg_right (hB n x) (norm_nonneg _))
  have h₂ : Vanish D (fun n x => (b n x - c x) * u x) := by
    apply dominated_l2_zero (hu.const_mul (K + K : ℝ))
    · intro n; exact ((hb n).sub hc).mul hu.aestronglyMeasurable
    · intro n; apply Eventually.of_forall; intro x
      have h := (abs_sub (b n x) (c x)).trans (add_le_add (hB n x) (hC x))
      simpa only [abs_mul, abs_of_nonneg (show 0 ≤ (K : ℝ) + K by positivity)] using
        mul_le_mul_of_nonneg_right h (abs_nonneg (u x))
    · filter_upwards [hbc] with x hx
      simpa using (hx.sub_const (c x)).mul_const (u x)
  have h := vanish_add h₁ h₂
  convert h using 2 with n
  funext x; simp only [Pi.add_apply]; ring

private theorem h1_chain_rule {D : Set (E 2)} (hD : IsBoundedLipschitzDomain D)
    {u : E 2 → ℝ} {g : Fin 2 → E 2 → ℝ} (hu : MemLp u 2 (volume.restrict D))
    (hg : ∀ j, MemLp (g j) 2 (volume.restrict D)) (hd : ∀ j, IsWeakDerivOn D (Pi.single j 1) u
        (g j))
    {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) (h0 : G 0 = 0) {K : ℝ≥0} (hK : LipschitzWith K G) :
    MemLp (G ∘ u) 2 (volume.restrict D) ∧ ∀ j, MemLp (fun x => deriv G (u x) * g j x) 2
        (volume.restrict D) ∧
      IsWeakDerivOn D (Pi.single j 1) (G ∘ u) (fun x => deriv G (u x) * g j x) := by
  obtain ⟨v, hv, hval, hgrad⟩ := smooth_tests_dense_h1 hD hu hg hd
  have hv₂ n : MemLp (v n) 2 (volume.restrict D) :=
      (hv n).1.continuous.memLp_of_hasCompactSupport (hv n).2.1
  have hd₂ n j : MemLp (partialDeriv j (v n)) 2 (volume.restrict D) :=
    (((hv n).1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((hv n).2.1.fderiv_apply ℝ (EuclideanSpace.single j 1))
  have hbd (x : ℝ) : |deriv G x| ≤ K := norm_deriv_le_of_lipschitz hK
  have htop {w : E 2 → ℝ} (hw : MemLp w 2 (volume.restrict D)) :
      MemLp (fun x => deriv G (w x)) ⊤ (volume.restrict D) := memLp_top_of_bound
    (hG.continuous_deriv_one.comp_aestronglyMeasurable hw.aestronglyMeasurable) K
        (ae_of_all _ fun x => hbd _)
  obtain ⟨p, hp, hpt⟩ := (tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (by norm_num :
      (2 : ℝ≥0∞) ≠ 0)
    (by norm_num) hval).exists_seq_tendsto_ae
  have hval' : Vanish D (fun n => (G ∘ v (p n)) - (G ∘ u)) := by
    apply vanish_of_bound (K := (K : ℝ)) (hval.comp hp.tendsto_atTop)
    · intro n; exact (hK.comp_memLp h0 (hv₂ _)).aestronglyMeasurable.sub
          (hK.comp_memLp h0 hu).aestronglyMeasurable
    · intro n x; simpa only [dist_eq_norm, Pi.sub_apply, Function.comp_apply] using hK.dist_le_mul
          (v (p n) x) (u x)
  refine ⟨hK.comp_memLp h0 hu, fun j => ⟨(htop hu).fun_mul (hg j), ?_⟩⟩
  have hder := bounded_products (K := K) (fun n => hd₂ (p n) j) (hg j)
      ((hgrad j).comp hp.tendsto_atTop)
    (fun n => (htop (hv₂ (p n))).aestronglyMeasurable) (htop hu).aestronglyMeasurable
    (fun n x => hbd (v (p n) x)) (fun x => hbd (u x))
        (hpt.mono fun x hx => hG.continuous_deriv_one.continuousAt.tendsto.comp hx)
  apply graph_closed (hK.comp_memLp h0 hu) ((htop hu).fun_mul (hg j)) (fun n => hK.comp_memLp h0
      (hv₂ (p n)))
    (fun n => (htop (hv₂ (p n))).fun_mul (hd₂ (p n) j)) hval' hder j
  intro n ψ hψ
  rw [c1_ibp (hG.comp ((hv (p n)).1.of_le (by simp))) hψ j]
  have hchain (x : E 2) : partialDeriv j (G ∘ v (p n)) x = deriv G (v (p n) x) * partialDeriv j
      (v (p n)) x := by
    have h := ((hG.differentiable_one _).hasDerivAt).comp_hasFDerivAt x (((hv
        (p n)).1.differentiable (by simp) x).hasFDerivAt)
    simp only [partialDeriv, h.fderiv, smul_apply, smul_eq_mul]
  simp_rw [hchain]

private noncomputable def negSlope (n : ℕ) (s : ℝ) := -(max 0 (min 1 (-(n : ℝ) * s)))
private noncomputable def negCurve (n : ℕ) (s : ℝ) := ∫ r in (0 : ℝ)..s, negSlope n r

private lemma negSlope_cont (n : ℕ) : Continuous (negSlope n) := by unfold negSlope; fun_prop
private lemma negSlope_bound (n : ℕ) (s : ℝ) : |negSlope n s| ≤ 1 := by
  rw [negSlope, abs_neg, abs_of_nonneg (le_max_left (0 : ℝ) _)]
  exact max_le zero_le_one (min_le_left _ _)
private lemma negSlope_limit (s : ℝ) : Tendsto (fun n => negSlope n s) atTop (𝓝
    (if s < 0 then - 1 else 0)) := by
  by_cases hs : s < 0
  · have h := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (neg_pos.mpr hs)
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [h.eventually (eventually_ge_atTop 1)] with n hn
    rw [negSlope, show - (n : ℝ) * s = (n : ℝ) * -s by ring, min_eq_left hn,
        max_eq_right zero_le_one, ite_eq_left hs]
  · apply tendsto_nhds_of_eventually_eq
    filter_upwards with n
    have hn : -(n : ℝ) * s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by simp) (le_of_not_gt hs)
    rw [negSlope, max_eq_left ((min_le_right _ _).trans hn), neg_zero, ite_eq_right hs]

private lemma negCurve_deriv (n : ℕ) (s : ℝ) : HasDerivAt (negCurve n) (negSlope n s) s :=
  intervalIntegral.integral_hasDerivAt_right ((negSlope_cont n).intervalIntegrable 0 s)
    (negSlope_cont n).aestronglyMeasurable.stronglyMeasurableAtFilter (negSlope_cont n).continuousAt
private lemma negCurve_c1 (n : ℕ) : ContDiff ℝ 1 (negCurve n) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun s => (negCurve_deriv n s).differentiableAt, ?_⟩
  simpa only [funext (fun s => (negCurve_deriv n s).deriv)] using negSlope_cont n
private lemma negCurve_lip (n : ℕ) : LipschitzWith 1 (negCurve n) := by
  apply lipschitzWith_of_nnNorm_deriv_le fun s => (negCurve_deriv n s).differentiableAt
  intro s; rw [(negCurve_deriv n s).deriv]; exact_mod_cast negSlope_bound n s

private lemma negCurve_limit (s : ℝ) : Tendsto (fun n => negCurve n s) atTop (𝓝 (max (-s) 0)) := by
  have hd (a b : ℝ) := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioo a b))
    (fun _ => (1 : ℝ)) (fun n => (negSlope_cont n).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ fun x => negSlope_bound n x) (ae_of_all _ negSlope_limit)
  rcases le_total 0 s with hs | hs
  · have he : (∫ x in Ioo 0 s, if x < (0 : ℝ) then (-1 : ℝ) else 0) = 0 := by
      simpa using setIntegral_congr_fun measurableSet_Ioo (g := fun _ =>
          (0 : ℝ)) (fun x hx => ite_eq_right (not_lt.mpr hx.1.le))
    simpa only [negCurve, intervalIntegral.integral_of_le hs, integral_Ioc_eq_integral_Ioo,
      max_eq_right (neg_nonpos.mpr hs), he] using! hd 0 s
  · have he : (∫ x in Ioo s 0, if x < (0 : ℝ) then (-1 : ℝ) else 0) = s := by
      rw [setIntegral_congr_fun measurableSet_Ioo (g := fun _ =>
          (-1 : ℝ)) (fun x hx => ite_eq_left hx.2)]
      simp [Real.volume_real_Ioo_of_le hs]
    simpa only [negCurve, intervalIntegral.integral_of_ge hs, integral_Ioc_eq_integral_Ioo,
      max_eq_left (neg_nonneg.mpr hs), he] using! (hd s 0).neg

private theorem negative_part_h1 {D : Set (E 2)} (hD : IsBoundedLipschitzDomain D)
    {u : E 2 → ℝ} {g : Fin 2 → E 2 → ℝ} (hu : MemLp u 2 (volume.restrict D))
    (hg : ∀ j, MemLp (g j) 2 (volume.restrict D)) (hd : ∀ j, IsWeakDerivOn D (Pi.single j 1) u
        (g j)) :
    MemLp (fun x => max (-u x) 0) 2 (volume.restrict D) ∧ ∀ j,
      MemLp (fun x => if u x < 0 then - g j x else 0) 2 (volume.restrict D) ∧
      IsWeakDerivOn D (Pi.single j 1) (fun x => max (-u x) 0)
          (fun x => if u x < 0 then - g j x else 0) := by
  let μ := volume.restrict D
  let v := fun x => max (-u x) 0
  let b (x : E 2) : ℝ := if u x < 0 then - 1 else 0
  have hvn n := h1_chain_rule hD hu hg hd (negCurve_c1 n) (by simp [negCurve]) (negCurve_lip n)
  have habs (s : ℝ) : |max (-s) 0| ≤ |s| := by
    rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (neg_le_abs _) (abs_nonneg _)
  have hv : MemLp v 2 μ := hu.mono ((continuous_neg.max (continuous_const (y :=
      (0 : ℝ)))).comp_aestronglyMeasurable
    hu.aestronglyMeasurable) (ae_of_all _ fun x => habs _)
  have hn n (s : ℝ) : |negCurve n s| ≤ |s| := by
    simpa [Real.dist_eq, show negCurve n 0 = 0 by simp [negCurve]] using (negCurve_lip
        n).dist_le_mul s 0
  have hl : Vanish D (fun n => (negCurve n ∘ u) - v) := by
    apply dominated_l2_zero (hu.const_mul 2)
    · intro n; exact (hvn n).1.aestronglyMeasurable.sub hv.aestronglyMeasurable
    · intro n; apply Eventually.of_forall; intro x
      change |negCurve n (u x) - max (-u x) 0| ≤ |2 * u x|
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), two_mul]
      exact (abs_sub ..).trans (add_le_add (hn n _) (habs _))
    · apply Eventually.of_forall; intro x; simpa only [v, Pi.sub_apply, Function.comp_apply,
          sub_self] using (negCurve_limit (u x)).sub_const (v x)
  have hb : AEStronglyMeasurable b μ := by
    have hc : Measurable (fun r : ℝ => if r < 0 then (-1 : ℝ) else 0) :=
      Measurable.ite measurableSet_Iio measurable_const measurable_const
    exact (hc.comp_aemeasurable hu.aemeasurable).aestronglyMeasurable
  have hbb x : |b x| ≤ (1 : ℝ≥0) := by by_cases h : u x < 0 <;> simp [b, h]
  refine ⟨hv, fun j => ?_⟩
  have hG : MemLp (fun x => b x * g j x) 2 μ :=
      (memLp_top_of_bound hb 1 (ae_of_all _ hbb)).fun_mul (hg j)
  have he : (fun x => if u x < 0 then - g j x else 0) = (fun x => b x * g j x) := by
    funext x; by_cases h : u x < 0 <;> simp [b, h]
  rw [he]
  have hm n : AEStronglyMeasurable (fun x => negSlope n (u x)) μ :=
      (negSlope_cont n).comp_aestronglyMeasurable hu.aestronglyMeasurable
  have hD n := (hvn n).2 j
  simp_rw [fun n x => (negCurve_deriv n x).deriv] at hD
  have hl' := bounded_products (v := fun _ => g j) (K := 1) (fun _ => hg j) (hg j)
    (by simp [Vanish]) hm hb (fun n x => negSlope_bound n (u x)) hbb (ae_of_all _ fun x =>
        negSlope_limit (u x))
  refine ⟨hG, graph_closed hv hG (fun n => (hvn n).1) (fun n => (hD n).1) hl hl' j ?_⟩
  exact fun n => (weak_first_iff (hvn n).1 (hD n).1 j).mp (hD n).2

end SpatialDensity

open MeasureTheory Set

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {T M : ℝ} {A : ℝ → V →L[ℝ] V}

-- Solve the measurable coefficient systems in an exponentially weighted sup norm.
private noncomputable def liftCurve (hT : 0 ≤ T) (k : ℝ) (v : C(Icc 0 T, V)) (s : ℝ) : V :=
  Real.exp (k * s) • v (projIcc 0 T hT s)

private lemma liftCurve_continuous (hT : 0 ≤ T) (k : ℝ) (v : C(Icc 0 T, V)) :
    Continuous (liftCurve hT k v) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
    (v.continuous.comp continuous_projIcc)

private lemma lin_integrable (hm : AEStronglyMeasurable A (volume.restrict (Ioo 0 T)))
    (hA : ∀ t ∈ Icc 0 T, ‖A t‖ ≤ M) (v : ℝ → V) (hv : Continuous v) {s : ℝ} (hs : s ∈ Icc 0 T) :
    IntervalIntegrable (fun r => A r (v r)) volume 0 s := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1]
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hv.continuousOn
  have hmeas := isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂ hm
    (hv.aestronglyMeasurable (μ := volume.restrict (Ioo 0 T)))
  have hlarge : IntegrableOn (fun r => A r (v r)) (Ioo 0 T) := by
    refine (integrable_const (M * B)).mono' hmeas ?_
    apply ae_restrict_of_forall_mem measurableSet_Ioo
    intro r hr
    have hr' := Ioo_subset_Icc_self hr
    exact ((A r).le_opNorm _).trans (mul_le_mul (hA r hr') (hB r hr') (norm_nonneg _)
        ((norm_nonneg _).trans (hA r hr')))
  exact hlarge.mono_set (Ioo_subset_Ioo_right hs.2)

private lemma weighted_bound (hT : 0 ≤ T) (hA : ∀ t ∈ Icc 0 T, ‖A t‖ ≤ M)
    {k : ℝ} (hk : M ≤ k / 2) (v w : C(Icc 0 T, V)) (s : Icc 0 T) :
    ‖∫ r in (0 : ℝ)..s, A r (liftCurve hT k v r - liftCurve hT k w r)‖ ≤
      dist v w / 2 * Real.exp (k * s) := by
  let d := dist v w
  calc
    _ ≤ ∫ r in (0 : ℝ)..s, d / 2 * (k * Real.exp (k * r)) := by
      apply intervalIntegral.norm_integral_le_of_norm_le s.2.1 (ae_of_all _ fun r hr => ?_)
        ((by fun_prop : Continuous fun r : ℝ => d / 2 * (k * Real.exp
            (k * r))).intervalIntegrable _ _)
      have hrT : r ∈ Icc 0 T := ⟨hr.1.le, hr.2.trans s.2.2⟩
      apply ((A r).le_opNorm _).trans
      rw [liftCurve, liftCurve, ← smul_sub, norm_smul, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _)]
      have hdist : ‖v (projIcc 0 T hT r) - w (projIcc 0 T hT r)‖ ≤ d := by
        simpa only [← dist_eq_norm] using ContinuousMap.dist_apply_le_dist (f := v) (g :=
            w) (projIcc 0 T hT r)
      calc
        _ ≤ ‖A r‖ * (Real.exp (k * r) * d) := by gcongr
        _ ≤ k / 2 * (Real.exp (k * r) * d) :=
          mul_le_mul_of_nonneg_right ((hA r hrT).trans hk)
              (mul_nonneg (Real.exp_pos _).le dist_nonneg)
        _ = _ := by ring
    _ = d / 2 * (Real.exp (k * s) - 1) := by simp [intervalIntegral.integral_const_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (div_nonneg dist_nonneg (by norm_num))

private noncomputable def stepOp (hT : 0 ≤ T) (hm : AEStronglyMeasurable A (volume.restrict
    (Ioo 0 T)))
    (hA : ∀ t ∈ Icc 0 T, ‖A t‖ ≤ M) (v₀ : V) (k : ℝ) (v : C(Icc 0 T, V)) : C(Icc 0 T, V) where
  toFun s := Real.exp (-(k * s)) • (v₀ + ∫ r in (0 : ℝ)..s, A r (liftCurve hT k v r))
  continuous_toFun := by
    have hi := lin_integrable hm hA _ (liftCurve_continuous hT k v) (s := T) ⟨hT, le_rfl⟩
    have hprim := intervalIntegral.continuousOn_primitive_interval' hi (a := 0) left_mem_uIcc
    rw [uIcc_of_le hT, continuousOn_iff_continuous_domRestrict] at hprim
    exact (by fun_prop : Continuous fun s : Icc 0 T => Real.exp (-(k * s.val))).smul
      (continuous_const.add hprim)

private lemma contracting_step (hT : 0 ≤ T) (hm : AEStronglyMeasurable A (volume.restrict
    (Ioo 0 T)))
    (hA : ∀ t ∈ Icc 0 T, ‖A t‖ ≤ M) (v₀ : V) {k : ℝ} (hk : M ≤ k / 2) :
    ContractingWith (1 / 2) (stepOp hT hm hA v₀ k) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun v w => ?_⟩
  apply (ContinuousMap.dist_le (by positivity)).2
  intro s
  change dist (Real.exp (-(k * s)) • (v₀ + _)) (Real.exp (-(k * s)) • (v₀ + _)) ≤ _
  rw [dist_eq_norm, ← smul_sub, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
    (lin_integrable hm hA _ (liftCurve_continuous hT k v) s.2)
    (lin_integrable hm hA _ (liftCurve_continuous hT k w) s.2)]
  simp_rw [← map_sub]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (-(k * s)) * (dist v w / 2 * Real.exp (k * s)) :=
      mul_le_mul_of_nonneg_left (weighted_bound hT hA hk v w s) (Real.exp_pos _).le
    _ = _ := by rw [Real.exp_neg]; push_cast; field_simp

private theorem measurable_linear_evolution [CompleteSpace V] (hT : 0 ≤ T)
    (hm : AEStronglyMeasurable A (volume.restrict (Ioo 0 T))) (hA : ∀ t ∈ Icc 0 T, ‖A t‖ ≤ M)
    (v₀ : V) : ∃ u : ℝ → V, Continuous u ∧ u 0 = v₀ ∧
      (∀ t ∈ Icc 0 T, u t = v₀ + ∫ r in (0 : ℝ)..t, A r (u r)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), HasDerivAt u (A t (u t)) t := by
  let k := 2 * M + 1
  let S := stepOp hT hm hA v₀ k
  have hS : ContractingWith (1 / 2) S := contracting_step hT hm hA v₀ (by dsimp [k]; linarith)
  let v := hS.fixedPoint S
  let u := liftCurve hT k v
  have hu := liftCurve_continuous hT k v
  have he (t : ℝ) (ht : t ∈ Icc 0 T) : u t = v₀ + ∫ r in (0 : ℝ)..t, A r (u r) := by
    have h := congrArg (fun c : C(Icc 0 T, V) => c ⟨t, ht⟩) hS.fixedPoint_isFixedPt.eq
    change Real.exp (-(k * t)) • (v₀ + ∫ r in (0 : ℝ)..t, A r (u r)) = v ⟨t, ht⟩ at h
    change Real.exp (k * t) • v (projIcc 0 T hT t) = _
    rw [projIcc_of_mem hT ht, ← h, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        one_smul]
  refine ⟨u, hu, by simpa using he 0 ⟨le_rfl, hT⟩, he, ?_⟩
  have hi := lin_integrable hm hA u hu (s := T) ⟨hT, le_rfl⟩
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [hi.ae_hasDerivAt_integral] with t ht ht'
  have hd := (ht (Icc_subset_uIcc (Ioo_subset_Icc_self ht')) 0 left_mem_uIcc).const_add v₀
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht'] with s hs using he s (Ioo_subset_Icc_self hs)

open MeasureTheory Set
open scoped ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.Domain.BoundedLipschitzDomain (IsBoundedLipschitzDomain)
open Domains.Biology.Epidemiology.StochasticSIRFokkerPlanckControl

private theorem state_initial_trace {P : Params} {σsq : E 2 → (Fin 3 → ℝ) → Fin 2 → ℝ}
    {Ω : Set (E 2)} {T : ℝ} {U : ℝ → Fin 3 → ℝ} {f₀ : E 2 → ℝ} {f : ℝ → E 2 → ℝ}
    (hT : 0 ≤ T) (hf : IsStateSolution P σsq Ω T U f₀ f) : f 0 =ᵐ[volume.restrict Ω] f₀ := by
  obtain ⟨hinit, hcont, _, _, _, _, htest⟩ := hf
  have ht : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  apply ae_eq_of_integral_contDiff_smul_eq ((hcont.1 0 ht).1.locallyIntegrable (by norm_num))
    (hinit.locallyIntegrable (by norm_num))
  intro ψ hψ hc
  simpa [smul_eq_mul, mul_comm] using htest ψ ⟨hψ, hc, subset_univ _⟩ 0 ht

private abbrev XW := E 2 × (Fin 3 → ℝ)

private theorem spatial_partial_continuous {a : XW → ℝ} (ha : ContDiff ℝ 2 a) (j : Fin 2) :
    Continuous fun p : XW => partialDeriv j (fun y => a (y, p.2)) p.1 := by
  have he (p : XW) : partialDeriv j (fun y => a (y, p.2)) p.1 =
      fderiv ℝ a p (EuclideanSpace.single j 1, 0) := by
    have hd := ((ha.differentiable (by norm_num)) p).hasFDerivAt.comp p.1
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2)
    exact congrArg (fun L : E 2 →L[ℝ] ℝ => L (EuclideanSpace.single j 1)) hd.fderiv
  simp_rw [he]
  exact (ha.continuous_fderiv_apply (by norm_num)).comp (continuous_id.prodMk continuous_const)

private theorem drift_component_continuous (P : Params) (j : Fin 2) :
    Continuous fun p : XW => drift P p.1 p.2 j := by
  fin_cases j <;> unfold drift <;> fun_prop

private theorem controlled_bound {G : XW → Fin 2 → ℝ} {Ω : Set (E 2)} {C T : ℝ}
    {U : ℝ → Fin 3 → ℝ} (hΩ : Bornology.IsBounded Ω)
    (hUb : ∀ t ∈ Icc 0 T, ∀ i, |U t i| ≤ C) (hG : ∀ j, Continuous fun p => G p j) :
    ∃ M ≥ 0, ∀ t ∈ Icc 0 T, ∀ x ∈ Ω, ∀ j, |G (x, U t) j| ≤ M := by
  let box : Set (Fin 3 → ℝ) := Icc (fun _ => -C) (fun _ => C)
  have hK : IsCompact (closure Ω ×ˢ box) := hΩ.isCompact_closure.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (continuous_pi hG).continuousOn
  refine ⟨max M 0, le_max_right _ _, fun t ht x hx j => ?_⟩
  have hw : U t ∈ box :=
    ⟨fun i => (abs_le.mp (hUb t ht i)).1, fun i => (abs_le.mp (hUb t ht i)).2⟩
  exact (norm_le_pi_norm (G (x, U t)) j).trans
    ((hM (x, U t) ⟨subset_closure hx, hw⟩).trans (le_max_left _ _))

private theorem flux_coordinate_lower {a b c B z r : ℝ} (hc : 0 < c) (ha : c ≤ a)
    (hb : |b| ≤ B) : c / 4 * z ^ 2 - B ^ 2 / c * r ^ 2 ≤ (a * z / 2 + b * r) * z := by
  have hsq : b ^ 2 ≤ B ^ 2 := by simpa using pow_le_pow_left₀ (abs_nonneg b) hb 2
  have hb₂ := mul_le_mul_of_nonneg_right hsq (sq_nonneg r)
  have hlead := mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg z)
  have hcomplete := sq_nonneg (c * z + 2 * b * r)
  apply (mul_le_mul_iff_right₀ hc).mp
  field_simp
  nlinarith [mul_nonneg hc.le hlead]

private theorem flux_garding (P : Params) {σsq : E 2 → (Fin 3 → ℝ) → Fin 2 → ℝ}
    {Ω : Set (E 2)} {T c C : ℝ} {U : ℝ → Fin 3 → ℝ}
    (hΩ : IsBoundedLipschitzDomain Ω)
    (hσ : ∀ j, ContDiff ℝ 2 fun p : XW => σsq p.1 p.2 j) (hc : 0 < c)
    (hUb : ∀ t ∈ Icc 0 T, ∀ i, |U t i| ≤ C)
    (hell : ∀ x ∈ Ω, ∀ t ∈ Icc 0 T, ∀ j, c ≤ σsq x (U t) j) :
    ∃ K ≥ 0, ∀ t ∈ Icc 0 T, ∀ x ∈ Ω, ∀ (r : ℝ) (z : Fin 2 → ℝ),
      c / 4 * (∑ j, z j ^ 2) - K * r ^ 2 ≤ ∑ j,
        ((σsq x (U t) j * z j + partialDeriv j (fun y => σsq y (U t) j) x * r) / 2 -
          drift P x (U t) j * r) * z j := by
  let b (p : XW) (j : Fin 2) := partialDeriv j (fun y => σsq y p.2 j) p.1 / 2 - drift P p.1 p.2 j
  have hb (j : Fin 2) : Continuous fun p => b p j :=
    ((spatial_partial_continuous (hσ j) j).div_const 2).sub (drift_component_continuous P j)
  obtain ⟨B, _, hB⟩ := controlled_bound hΩ.2.1 hUb hb
  refine ⟨2 * (B ^ 2 / c), by positivity, fun t ht x hx r z => ?_⟩
  have h (j : Fin 2) := flux_coordinate_lower (z := z j) (r := r) hc
    (hell x hx t ht j) (hB t ht x hx j)
  simp only [Fin.sum_univ_two]
  dsimp [b] at h
  linarith [h 0, h 1]

open MathlibExt.Analysis.PDE.CylinderSobolev (cylinder)

private theorem controlled_memLp_top {G : XW → Fin 2 → ℝ} {Ω : Set (E 2)} {C T : ℝ}
    {U : ℝ → Fin 3 → ℝ} (hΩ : IsBoundedLipschitzDomain Ω)
    (hUm : ∀ i, AEStronglyMeasurable (fun t => U t i) (volume.restrict (Ioo 0 T)))
    (hUb : ∀ t ∈ Icc 0 T, ∀ i, |U t i| ≤ C) (hG : ∀ j, Continuous fun p => G p j) (j : Fin 2) :
    MemLp (fun p : ℝ × E 2 => G (p.2, U p.1) j) ⊤ (volume.restrict (cylinder T Ω)) := by
  obtain ⟨M, _, hM⟩ := controlled_bound hΩ.2.1 hUb hG
  apply memLp_top_of_bound _ M
  · apply ae_restrict_of_forall_mem (measurableSet_Ioo.prod hΩ.1.measurableSet)
    intro p hp
    exact hM p.1 ⟨hp.1.1.le, hp.1.2.le⟩ p.2 hp.2 j
  · have hU : AEMeasurable U (volume.restrict (Ioo 0 T)) :=
      AEMeasurable.of_eval fun i => (hUm i).aemeasurable
    rw [cylinder, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact ((hG j).measurable.comp_aemeasurable
      (measurable_snd.aemeasurable.prodMk hU.comp_fst)).aestronglyMeasurable

section StateFlux

variable {P : Params} {σsq : E 2 → (Fin 3 → ℝ) → Fin 2 → ℝ}
  {Ω : Set (E 2)} {T C : ℝ} {U : ℝ → Fin 3 → ℝ} {f : ℝ → E 2 → ℝ}
  {D : Fin 2 → ℝ → E 2 → ℝ}
  (hΩ : IsBoundedLipschitzDomain Ω)
  (hσ : ∀ j, ContDiff ℝ 2 fun p : XW => σsq p.1 p.2 j)
  (hUm : ∀ i, AEStronglyMeasurable (fun t => U t i) (volume.restrict (Ioo 0 T)))
  (hUb : ∀ t ∈ Icc 0 T, ∀ i, |U t i| ≤ C)
  (hf : MemLp (Function.uncurry f) 2 (volume.restrict (cylinder T Ω)))
  (hD : ∀ j, MemLp (Function.uncurry (D j)) 2 (volume.restrict (cylinder T Ω)))

private noncomputable def flux (P : Params) (σsq : E 2 → (Fin 3 → ℝ) → Fin 2 → ℝ)
    (U : ℝ → Fin 3 → ℝ) (f : ℝ → E 2 → ℝ) (D : Fin 2 → ℝ → E 2 → ℝ) (p : ℝ × E 2) (j : Fin 2) : ℝ :=
  (σsq p.2 (U p.1) j * D j p.1 p.2 + partialDeriv j (fun y => σsq y
      (U p.1) j) p.2 * f p.1 p.2) / 2 -
    drift P p.2 (U p.1) j * f p.1 p.2

include hΩ hσ hUm hUb hf hD in
private theorem flux_memLp (j : Fin 2) :
    MemLp (fun p => flux P σsq U f D p j) 2 (volume.restrict (cylinder T Ω)) := by
  have ha := controlled_memLp_top hΩ hUm hUb (fun j => (hσ j).continuous) j
  have hd := controlled_memLp_top hΩ hUm hUb (fun j => spatial_partial_continuous (hσ j) j) j
  have hv := controlled_memLp_top hΩ hUm hUb (drift_component_continuous P) j
  simpa only [flux, div_eq_mul_inv, Function.uncurry_def, Pi.sub_def, Pi.add_def] using
    (((ha.fun_mul (r := 2) (hD j)).add (hd.fun_mul (r := 2) hf)).mul_const (2 : ℝ)⁻¹).sub
      (hv.fun_mul (r := 2) hf)

open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)

private theorem square_cylinder {t : ℝ}
    (hi : Integrable (fun p : ℝ × E 2 => f p.1 p.2 ^ 2) (volume.restrict (cylinder t Ω))) :
    ∫ p in cylinder t Ω, f p.1 p.2 ^ 2 = ∫ s in Ioo 0 t, ∫ x in Ω, f s x ^ 2 := by
  rw [cylinder, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi ⊢
  exact integral_prod _ hi

end StateFlux

section GalerkinSystem

open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)

private noncomputable def formDensity (P : Params) (a : E 2 → (Fin 3 → ℝ) → Fin 2 → ℝ)
    (v ψ : E 2 → ℝ) (w : Fin 3 → ℝ) (x : E 2) :=
  ∑ j, ((a x w j * partialDeriv j v x + partialDeriv j (fun y => a y w j) x * v x) / 2 -
    drift P x w j * v x) * partialDeriv j ψ x

private theorem formDensity_continuous (P : Params) {a : E 2 → (Fin 3 → ℝ) → Fin 2 → ℝ}
    (ha : ∀ j, ContDiff ℝ 2 fun p : XW => a p.1 p.2 j) {v ψ : E 2 → ℝ}
    (hv : ContDiff ℝ ∞ v) (hψ : IsTestFunctionOn univ ψ) :
    Continuous fun p : (Fin 3 → ℝ) × E 2 => formDensity P a v ψ p.1 p.2 := by
    apply continuous_finsetSum
    intro j _
    have h₁ := (ha j).continuous.comp continuous_swap
    have h₂ := (spatial_partial_continuous (ha j) j).comp continuous_swap
    have h₃ := (drift_component_continuous P j).comp continuous_swap
    have hg {g : E 2 → ℝ} (h : ContDiff ℝ ∞ g) :
        Continuous fun p : (Fin 3 → ℝ) × E 2 => partialDeriv j g p.2 :=
      (h.continuous_fderiv_apply (by simp)).comp (continuous_snd.prodMk continuous_const)
    have hv' := hv.continuous.comp (continuous_snd (X := Fin 3 → ℝ))
    have hnum := (h₁.mul (hg hv)).add (h₂.mul hv')
    exact ((hnum.div_const 2).sub (h₃.mul hv')).mul (hg hψ.1)

private theorem entry_continuous (P : Params) {a : E 2 → (Fin 3 → ℝ) → Fin 2 → ℝ}
    (ha : ∀ j, ContDiff ℝ 2 fun p : XW => a p.1 p.2 j) (Ω : Set (E 2)) {v ψ : E 2 → ℝ}
    (hv : ContDiff ℝ ∞ v) (hψ : IsTestFunctionOn univ ψ) :
    Continuous fun w => ∫ x in Ω, formDensity P a v ψ w x := by
  apply continuousOn_univ.mp
  apply continuousOn_integral_of_compact_support (μ := volume.restrict Ω) hψ.2.1
  · exact (formDensity_continuous P ha hv hψ).continuousOn
  · intro w x _ hx
    simp [formDensity, partialDeriv, fderiv_of_notMem_tsupport ℝ hx]

private noncomputable def matrixUnit {m : ℕ} (i j : Fin m) : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).smulRight (Pi.single i 1)

private noncomputable def evolutionMatrix {m : ℕ} (P : Params) (a : E 2 → (Fin 3 → ℝ) → Fin 2 → ℝ)
    (Ω : Set (E 2)) (φ : Fin m → E 2 → ℝ) (w : Fin 3 → ℝ) :
    (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
  ∑ i, ∑ j, (-(∫ x in Ω, formDensity P a (φ j) (φ i) w x)) • matrixUnit i j

private theorem evolutionMatrix_apply {m : ℕ} (P : Params) (a : E 2 → (Fin 3 → ℝ) → Fin 2 → ℝ)
    (Ω : Set (E 2)) (φ : Fin m → E 2 → ℝ) (w : Fin 3 → ℝ) (v : Fin m → ℝ) (i : Fin m) :
    evolutionMatrix P a Ω φ w v i = -∑ j, (∫ x in Ω, formDensity P a (φ j) (φ i) w x) * v j := by
  classical
  simp [evolutionMatrix, matrixUnit, Finset.sum_apply, Pi.single_apply, Finset.sum_neg_distrib]

private theorem coordinate_ac {m : ℕ} {u v : ℝ → Fin m → ℝ} {v₀ : Fin m → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hiv : IntervalIntegrable v volume 0 T)
    (hu : ∀ t ∈ Icc 0 T, u t = v₀ + ∫ r in (0 : ℝ)..t, v r) (i : Fin m) :
    AbsolutelyContinuousOnInterval (fun t => u t i) 0 T := by
  let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i
  have hv : IntervalIntegrable (fun r => L (v r)) volume 0 T :=
    ⟨L.integrable_comp hiv.1, L.integrable_comp hiv.2⟩
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => v₀ i) 0 T := by
    simpa [AbsolutelyContinuousOnInterval] using
      (tendsto_const_nhds (x := (0 : ℝ)) (f :=
        AbsolutelyContinuousOnInterval.totalLengthFilter ⊓
          Filter.principal (AbsolutelyContinuousOnInterval.disjWithin 0 T)))
  apply (hconst.add (hv.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))).congr
  rw [uIcc_of_le hT]
  intro s hs
  have hiv' := hiv.mono_set (uIcc_subset_Icc ⟨le_rfl, hT⟩ hs |>.trans Icc_subset_uIcc)
  change v₀ i + (∫ r in (0 : ℝ)..s, L (v r)) = u s i
  rw [hu s hs, L.intervalIntegral_comp_comm hiv']
  rfl

private theorem galerkin_evolution {m : ℕ} (P : Params) {a : E 2 → (Fin 3 → ℝ) → Fin 2 → ℝ}
    (ha : ∀ j, ContDiff ℝ 2 fun p : XW => a p.1 p.2 j) (Ω : Set (E 2))
    {φ : Fin m → E 2 → ℝ} (hφ : ∀ i, IsTestFunctionOn univ (φ i))
    {T C : ℝ} (hT : 0 ≤ T) {U : ℝ → Fin 3 → ℝ}
    (hUm : ∀ i, AEStronglyMeasurable (fun t => U t i) (volume.restrict (Ioo 0 T)))
    (hUb : ∀ t ∈ Icc 0 T, ∀ i, |U t i| ≤ C) (v₀ : Fin m → ℝ) :
    ∃ u : ℝ → Fin m → ℝ, Continuous u ∧ u 0 = v₀ ∧
      (∀ t ∈ Icc 0 T, u t = v₀ + ∫ s in (0 : ℝ)..t, evolutionMatrix P a Ω φ (U s) (u s)) ∧
      (∀ i, AbsolutelyContinuousOnInterval (fun t => u t i) 0 T) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ i, HasDerivAt (fun s => u s i)
        (-∑ j, (∫ x in Ω, formDensity P a (φ j) (φ i) (U t) x) * u t j) t := by
  let B := evolutionMatrix P a Ω φ
  have hB : Continuous B := by
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    exact (entry_continuous P ha Ω (hφ j).1 (hφ i)).neg.smul continuous_const
  have hu : AEMeasurable U (volume.restrict (Ioo 0 T)) :=
    .of_eval fun i => (hUm i).aemeasurable
  let box : Set (Fin 3 → ℝ) := Icc (fun _ => -C) (fun _ => C)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := box) hB.continuousOn
  have hbound (t) (ht : t ∈ Icc 0 T) : ‖B (U t)‖ ≤ M :=
    hM (U t) ⟨fun i => (abs_le.mp (hUb t ht i)).1, fun i => (abs_le.mp (hUb t ht i)).2⟩
  obtain ⟨u, hc, h₀, hi, hd⟩ := measurable_linear_evolution hT
    (hB.comp_aestronglyMeasurable hu.aestronglyMeasurable) hbound v₀
  have hI := lin_integrable (hB.comp_aestronglyMeasurable hu.aestronglyMeasurable) hbound u hc
    (s := T) ⟨hT, le_rfl⟩
  refine ⟨u, hc, h₀, hi, coordinate_ac hT hI hi, ?_⟩
  filter_upwards [hd] with t ht i
  simpa only [Function.comp_apply, B, evolutionMatrix_apply] using hasDerivAt_pi.mp ht i

end GalerkinSystem

section GalerkinBounds

open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)

private noncomputable def combine {m : ℕ} (b : Fin m → ℝ) (φ : Fin m → E 2 → ℝ) (x : E 2) :=
  ∑ i, b i * φ i x

private lemma int_cont_bounded {Ω : Set (E 2)} (hΩ : Bornology.IsBounded Ω) {v : E 2 → ℝ}
    (hv : Continuous v) : IntegrableOn v Ω :=
  (hv.continuousOn.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure

private lemma pairing {m : ℕ} (Ω : Set (E 2)) (b : Fin m → ℝ) (H : Fin m → Fin m → E 2 → ℝ)
    (hH : ∀ i j, IntegrableOn (H i j) Ω) :
    (∫ x in Ω, ∑ i, ∑ j, (b i * b j) * H i j x) =
      ∑ i, ∑ j, (b i * b j) * (∫ x in Ω, H i j x) := by
  have h (i j) := (hH i j).const_mul (b i * b j)
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h i j]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ fun j _ => h i j]
  simp only [integral_const_mul]

private theorem gram_energy {m : ℕ} {Ω : Set (E 2)} (hΩ : Bornology.IsBounded Ω)
    {φ : Fin m → E 2 → ℝ} (hc : ∀ i, Continuous (φ i))
    (hgram : ∀ i j, (∫ x in Ω, φ i x * φ j x) = if i = j then 1 else 0) (b : Fin m → ℝ) :
    ∫ x in Ω, combine b φ x ^ 2 = ∑ i, b i ^ 2 := by
  classical
  have he (x : E 2) : combine b φ x ^ 2 = ∑ i, ∑ j, (b i * b j) * (φ i x * φ j x) := by
    simp only [combine, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [he]
  rw [pairing Ω b (fun i j x => φ i x * φ j x) (fun i j => int_cont_bounded hΩ ((hc i).mul (hc j)))]
  simp [hgram, sq]

private lemma expand_square {m : ℕ} (b v d : Fin m → ℝ) :
    (∑ i, b i * d i) * (∑ j, b j * v j) = ∑ i, ∑ j, (b i * b j) * (v j * d i) := by
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

private lemma linear_flux {m : ℕ} (a d V : ℝ) (b z r : Fin m → ℝ) :
    (a * (∑ i, b i * z i) + d * ∑ i, b i * r i) / 2 - V * ∑ i, b i * r i =
    ∑ i, b i * ((a * z i + d * r i) / 2 - V * r i) := by
  calc
    _ = ∑ i, ((a * (b i * z i) + d * (b i * r i)) / 2 - V * (b i * r i)) := by
      simp only [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = _ := Finset.sum_congr rfl fun i _ => by ring

private lemma jet_pairing {m : ℕ} (b : Fin m → ℝ) (J G : Fin m → Fin 2 → ℝ) :
    (∑ k, (∑ j, b j * J j k) * (∑ i, b i * G i k)) =
    ∑ i, ∑ j, (b i * b j) * ∑ k, J j k * G i k := by
  conv_lhs => arg 2; ext k; rw [mul_comm, expand_square]
  simp only [Fin.sum_univ_two, mul_add, Finset.sum_add_distrib]

private noncomputable def spatialDiss {m : ℕ} (P : Params) (a : E 2 → (Fin 3 → ℝ) → Fin 2 → ℝ)
    (φ : Fin m → E 2 → ℝ) (b : Fin m → ℝ) (w : Fin 3 → ℝ) (x : E 2) :=
  ∑ i, ∑ j, b i * b j * formDensity P a (φ j) (φ i) w x

private lemma spatialDiss_eq {m : ℕ} (P : Params) (a : E 2 → (Fin 3 → ℝ) → Fin 2 → ℝ)
    (φ : Fin m → E 2 → ℝ) (b : Fin m → ℝ) (w : Fin 3 → ℝ) (x : E 2) :
    spatialDiss P a φ b w x = ∑ k,
      ((a x w k * combine b (fun i => partialDeriv k (φ i)) x +
        partialDeriv k (fun y => a y w k) x * combine b φ x) / 2 - drift P x w k * combine b φ x) *
        combine b (fun i => partialDeriv k (φ i)) x := by
  dsimp only [combine, spatialDiss, formDensity]
  simp_rw [linear_flux]
  exact (jet_pairing ..).symm

private noncomputable def gradCost {m : ℕ} (Ω : Set (E 2)) (φ : Fin m → E 2 → ℝ) (b : Fin m → ℝ) :=
  ∫ x in Ω, ∑ k, combine b (fun i => partialDeriv k (φ i)) x ^ 2

private lemma partial_cont {v : E 2 → ℝ} (hv : ContDiff ℝ ∞ v) (k : Fin 2) :
    Continuous (partialDeriv k v) :=
  (hv.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const)

private lemma gradCost_cont {m : ℕ} {Ω : Set (E 2)} (hΩ : Bornology.IsBounded Ω) {φ :
    Fin m → E 2 → ℝ}
    (hφ : ∀ i, IsTestFunctionOn univ (φ i)) : Continuous (gradCost Ω φ) := by
  let G (i : Fin m) (x : E 2) (k : Fin 2) := partialDeriv k (φ i) x
  let H i j (x : E 2) := ∑ k, G j x k * G i x k
  have hH i j : IntegrableOn (H i j) Ω := int_cont_bounded hΩ
    (continuous_finsetSum _ fun k _ => (partial_cont (hφ j).1 k).mul (partial_cont (hφ i).1 k))
  have he (b : Fin m → ℝ) : gradCost Ω φ b = ∑ i, ∑ j, b i * b j * ∫ x in Ω, H i j x := by
    rw [← pairing Ω b H hH]
    apply integral_congr_ae
    filter_upwards with x
    simpa only [sq, combine, H, G] using jet_pairing b (fun i => G i x) (fun i => G i x)
  simp_rw [funext he]
  fun_prop

private lemma stiffness_eval {m : ℕ} {Ω : Set (E 2)} (hΩ : Bornology.IsBounded Ω)
    (P : Params) {a : E 2 → (Fin 3 → ℝ) → Fin 2 → ℝ} (ha : ∀ j, ContDiff ℝ 2 fun p : XW =>
        a p.1 p.2 j)
    {φ : Fin m → E 2 → ℝ} (hφ : ∀ i, IsTestFunctionOn univ (φ i)) (w : Fin 3 → ℝ) (b : Fin m → ℝ) :
    (∫ x in Ω, spatialDiss P a φ b w x) = -(∑ i, b i * evolutionMatrix P a Ω φ w b i) := by
  unfold spatialDiss
  rw [pairing Ω b (fun i j => formDensity P a (φ j) (φ i) w) (fun i j => int_cont_bounded hΩ
    ((formDensity_continuous P ha (hφ j).1 (hφ i)).comp ((continuous_const (y :=
        w)).prodMk continuous_id)))]
  simp only [evolutionMatrix_apply, mul_neg, Finset.sum_neg_distrib, neg_neg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private noncomputable def mass {m : ℕ} (b : Fin m → ℝ) := ∑ i, b i ^ 2

private lemma integrated_garding {m : ℕ} {Ω : Set (E 2)} (hΩ : IsBoundedLipschitzDomain Ω)
    (P : Params) {a : E 2 → (Fin 3 → ℝ) → Fin 2 → ℝ} (ha : ∀ j, ContDiff ℝ 2 fun p : XW =>
        a p.1 p.2 j)
    {φ : Fin m → E 2 → ℝ} (hφ : ∀ i, IsTestFunctionOn univ (φ i))
    (hgram : ∀ i j, (∫ x in Ω, φ i x * φ j x) = if i = j then 1 else 0)
    {w : Fin 3 → ℝ} {c K : ℝ} (b : Fin m → ℝ)
    (hp : ∀ x ∈ Ω, ∀ (r : ℝ) (z : Fin 2 → ℝ), c / 4 * (∑ k, z k ^ 2) - K * r ^ 2 ≤ ∑ k,
      ((a x w k * z k + partialDeriv k (fun y => a y w k) x * r) / 2 - drift P x w k * r) * z k) :
    c / 4 * gradCost Ω φ b - K * mass b ≤ -(∑ i, b i * evolutionMatrix P a Ω φ w b i) := by
  have h₁ : Continuous (fun x => ∑ k, combine b (fun i => partialDeriv k (φ i)) x ^ 2) :=
    continuous_finsetSum _ fun k _ => (continuous_finsetSum _ fun i _ =>
      continuous_const.mul (partial_cont (hφ i).1 k)).pow 2
  have h₂ : Continuous (fun x => combine b φ x ^ 2) :=
    (continuous_finsetSum _ fun i _ => continuous_const.mul (hφ i).1.continuous).pow 2
  have h₃ : Continuous (spatialDiss P a φ b w) := continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => continuous_const.mul
      ((formDensity_continuous P ha (hφ j).1 (hφ i)).comp ((continuous_const (y :=
          w)).prodMk continuous_id))
  have hi₁ := (int_cont_bounded hΩ.2.1 h₁).const_mul (c / 4)
  have hi₂ := (int_cont_bounded hΩ.2.1 h₂).const_mul K
  have h := integral_mono_ae (hi₁.sub hi₂) (int_cont_bounded hΩ.2.1 h₃)
    (ae_restrict_of_forall_mem hΩ.1.measurableSet fun x hx =>
      (hp x hx (combine b φ x) (fun k => combine b (fun i => partialDeriv k (φ i)) x)).trans_eq
        (spatialDiss_eq P a φ b w x).symm)
  simp only [Pi.sub_apply] at h
  rw [integral_sub hi₁ hi₂, integral_const_mul, integral_const_mul, gram_energy hΩ.2.1
    (fun i => (hφ i).1.continuous) hgram, stiffness_eval hΩ.2.1 P ha hφ] at h
  exact h

private lemma mass_ac {m : ℕ} {u : ℝ → Fin m → ℝ} {T : ℝ}
    (hu : ∀ i, AbsolutelyContinuousOnInterval (fun t => u t i) 0 T) :
    AbsolutelyContinuousOnInterval (fun t => mass (u t)) 0 T := by
  classical
  have h (S : Finset (Fin m)) : AbsolutelyContinuousOnInterval (fun t => ∑ i ∈ S, u t i ^ 2) 0 T :=
      by
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, AbsolutelyContinuousOnInterval, dist_self, Finset.sum_const_zero]
      exact tendsto_const_nhds
    | insert i S hi ih =>
      simp only [Finset.sum_insert hi, sq] at *
      exact ((hu i).fun_mul (hu i)).fun_add ih
  exact h Finset.univ

private lemma mass_deriv {m : ℕ} {u : ℝ → Fin m → ℝ} {s : ℝ} {v : Fin m → ℝ}
    (hu : ∀ i, HasDerivAt (fun t => u t i) (v i) s) :
    deriv (fun t => mass (u t)) s = 2 * ∑ i, u s i * v i := by
  have h (i) : HasDerivAt (fun t => u t i ^ 2) (2 * (u s i * v i)) s := by
    rw [show 2 * (u s i * v i) = v i * u s i + u s i * v i by ring]
    simpa only [sq, Pi.mul_def] using (hu i).mul (hu i)
  rw [show (fun t => mass (u t)) = ∑ i, (fun t => u t i ^ 2) from funext fun t => by simp [mass,
      Finset.sum_apply]]
  simpa only [Finset.mul_sum] using (HasDerivAt.sum (u := Finset.univ) (fun i _ => h i)).deriv

private lemma energy_step {T c k : ℝ} {e g : ℝ → ℝ}
    (he : AbsolutelyContinuousOnInterval e 0 T) (hg : ContinuousOn g (Icc 0 T))
    (hineq : ∀ᵐ s ∂volume.restrict (Ioo 0 T), deriv e s + c * g s ≤ k * e s) :
    ∀ t ∈ Icc 0 T, e t - e 0 + c * (∫ r in (0 : ℝ)..t, g r) ≤ k * ∫ r in (0 : ℝ)..t, e r := by
  intro t ht
  have hsub : uIcc 0 t ⊆ uIcc 0 T := uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht)
  have he' := he.mono hsub
  have hg' : IntervalIntegrable g volume 0 t :=
      (hg.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hi := intervalIntegral.integral_mono_ae_restrict ht.1
    (he'.intervalIntegrable_deriv.add (hg'.const_mul c))
        (he'.continuousOn.intervalIntegrable.const_mul k)
  rw [restrict_Ioo_eq_restrict_Icc] at hineq
  have h := hi (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hineq)
  simpa only [Pi.add_apply, intervalIntegral.integral_add he'.intervalIntegrable_deriv
      (hg'.const_mul c),
    intervalIntegral.integral_const_mul, he'.integral_deriv_eq_sub] using h

private lemma energy_bounds {T c k : ℝ} {e g : ℝ → ℝ} (hT : 0 ≤ T) (hc : 0 < c) (hk : 0 ≤ k)
    (he : AbsolutelyContinuousOnInterval e 0 T) (hg : ContinuousOn g (Icc 0 T))
    (hen : ∀ t, 0 ≤ e t) (hgn : ∀ t, 0 ≤ g t)
    (hineq : ∀ᵐ t ∂volume.restrict (Ioo 0 T), deriv e t + c * g t ≤ k * e t) :
    ∀ t ∈ Icc 0 T, e t + (∫ s in (0 : ℝ)..T, g s) ≤
      (Real.exp (k * T) + (1 + k * T * Real.exp (k * T)) / c) * e 0 := by
  have hI := energy_step he hg hineq
  have hcE := he.continuousOn
  rw [uIcc_of_le hT] at hcE
  have hE := MathlibExt.Analysis.ODE.le_mul_exp_of_le_add_integral hk
    (hcE.integrableOn_Icc (μ := volume)) (fun t _ => hen t) (a := e 0) (fun t ht => by
      have hGpos := intervalIntegral.integral_nonneg (μ := volume) ht.1 (fun s _ => hgn s)
      linarith [hI t ht, mul_nonneg hc.le hGpos])
  have hunif (t : ℝ) (ht : t ∈ Icc 0 T) : e t ≤ e 0 * Real.exp (k * T) := (hE t ht).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hk)) (hen 0))
  have hInt := intervalIntegral.integral_mono_on (μ := volume) hT (hcE.intervalIntegrable_of_Icc hT)
    (intervalIntegrable_const (c := e 0 * Real.exp (k * T))) hunif
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hInt
  have hgrad : (∫ s in (0 : ℝ)..T, g s) ≤ (1 + k * T * Real.exp (k * T)) * e 0 / c := by
    apply (le_div_iff₀ hc).mpr
    nlinarith [hI T ⟨hT, le_rfl⟩, mul_le_mul_of_nonneg_left hInt hk, hen T]
  intro t ht
  calc
    _ ≤ _ := add_le_add (hunif t ht) hgrad
    _ = _ := by ring

private theorem uniform_galerkin (P : Params) {a : E 2 → (Fin 3 → ℝ) → Fin 2 → ℝ}
    {Ω : Set (E 2)} (hΩ : IsBoundedLipschitzDomain Ω) (ha : ∀ j, ContDiff ℝ 2 fun p : XW =>
        a p.1 p.2 j)
    {T c C : ℝ} (hT : 0 ≤ T) (hc : 0 < c) {U : ℝ → Fin 3 → ℝ}
    (hUm : ∀ i, AEStronglyMeasurable (fun t => U t i) (volume.restrict (Ioo 0 T)))
    (hUb : ∀ t ∈ Icc 0 T, ∀ i, |U t i| ≤ C)
    (hell : ∀ x ∈ Ω, ∀ t ∈ Icc 0 T, ∀ j, c ≤ a x (U t) j) :
    ∃ B ≥ 0, ∀ {m : ℕ} {φ : Fin m → E 2 → ℝ}, (∀ i, IsTestFunctionOn univ (φ i)) →
      (∀ i j, (∫ x in Ω, φ i x * φ j x) = if i = j then 1 else 0) → ∀ b₀ : Fin m → ℝ,
      ∃ u : ℝ → Fin m → ℝ, Continuous u ∧ u 0 = b₀ ∧
        (∀ t ∈ Icc 0 T, u t = b₀ + ∫ s in (0 : ℝ)..t, evolutionMatrix P a Ω φ (U s) (u s)) ∧
        ∀ t ∈ Icc 0 T, (∫ x in Ω, combine (u t) φ x ^ 2) +
          (∫ s in (0 : ℝ)..T, gradCost Ω φ (u s)) ≤ B * mass b₀ := by
  obtain ⟨K, hK, hpoint⟩ := flux_garding P hΩ ha hc hUb hell
  let k := 2 * K
  have hk : 0 ≤ k := mul_nonneg (by norm_num) hK
  refine ⟨Real.exp (k * T) + (1 + k * T * Real.exp (k * T)) / (c / 2), by positivity, ?_⟩
  intro m φ hφ hgram b₀
  obtain ⟨u, hu, h₀, hi, hac, hd⟩ := galerkin_evolution P ha Ω hφ hT hUm hUb b₀
  have he := mass_ac hac
  have hg := ((gradCost_cont hΩ.2.1 hφ).comp hu).continuousOn (s := Icc 0 T)
  have hineq : ∀ᵐ t ∂volume.restrict (Ioo 0 T), deriv (fun s => mass (u s)) t + c / 2 * gradCost Ω φ
      (u t)
      ≤ k * mass (u t) := by
    filter_upwards [hd, ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht htT
    have h := integrated_garding hΩ P ha hφ hgram (u t) (fun x hx => hpoint t
        (Ioo_subset_Icc_self htT) x hx)
    rw [mass_deriv ht]
    simp only [evolutionMatrix_apply] at h
    dsimp only [k]; linarith
  have hbound := energy_bounds hT (half_pos hc) hk he hg
    (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (fun _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hineq
  refine ⟨u, hu, h₀, hi, fun t ht => ?_⟩
  rw [gram_energy hΩ.2.1 (fun i => (hφ i).1.continuous) hgram]
  simpa only [h₀, mass, Function.comp_apply] using hbound t ht

private lemma l2_pair {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : inner ℝ (hf.toLp _) (hg.toLp _) = ∫ x, f x * g x ∂μ :=
        by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  simp [hx, hy, mul_comm]

private lemma l2_sq {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : MemLp f 2 μ) : ‖hf.toLp _‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, l2_pair]
  simp only [sq]

private lemma bessel_initial {m : ℕ} {Ω : Set (E 2)} (hΩ : Bornology.IsBounded Ω)
    {φ : Fin m → E 2 → ℝ} (hφ : ∀ i, Continuous (φ i))
    (hgram : ∀ i j, (∫ x in Ω, φ i x * φ j x) = if i = j then 1 else 0)
    {f₀ : E 2 → ℝ} (hf₀ : MemLp f₀ 2 (volume.restrict Ω)) :
    mass (fun i => ∫ x in Ω, φ i x * f₀ x) ≤ ∫ x in Ω, f₀ x ^ 2 := by
  have h₂ (i) : MemLp (φ i) 2 (volume.restrict Ω) :=
    (memLp_two_iff_integrable_sq (hφ i).aestronglyMeasurable).mpr (int_cont_bounded hΩ
        ((hφ i).pow 2))
  have ho : Orthonormal ℝ (fun i => (h₂ i).toLp (φ i)) := orthonormal_iff_ite.mpr fun i j =>
    (l2_pair (h₂ i) (h₂ j)).trans (hgram i j)
  simpa only [mass, l2_pair, l2_sq, Real.norm_eq_abs, sq_abs] using
    ho.sum_inner_products_le (s := Finset.univ) (hf₀.toLp _)

open Filter Topology
open MathlibExt.Analysis.FunctionalAnalysis.BanachSaksWanted
    (exists_subseq_tendsto_real_dual_of_norm_le)

private def WeakL2 {X : Type*} [MeasurableSpace X] (μ : Measure X) (u : ℕ → X → ℝ) (z : X → ℝ) :
    Prop :=
  ∀ ψ : X → ℝ, MemLp ψ 2 μ → Tendsto (fun n => ∫ x, u n x * ψ x ∂μ) atTop (𝓝 (∫ x, z x * ψ x ∂μ))

private lemma bounded_extract {X : Type*} [MeasurableSpace X] {μ : Measure X} {u : ℕ → X → ℝ}
    (hu : ∀ n, MemLp (u n) 2 μ) {B : ℝ} (hB : ∀ n, (∫ x, u n x ^ 2 ∂μ) ≤ B) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ z : X → ℝ, MemLp z 2 μ ∧ WeakL2 μ (u ∘ σ) z := by
  let v n := (hu n).toLp (u n)
  have hbound (n) : ‖v n‖ ≤ |B| + 1 := by
    have hsq : ‖v n‖ ^ 2 ≤ B := (l2_sq (hu n)).trans_le (hB n)
    nlinarith [sq_nonneg (‖v n‖ - 1 / 2), le_abs_self B]
  obtain ⟨σ, hσ, z, hz⟩ := exists_subseq_tendsto_real_dual_of_norm_le hbound
  refine ⟨σ, hσ, z, Lp.memLp z, fun ψ hψ => ?_⟩
  have h := hz (innerSL ℝ (hψ.toLp ψ))
  change Tendsto (fun j => inner ℝ (hψ.toLp ψ) (v (σ j))) atTop (𝓝 (inner ℝ (hψ.toLp ψ) z)) at h
  have he : inner ℝ (hψ.toLp ψ) z = ∫ x, z x * ψ x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hψ.coeFn_toLp] with x hx
    simp [hx, mul_comm]
  simpa only [he, v, l2_pair, Function.comp_apply, mul_comm (ψ _) _] using h

private lemma weak_subseq {X : Type*} [MeasurableSpace X] {μ : Measure X} {u : ℕ → X → ℝ} {z :
    X → ℝ}
    (hz : WeakL2 μ u z) {σ : ℕ → ℕ} (hσ : StrictMono σ) : WeakL2 μ (u ∘ σ) z :=
  fun ψ hψ => (hz ψ hψ).comp hσ.tendsto_atTop

private lemma simultaneous_extract {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : Fin 3 → ℕ → X → ℝ} (hu : ∀ i n, MemLp (u i n) 2 μ) {B : ℝ}
    (hB : ∀ i n, (∫ x, u i n x ^ 2 ∂μ) ≤ B) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ z : Fin 3 → X → ℝ,
      ∀ i, MemLp (z i) 2 μ ∧ WeakL2 μ (u i ∘ σ) (z i) := by
  obtain ⟨p, hp, z₀, hm₀, h₀⟩ := bounded_extract (hu 0) (hB 0)
  obtain ⟨q, hq, z₁, hm₁, h₁⟩ := bounded_extract (u := u 1 ∘ p) (fun j => hu 1 (p j))
      (fun j => hB 1 (p j))
  obtain ⟨r, hr, z₂, hm₂, h₂⟩ := bounded_extract (u := u 2 ∘ p ∘ q) (fun j => hu 2 (p (q j)))
    (fun j => hB 2 (p (q j)))
  refine ⟨p ∘ q ∘ r, hp.comp (hq.comp hr), ![z₀, z₁, z₂], fun i => ?_⟩
  fin_cases i
  · exact ⟨hm₀, weak_subseq h₀ (hq.comp hr)⟩
  · exact ⟨hm₁, weak_subseq h₁ hr⟩
  · exact ⟨hm₂, h₂⟩

private noncomputable def fields {m : ℕ} (u : ℝ → Fin m → ℝ) (φ : Fin m → E 2 → ℝ) :
    Fin 3 → ℝ × E 2 → ℝ := ![fun p => combine (u p.1) φ p.2,
      fun p => combine (u p.1) (fun i => partialDeriv 0 (φ i)) p.2,
      fun p => combine (u p.1) (fun i => partialDeriv 1 (φ i)) p.2]

private lemma fields_cont {m : ℕ} {u : ℝ → Fin m → ℝ} (hu : Continuous u)
    {φ : Fin m → E 2 → ℝ} (hφ : ∀ i, IsTestFunctionOn univ (φ i)) (j : Fin 3) :
    Continuous (fields u φ j) := by
  have h {ψ : Fin m → E 2 → ℝ} (hψ : ∀ i, Continuous (ψ i)) :
      Continuous (fun p : ℝ × E 2 => combine (u p.1) ψ p.2) := continuous_finsetSum _ fun i _ =>
    (((continuous_apply i).comp (hu.comp continuous_fst)).mul ((hψ i).comp continuous_snd))
  fin_cases j
  · exact h fun i => (hφ i).1.continuous
  · exact h fun i => partial_cont (hφ i).1 0
  · exact h fun i => partial_cont (hφ i).1 1

private lemma fields_two {m : ℕ} {u : ℝ → Fin m → ℝ} (hu : Continuous u) {Ω : Set (E 2)}
    (hΩ : Bornology.IsBounded Ω) {φ : Fin m → E 2 → ℝ} (hφ : ∀ i, IsTestFunctionOn univ (φ i))
    (T : ℝ) (j : Fin 3) : MemLp (fields u φ j) 2 (volume.restrict (cylinder T Ω)) := by
  have h := fields_cont hu hφ j
  apply (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mpr
  exact ((h.pow 2).continuousOn.integrableOn_compact
    ((Metric.isBounded_Ioo 0 T).prod hΩ).isCompact_closure).mono_set subset_closure

private lemma gradient_cylinder {m : ℕ} {u : ℝ → Fin m → ℝ} (hu : Continuous u) {Ω : Set (E 2)}
    (hΩ : Bornology.IsBounded Ω) {φ : Fin m → E 2 → ℝ} (hφ : ∀ i, IsTestFunctionOn univ (φ i))
    {T : ℝ} (hT : 0 ≤ T) : (∫ p in cylinder T Ω, fields u φ 1 p ^ 2) +
      (∫ p in cylinder T Ω, fields u φ 2 p ^ 2) = ∫ s in (0 : ℝ)..T, gradCost Ω φ (u s) := by
  rw [← integral_add (fields_two hu hΩ hφ T 1).integrable_sq
      (fields_two hu hΩ hφ T 2).integrable_sq,
    intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo]
  have H := (fields_two hu hΩ hφ T 1).integrable_sq.add (fields_two hu hΩ hφ T 2).integrable_sq
  rw [cylinder, Measure.volume_eq_prod, ← Measure.prod_restrict] at H ⊢
  simp only [Pi.add_def] at H
  rw [integral_prod _ H]
  apply integral_congr_ae
  filter_upwards with s
  simp [gradCost, fields, Fin.sum_univ_two]

private lemma bounded_fields {m : ℕ} {u : ℝ → Fin m → ℝ} (hu : Continuous u) {Ω : Set (E 2)}
    (hΩ : Bornology.IsBounded Ω) {φ : Fin m → E 2 → ℝ} (hφ : ∀ i, IsTestFunctionOn univ (φ i))
    {T B : ℝ} (hT : 0 ≤ T) (he : ∀ t ∈ Icc 0 T, (∫ x in Ω, combine (u t) φ x ^ 2) +
        (∫ s in (0 : ℝ)..T, gradCost Ω φ (u s)) ≤ B) :
    ∀ j, (∫ p in cylinder T Ω, fields u φ j p ^ 2) ≤ max (T * B) B := by
  have hgpos := intervalIntegral.integral_nonneg (μ := volume) hT (fun t _ => show 0 ≤ gradCost Ω φ
      (u t) from
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hgrad := gradient_cylinder hu hΩ hφ hT
  have hn (j) : 0 ≤ ∫ p in cylinder T Ω, fields u φ j p ^ 2 := integral_nonneg fun _ => sq_nonneg _
  intro j
  fin_cases j
  · change (∫ p in cylinder T Ω, fields u φ 0 p ^ 2) ≤ _
    apply le_trans _ (le_max_left _ _)
    have h := (fields_two hu hΩ hφ T 0).integrable_sq
    rw [cylinder, Measure.volume_eq_prod, ← Measure.prod_restrict] at h ⊢
    rw [integral_prod _ h]
    have hle := integral_mono_ae h.integral_prod_left (integrable_const (μ :=
        volume.restrict (Ioo 0 T)) B)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs =>
        (le_add_of_nonneg_right hgpos).trans (he s (Ioo_subset_Icc_self hs)))
    simpa [Real.volume_real_Ioo_of_le hT] using hle
  · change (∫ p in cylinder T Ω, fields u φ 1 p ^ 2) ≤ _
    exact le_trans (by linarith [he 0 ⟨le_rfl, hT⟩, hn 2,
          show 0 ≤ ∫ x in Ω, combine (u 0) φ x ^ 2 from integral_nonneg fun _ => sq_nonneg _])
              (le_max_right _ _)
  · change (∫ p in cylinder T Ω, fields u φ 2 p ^ 2) ≤ _
    exact le_trans (by linarith [he 0 ⟨le_rfl, hT⟩, hn 1,
          show 0 ≤ ∫ x in Ω, combine (u 0) φ x ^ 2 from integral_nonneg fun _ => sq_nonneg _])
              (le_max_right _ _)

private theorem galerkin_weak_limit (P : Params) {a : E 2 → (Fin 3 → ℝ) → Fin 2 → ℝ}
    {Ω : Set (E 2)} (hΩ : IsBoundedLipschitzDomain Ω) (ha : ∀ j, ContDiff ℝ 2 fun p : XW =>
        a p.1 p.2 j)
    {T c C : ℝ} (hT : 0 ≤ T) (hc : 0 < c) {U : ℝ → Fin 3 → ℝ}
    (hUm : ∀ i, AEStronglyMeasurable (fun t => U t i) (volume.restrict (Ioo 0 T)))
    (hUb : ∀ t ∈ Icc 0 T, ∀ i, |U t i| ≤ C)
    (hell : ∀ x ∈ Ω, ∀ t ∈ Icc 0 T, ∀ j, c ≤ a x (U t) j) {f₀ : E 2 → ℝ} (hf₀ : MemLp f₀ 2
        (volume.restrict Ω))
    {φ : (m : ℕ) → Fin m → E 2 → ℝ} (hφ : ∀ m i, IsTestFunctionOn univ (φ m i))
    (hgram : ∀ m i j, (∫ x in Ω, φ m i x * φ m j x) = if i = j then 1 else 0) :
    ∃ (u : (m : ℕ) → ℝ → Fin m → ℝ) (B : ℝ), 0 ≤ B ∧
      (∀ m, Continuous (u m) ∧ (∀ t ∈ Icc 0 T,
        u m t = (fun i => ∫ x in Ω, φ m i x * f₀ x) +
          ∫ s in (0 : ℝ)..t, evolutionMatrix P a Ω (φ m) (U s) (u m s)) ∧
        ∀ t ∈ Icc 0 T, (∫ x in Ω, combine (u m t) (φ m) x ^ 2) +
          (∫ s in (0 : ℝ)..T, gradCost Ω (φ m) (u m s)) ≤ B * ∫ x in Ω, f₀ x ^ 2) ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ z : Fin 3 → ℝ × E 2 → ℝ,
        ∀ i, MemLp (z i) 2 (volume.restrict (cylinder T Ω)) ∧ WeakL2 (volume.restrict
            (cylinder T Ω))
          (fun j => fields (u (σ j)) (φ (σ j)) i) (z i) := by
  obtain ⟨B, hB, h⟩ := uniform_galerkin P hΩ ha hT hc hUm hUb hell
  let b₀ (m : ℕ) (i : Fin m) := ∫ x in Ω, φ m i x * f₀ x
  choose u hu _ hi hb using (fun m => h (hφ m) (hgram m) (b₀ m))
  have hbound m t (ht : t ∈ Icc 0 T) := (hb m t ht).trans (mul_le_mul_of_nonneg_left
    (bessel_initial hΩ.2.1 (fun i => (hφ m i).1.continuous) (hgram m) hf₀) hB)
  refine ⟨u, B, hB, fun m => ⟨hu m, hi m, hbound m⟩, ?_⟩
  exact simultaneous_extract (u := fun i n => fields (u n) (φ n) i)
    (fun i n => fields_two (hu n) hΩ.2.1 (hφ n) T i)
    (fun i n => bounded_fields (hu n) hΩ.2.1 (hφ n) hT (hbound n) i)

private lemma weak_weighted_add {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b v w : X → ℝ} {vₙ wₙ : ℕ → X → ℝ}
    (ha : MemLp a ⊤ μ) (hb : MemLp b ⊤ μ) (hv : MemLp v 2 μ) (hw : MemLp w 2 μ)
    (hvn : ∀ n, MemLp (vₙ n) 2 μ) (hwn : ∀ n, MemLp (wₙ n) 2 μ)
    (hvlim : WeakL2 μ vₙ v) (hwlim : WeakL2 μ wₙ w) :
    WeakL2 μ (fun n x => a x * vₙ n x + b x * wₙ n x) (fun x => a x * v x + b x * w x) := by
  intro ψ hψ
  have h₁ := ha.fun_mul (r := 2) hψ
  have h₂ := hb.fun_mul (r := 2) hψ
  have key {v w : X → ℝ} (hv : MemLp v 2 μ) (hw : MemLp w 2 μ) :
      (∫ x, (a x * v x + b x * w x) * ψ x ∂μ) =
        (∫ x, v x * (a x * ψ x) ∂μ) + ∫ x, w x * (b x * ψ x) ∂μ := by
    rw [← integral_add (f := fun x => v x * (a x * ψ x)) (g := fun x => w x * (b x * ψ x))
      (hv.integrable_mul h₁) (hw.integrable_mul h₂)]
    apply integral_congr_ae
    filter_upwards with x
    ring
  simpa only [key hv hw, fun n => key (hvn n) (hwn n)] using ((hvlim _ h₁).add (hwlim _ h₂))

private noncomputable def limitFlux (P : Params) (a : E 2 → (Fin 3 → ℝ) → Fin 2 → ℝ)
    (U : ℝ → Fin 3 → ℝ) (z : Fin 3 → ℝ × E 2 → ℝ) (j : Fin 2) (p : ℝ × E 2) :=
  a p.2 (U p.1) j / 2 * z j.succ p +
    (partialDeriv j (fun y => a y (U p.1) j) p.2 / 2 - drift P p.2 (U p.1) j) * z 0 p

private theorem flux_weak_limit (P : Params) {a : E 2 → (Fin 3 → ℝ) → Fin 2 → ℝ}
    {Ω : Set (E 2)} (hΩ : IsBoundedLipschitzDomain Ω) (ha : ∀ j, ContDiff ℝ 2 fun p : XW =>
        a p.1 p.2 j)
    {T C : ℝ} {U : ℝ → Fin 3 → ℝ} (hUm : ∀ i, AEStronglyMeasurable (fun t => U t i)
        (volume.restrict (Ioo 0 T)))
    (hUb : ∀ t ∈ Icc 0 T, ∀ i, |U t i| ≤ C)
    {F : ℕ → Fin 3 → ℝ × E 2 → ℝ} {z : Fin 3 → ℝ × E 2 → ℝ}
    (hF : ∀ n i, MemLp (F n i) 2 (volume.restrict (cylinder T Ω)))
    (hz : ∀ i, MemLp (z i) 2 (volume.restrict (cylinder T Ω)))
    (hw : ∀ i, WeakL2 (volume.restrict (cylinder T Ω)) (fun n => F n i) (z i)) (j : Fin 2) :
    WeakL2 (volume.restrict (cylinder T Ω)) (fun n => limitFlux P a U (F n) j)
        (limitFlux P a U z j) := by
  have hA := controlled_memLp_top hΩ hUm hUb (fun j => (ha j).continuous.div_const 2) j
  have hB := controlled_memLp_top hΩ hUm hUb (fun j =>
      ((spatial_partial_continuous (ha j) j).div_const 2).sub
    (drift_component_continuous P j)) j
  exact weak_weighted_add hA hB (hz _) (hz _) (fun n => hF n _) (fun n => hF n _) (hw j.succ) (hw 0)

private lemma transmit_cutoff {X : Type*} [MeasurableSpace X] {μ : Measure X} {S Q : Set X}
    (hS : MeasurableSet S) (hSQ : S ⊆ Q) {v : ℕ → X → ℝ} {z ψ : X → ℝ}
    (hz : WeakL2 (μ.restrict Q) v z) (hψ : MemLp ψ 2 (μ.restrict Q)) :
    Tendsto (fun n => ∫ x in S, v n x * ψ x ∂μ) atTop (𝓝 (∫ x in S, z x * ψ x ∂μ)) := by
  have h (g : X → ℝ) : (∫ x in Q, g x * S.indicator ψ x ∂μ) = ∫ x in S, g x * ψ x ∂μ := by
    calc
      _ = ∫ x in Q, S.indicator (fun y => g y * ψ y) x ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        by_cases hx : x ∈ S <;> simp [hx]
      _ = _ := by rw [integral_indicator hS, Measure.restrict_restrict_of_subset hSQ]
  simpa only [h] using hz _ (hψ.indicator hS.nullMeasurableSet)

private theorem cumulative_flux_limit (P : Params) {a : E 2 → (Fin 3 → ℝ) → Fin 2 → ℝ}
    {Ω : Set (E 2)} (hΩ : IsBoundedLipschitzDomain Ω) (ha : ∀ j, ContDiff ℝ 2 fun p : XW =>
        a p.1 p.2 j)
    {T C : ℝ} {U : ℝ → Fin 3 → ℝ} (hUm : ∀ i, AEStronglyMeasurable (fun t => U t i)
        (volume.restrict (Ioo 0 T)))
    (hUb : ∀ t ∈ Icc 0 T, ∀ i, |U t i| ≤ C)
    {F : ℕ → Fin 3 → ℝ × E 2 → ℝ} {z : Fin 3 → ℝ × E 2 → ℝ}
    (hF : ∀ n i, MemLp (F n i) 2 (volume.restrict (cylinder T Ω)))
    (hz : ∀ i, MemLp (z i) 2 (volume.restrict (cylinder T Ω)))
    (hw : ∀ i, WeakL2 (volume.restrict (cylinder T Ω)) (fun n => F n i) (z i))
    {t : ℝ} (ht : t ≤ T) {ψ : E 2 → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    Tendsto (fun n => ∑ j, ∫ p in cylinder t Ω, limitFlux P a U (F n) j p * partialDeriv j ψ p.2)
      atTop (𝓝 (∑ j, ∫ p in cylinder t Ω, limitFlux P a U z j p * partialDeriv j ψ p.2)) := by
  apply tendsto_finsetSum
  intro j _
  have hψ' : MemLp (partialDeriv j ψ) 2 (volume.restrict Ω) :=
    (memLp_two_iff_integrable_sq (partial_cont hψ j).aestronglyMeasurable).mpr
      (int_cont_bounded hΩ.2.1 ((partial_cont hψ j).pow 2))
  have hsub : cylinder t Ω ⊆ cylinder T Ω := prod_mono (Ioo_subset_Ioo_right ht) Subset.rfl
  apply transmit_cutoff (measurableSet_Ioo.prod hΩ.1.measurableSet) hsub
    (flux_weak_limit P hΩ ha hUm hUb hF hz hw j)
  rw [cylinder, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact hψ'.comp_snd _

private lemma weak_slice_integrals {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y} [SFinite ν]
    {v : ℕ → X × Y → ℝ} {z : X × Y → ℝ} (hv : ∀ n, MemLp (v n) 2 (μ.prod ν))
    (hz : MemLp z 2 (μ.prod ν)) (hw : WeakL2 (μ.prod ν) v z)
    {ψ : Y → ℝ} (hψ : MemLp ψ 2 ν) {S : Set X} (hS : MeasurableSet S) :
    Tendsto (fun n => ∫ s in S, ∫ x, v n (s, x) * ψ x ∂ν ∂μ) atTop
      (𝓝 (∫ s in S, ∫ x, z (s, x) * ψ x ∂ν ∂μ)) := by
  let η := (Prod.fst ⁻¹' S : Set (X × Y)).indicator (fun p => ψ p.2)
  have hη : MemLp η 2 (μ.prod ν) :=
      (hψ.comp_snd μ).indicator ((hS.preimage measurable_fst).nullMeasurableSet)
  have h {g : X × Y → ℝ} (hg : MemLp g 2 (μ.prod ν)) : (∫ p, g p * η p ∂μ.prod ν) =
      ∫ s in S, ∫ x, g (s, x) * ψ x ∂ν ∂μ := by
    rw [integral_prod _ (show Integrable (fun p => g p * η p) (μ.prod ν) from hg.integrable_mul hη),
        ← integral_indicator hS]
    apply integral_congr_ae
    filter_upwards with s
    by_cases hs : s ∈ S <;> simp [η, hs]
  simpa only [h hz, fun n => h (hv n)] using hw η hη

private lemma weak_slice_graph {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y} [SFinite ν]
    {f g : ℕ → X × Y → ℝ} {z d : X × Y → ℝ} (hf : ∀ n, MemLp (f n) 2 (μ.prod ν))
    (hg : ∀ n, MemLp (g n) 2 (μ.prod ν)) (hz : MemLp z 2 (μ.prod ν)) (hd : MemLp d 2 (μ.prod ν))
    (hw : WeakL2 (μ.prod ν) f z) (hw' : WeakL2 (μ.prod ν) g d) {ψ θ : Y → ℝ}
    (hψ : MemLp ψ 2 ν) (hθ : MemLp θ 2 ν) (h : ∀ n, ∀ᵐ t ∂μ,
      (∫ x, f n (t, x) * θ x ∂ν) = -∫ x, g n (t, x) * ψ x ∂ν) :
    ∀ᵐ t ∂μ, (∫ x, z (t, x) * θ x ∂ν) = -∫ x, d (t, x) * ψ x ∂ν := by
  let Z (t : X) := ∫ x, z (t, x) * θ x ∂ν
  let D (t : X) := ∫ x, d (t, x) * ψ x ∂ν
  have hiZ : Integrable Z μ := (hz.integrable_mul (hθ.comp_snd μ)).integral_prod_left
  have hiD : Integrable D μ := (hd.integrable_mul (hψ.comp_snd μ)).integral_prod_left
  apply Integrable.ae_eq_of_forall_setIntegral_eq Z (-D) hiZ hiD.neg
  intro S hS _
  have h0 := weak_slice_integrals hf hz hw hθ hS
  have h1 := (weak_slice_integrals hg hd hw' hψ hS).neg
  have he (n) : (∫ s in S, ∫ x, f n (s, x) * θ x ∂ν ∂μ) = -∫ s in S, ∫ x, g n (s, x) * ψ x ∂ν ∂μ :=
      by
    rw [← integral_neg]
    exact integral_congr_ae (ae_restrict_of_ae (h n))
  simp_rw [he] at h0
  rw [show (∫ x in S, (-D) x ∂μ) = -∫ x in S, D x ∂μ from integral_neg _]
  exact tendsto_nhds_unique h0 h1

private lemma all_tests_ae {X H I : Type*} [MeasurableSpace X] {μ : Measure X}
    [TopologicalSpace H] [SecondCountableTopology H] (J : I → H) (R : X → H → ℝ)
    (hc : ∀ t, Continuous (R t)) (h : ∀ i, ∀ᵐ t ∂μ, R t (J i) = 0) :
    ∀ᵐ t ∂μ, ∀ i, R t (J i) = 0 := by
  obtain ⟨S, hS, hs, hcl⟩ := TopologicalSpace.exists_countable_dense_subset (range J)
  have hsmall : ∀ᵐ t ∂μ, ∀ x ∈ S, R t x = 0 := (ae_ball_iff hS).2 fun x hx => by
    obtain ⟨i, rfl⟩ := hs hx
    exact h i
  filter_upwards [hsmall] with t ht i
  exact closure_minimal (t := {x | R t x = 0}) ht (isClosed_eq (hc t) continuous_const)
      (hcl (mem_range_self i))

private lemma memLp_slices {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {f : X × Y → ℝ}
    (hf : MemLp f 2 (μ.prod ν)) : ∀ᵐ t ∂μ, MemLp (fun x => f (t, x)) 2 ν := by
  filter_upwards [hf.aestronglyMeasurable.prodMk_left, hf.integrable_sq.prod_right_ae] with t hm hi
  exact (memLp_two_iff_integrable_sq hm).mpr hi

private lemma simultaneous_slice_graph {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y} [SFinite ν] [MeasureTheory.IsSeparable ν]
    {f g : ℕ → X × Y → ℝ} {z d : X × Y → ℝ} (hf : ∀ n, MemLp (f n) 2 (μ.prod ν))
    (hg : ∀ n, MemLp (g n) 2 (μ.prod ν)) (hz : MemLp z 2 (μ.prod ν)) (hd : MemLp d 2 (μ.prod ν))
    (hw : WeakL2 (μ.prod ν) f z) (hw' : WeakL2 (μ.prod ν) g d) {ψ θ : I → Y → ℝ}
    (hψ : ∀ i, MemLp (ψ i) 2 ν) (hθ : ∀ i, MemLp (θ i) 2 ν) (h : ∀ i n, ∀ᵐ t ∂μ,
      (∫ x, f n (t, x) * θ i x ∂ν) = -∫ x, g n (t, x) * ψ i x ∂ν) :
    ∀ᵐ t ∂μ, ∀ i, (∫ x, z (t, x) * θ i x ∂ν) = -∫ x, d (t, x) * ψ i x ∂ν := by
  classical
  have hne : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let J (i : I) : Lp ℝ 2 ν × Lp ℝ 2 ν := ⟨(hθ i).toLp _, (hψ i).toLp _⟩
  let Z (g : X × Y → ℝ) (t : X) : Lp ℝ 2 ν := if ht : MemLp (fun x => g (t,
      x)) 2 ν then ht.toLp _ else 0
  let R (t : X) (q : Lp ℝ 2 ν × Lp ℝ 2 ν) := inner ℝ (Z z t) q.1 + inner ℝ (Z d t) q.2
  have eqv (t) (hzt : MemLp (fun x => z (t, x)) 2 ν) (hdt : MemLp (fun x => d (t, x)) 2 ν) (i) :
      R t (J i) = 0 ↔ (∫ x, z (t, x) * θ i x ∂ν) = -∫ x, d (t, x) * ψ i x ∂ν := by
    simp only [R, J, Z, dite_eq_left hzt, dite_eq_left hdt, l2_pair, add_eq_zero_iff_eq_neg]
  have hJ := all_tests_ae J R (fun t =>
    (continuous_const.inner continuous_fst).add (continuous_const.inner continuous_snd))
        (fun i => by
      filter_upwards [memLp_slices hz, memLp_slices hd,
        weak_slice_graph hf hg hz hd hw hw' (hψ i) (hθ i) (h i)] with t ht ht' he
      exact (eqv t ht ht' i).mpr he)
  filter_upwards [hJ, memLp_slices hz, memLp_slices hd] with t h0 ht ht' i
  exact (eqv t ht ht' i).mp (h0 i)

private lemma smooth_ibp {Ω : Set (E 2)} {v ψ : E 2 → ℝ} (hv : ContDiff ℝ ∞ v)
    (hψ : IsTestFunctionOn Ω ψ) (k : Fin 2) : (∫ x in Ω, v x * partialDeriv k ψ x) =
      -(∫ x in Ω, partialDeriv k v x * ψ x) := by
  have hn (x) (hx : x ∉ Ω) : x ∉ tsupport ψ := fun h => hx (hψ.2.2 h)
  have h1 (x) (hx : x ∉ Ω) : v x * partialDeriv k ψ x = 0 := by
    simp [partialDeriv, fderiv_of_notMem_tsupport ℝ (hn x hx)]
  have h2 (x) (hx : x ∉ Ω) : partialDeriv k v x * ψ x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (hn x hx), mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h1,
      setIntegral_eq_integral_of_forall_compl_eq_zero h2]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (((partial_cont hv k).mul hψ.1.continuous).integrable_of_hasCompactSupport hψ.2.1.mul_left)
    ((hv.continuous.mul (partial_cont hψ.1 k)).integrable_of_hasCompactSupport
      (hψ.2.1.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single k 1)).mul_left)
    ((hv.continuous.mul hψ.1.continuous).integrable_of_hasCompactSupport hψ.2.1.mul_left)
    (fun x _ => hv.differentiable (by simp) x) (fun x _ => hψ.1.differentiable (by simp) x)

private lemma integral_combine {m : ℕ} {Ω : Set (E 2)} (hΩ : Bornology.IsBounded Ω)
    {φ : Fin m → E 2 → ℝ} (hφ : ∀ i, Continuous (φ i)) (b : Fin m → ℝ)
        {ψ : E 2 → ℝ} (hψ : Continuous ψ) :
    ∫ x in Ω, combine b φ x * ψ x = ∑ i, b i * ∫ x in Ω, φ i x * ψ x := by
  simp_rw [combine, Finset.sum_mul, mul_assoc]
  have h (i : Fin m) : IntegrableOn (fun x => b i * (φ i x * ψ x)) Ω :=
    (int_cont_bounded hΩ ((hφ i).mul hψ)).const_mul (b i)
  rw [integral_finsetSum Finset.univ (fun i _ => h i)]
  simp only [integral_const_mul]

private lemma fields_ibp {m : ℕ} {Ω : Set (E 2)} (hΩ : Bornology.IsBounded Ω) {φ : Fin m → E 2 → ℝ}
    (hφ : ∀ i, IsTestFunctionOn univ (φ i)) (u : ℝ → Fin m → ℝ) (t : ℝ) {ψ : E 2 → ℝ}
    (hψ : IsTestFunctionOn Ω ψ) (k : Fin 2) : (∫ x in Ω, fields u φ 0 (t, x) * partialDeriv k ψ x) =
      -∫ x in Ω, fields u φ k.succ (t, x) * ψ x := by
  have hd : fields u φ k.succ = fun p => combine (u p.1) (fun i => partialDeriv k (φ i)) p.2 := by
    fin_cases k <;> rfl
  rw [hd]
  change (∫ x in Ω, combine (u t) φ x * partialDeriv k ψ x) = -∫ x in Ω, combine (u t) _ x * ψ x
  rw [integral_combine hΩ (fun i => (hφ i).1.continuous) _ (partial_cont hψ.1 k),
    integral_combine hΩ (fun i => partial_cont (hφ i).1 k) _ hψ.1.continuous]
  simp_rw [fun i => smooth_ibp (hφ i).1 hψ k, mul_neg, Finset.sum_neg_distrib]

private theorem limit_weak_derivatives {Ω : Set (E 2)} (hΩ : IsBoundedLipschitzDomain Ω) {T : ℝ}
    {φ : (m : ℕ) → Fin m → E 2 → ℝ} (hφ : ∀ m i, IsTestFunctionOn univ (φ m i))
    {u : (m : ℕ) → ℝ → Fin m → ℝ} (hu : ∀ m, Continuous (u m))
    {σ : ℕ → ℕ} {z : Fin 3 → ℝ × E 2 → ℝ} (hz : ∀ i, MemLp (z i) 2 (volume.restrict (cylinder T Ω)))
    (hw : ∀ i, WeakL2 (volume.restrict (cylinder T Ω)) (fun n => fields (u (σ n)) (φ (σ n)) i)
        (z i)) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ k, MathlibExt.Analysis.PDE.CylinderSobolev.IsWeakDerivOn Ω
      (Pi.single k 1) (fun x => z 0 (t, x)) (fun x => z k.succ (t, x)) := by
  let μ := volume.restrict (Ioo 0 T)
  let ν := volume.restrict Ω
  have he : volume.restrict (cylinder T Ω) = μ.prod ν := (Measure.prod_restrict ..).symm
  rw [he] at hz hw
  apply ae_all_iff.mpr
  intro k
  let I := {ψ : E 2 → ℝ // IsTestFunctionOn Ω ψ}
  have htest {v : E 2 → ℝ} (hv : Continuous v) : MemLp v 2 ν :=
    (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).mpr (int_cont_bounded hΩ.2.1 (hv.pow 2))
  have hF (n i) := fields_two (hu (σ n)) hΩ.2.1 (hφ (σ n)) T i
  simp_rw [he] at hF
  have h := simultaneous_slice_graph (fun n => hF n 0) (fun n => hF n k.succ) (hz _) (hz _)
      (hw _) (hw _)
    (ψ := fun i : I => i.val) (θ := fun i => partialDeriv k i.val)
    (fun i => htest i.2.1.continuous) (fun i => htest (partial_cont i.2.1 k))
    (fun i n => ae_of_all μ fun t => fields_ibp hΩ.2.1 (hφ (σ n)) _ t i.2 k)
  filter_upwards [h, memLp_slices (hz 0), memLp_slices (hz k.succ)] with t ht hf hd
  refine ⟨locallyIntegrableOn_of_locallyIntegrable_restrict (hf.locallyIntegrable (by norm_num)),
    locallyIntegrableOn_of_locallyIntegrable_restrict (hd.locallyIntegrable (by norm_num)),
        fun ψ hψ => ?_⟩
  have hm : MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem.mixedDeriv
      (Pi.single k 1) ψ =
      partialDeriv k ψ :=
          by fin_cases k <;>
          simp [MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem.mixedDeriv,
        List.finRange_succ, Pi.single_apply]
  simpa [hm, Finset.sum_pi_single', ν] using ht ⟨ψ, hψ⟩

end GalerkinBounds

-- Recover the time representative by testing along nested trial spaces.
section WeakRepresentative

open Filter Topology
open MathlibExt.Analysis.FunctionalAnalysis.BanachSaksWanted
    (exists_subseq_tendsto_real_dual_of_norm_le)

private lemma dense_moments_continuous {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [TopologicalSpace X] {W : X → H} {B : ℝ} (hb : ∀ x, ‖W x‖ ≤ B) {S : Set H} (hS : Dense S)
    (hc : ∀ y ∈ S, Continuous (fun x => inner ℝ (W x) y)) (y : H) : Continuous fun x => inner ℝ
        (W x) y := by
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp (hS y)
  have hdist : Tendsto (fun n => B * ‖y - v n‖) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := y)).sub hlim).norm.const_mul B)
  have hU : TendstoUniformly (fun n x => inner ℝ (W x) (v n)) (fun x => inner ℝ (W x) y) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [hdist.eventually (gt_mem_nhds hε)] with n hn x
    rw [Real.dist_eq, ← inner_sub_right, ← Real.norm_eq_abs]
    exact ((norm_inner_le_norm (𝕜 := ℝ) ..).trans (mul_le_mul_of_nonneg_right (hb x)
        (norm_nonneg _))).trans_lt hn
  exact hU.continuous (Frequently.of_forall fun n => hc _ (hv n))

private lemma realize_weak_trace {X H ι : Type*} [TopologicalSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (u : ℕ → X → H) (e : ι → H) (g : ι → X → ℝ)
    {B : ℝ} (hB : ∀ n x, ‖u n x‖ ≤ B)
    (htot : Dense (Submodule.span ℝ (range e) : Set H)) (hg : ∀ i, Continuous (g i))
    (hlim : ∀ i x, Tendsto (fun n => inner ℝ (u n x) (e i)) atTop (𝓝 (g i x))) :
    ∃ W : X → H, (∀ x, ‖W x‖ ≤ B) ∧ (∀ x i, inner ℝ (W x) (e i) = g i x) ∧
      ∀ y, Continuous (fun x => inner ℝ (W x) y) := by
  have h (x : X) := exists_subseq_tendsto_real_dual_of_norm_le (fun n => hB n x)
  choose σ hσ W hW using h
  have hweak (x : X) (y : H) : Tendsto (fun n => inner ℝ (u (σ x n) x) y) atTop (𝓝 (inner ℝ
      (W x) y)) := by
    simpa only [innerSL_apply_apply, real_inner_comm y] using hW x (innerSL ℝ y)
  have hb x : ‖W x‖ ≤ B := by
    have h0 := le_of_tendsto (hweak x (W x)).norm (Eventually.of_forall fun n =>
      (norm_inner_le_norm (𝕜 := ℝ) _ _).trans (mul_le_mul_of_nonneg_right (hB (σ x n) x)
          (norm_nonneg _)))
    rw [real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _)] at h0
    by_cases hz : ‖W x‖ = 0
    · rw [hz]; exact (norm_nonneg _).trans (hB 0 x)
    · exact (mul_le_mul_iff_left₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))).mp
          (by simpa [sq] using h0)
  have he x i := tendsto_nhds_unique (hweak x (e i)) ((hlim i x).comp (hσ x).tendsto_atTop)
  refine ⟨W, hb, he, dense_moments_continuous hb htot ?_⟩
  intro y hy
  apply Submodule.span_induction (p := fun y _ => Continuous fun x => inner ℝ (W x) y) _ _ _ _ hy
  · rintro _ ⟨i, rfl⟩; simpa only [he] using! hg i
  · simpa only [inner_zero_right] using (continuous_const : Continuous (fun _ : X => (0 : ℝ)))
  · intro y z _ _ hy hz; simpa only [inner_add_right] using! hy.add hz
  · intro c z _ hz; simpa only [real_inner_smul_right] using! hz.const_mul c

open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)

private lemma profile_moment {m : ℕ} {Ω : Set (E 2)} (hΩ : Bornology.IsBounded Ω)
    {φ : Fin m → E 2 → ℝ} (hφ : ∀ i, IsTestFunctionOn univ (φ i))
    (hgram : ∀ i j, (∫ x in Ω, φ i x * φ j x) = if i = j then 1 else 0) (b : Fin m → ℝ)
        (i : Fin m) :
    (∫ x in Ω, combine b φ x * φ i x) = b i := by
  rw [integral_combine hΩ (fun j => (hφ j).1.continuous) b (hφ i).1.continuous]
  simp [hgram]

private lemma finite_flux_row {m : ℕ} (P : Params) (a : E 2 → (Fin 3 → ℝ) → Fin 2 → ℝ)
    (U : ℝ → Fin 3 → ℝ) (u : ℝ → Fin m → ℝ) (φ : Fin m → E 2 → ℝ) (ψ : E 2 → ℝ) (s : ℝ) (x : E 2) :
    (∑ k, limitFlux P a U (fields u φ) k (s, x) * partialDeriv k ψ x) =
      ∑ i, u s i * formDensity P a (φ i) ψ (U s) x := by
  have hg (j : Fin 2) : fields u φ j.succ (s, x) = combine (u s) (fun i => partialDeriv j
      (φ i)) x := by
    fin_cases j <;> rfl
  have hj (j : Fin 2) : limitFlux P a U (fields u φ) j (s, x) = ∑ i, u s i *
      ((a x (U s) j * partialDeriv j (φ i) x + partialDeriv j (fun y => a y
          (U s) j) x * φ i x) / 2 -
        drift P x (U s) j * φ i x) := by
    unfold limitFlux
    rw [hg, show fields u φ 0 (s, x) = combine (u s) φ x from rfl, ← linear_flux]
    simp only [combine]; ring
  simp_rw [hj, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [formDensity, Finset.mul_sum, mul_assoc]

private lemma row_integral {m : ℕ} (P : Params) {a : E 2 → (Fin 3 → ℝ) → Fin 2 → ℝ}
    (ha : ∀ j, ContDiff ℝ 2 fun p : XW => a p.1 p.2 j) {Ω : Set (E 2)} (hΩ : Bornology.IsBounded Ω)
    (U : ℝ → Fin 3 → ℝ) (u : ℝ → Fin m → ℝ) {φ : Fin m → E 2 → ℝ} (hφ : ∀ i, IsTestFunctionOn univ
        (φ i))
    (i : Fin m) (s : ℝ) : (∫ x in Ω, ∑ k, limitFlux P a U (fields u φ) k (s, x) * partialDeriv k
        (φ i) x) =
      -evolutionMatrix P a Ω φ (U s) (u s) i := by
  simp_rw [finite_flux_row]
  have h j : IntegrableOn (fun x => u s j * formDensity P a (φ j) (φ i) (U s) x) Ω :=
    (int_cont_bounded hΩ ((formDensity_continuous P ha (hφ j).1 (hφ i)).comp
      ((continuous_const (y := U s)).prodMk continuous_id))).const_mul _
  rw [integral_finsetSum _ (fun j _ => h j)]
  simp [evolutionMatrix_apply, integral_const_mul, mul_comm]

private noncomputable def cum {Ω : Set (E 2)} (J : Fin 2 → ℝ × E 2 → ℝ) (ψ : E 2 → ℝ) (t : ℝ) :=
  ∑ j, ∫ p in cylinder t Ω, J j p * partialDeriv j ψ p.2

private lemma flux_l2 (P : Params) {a : E 2 → (Fin 3 → ℝ) → Fin 2 → ℝ}
    {Ω : Set (E 2)} (hΩ : IsBoundedLipschitzDomain Ω) (ha : ∀ j, ContDiff ℝ 2 fun p : XW =>
        a p.1 p.2 j)
    {T C : ℝ} {U : ℝ → Fin 3 → ℝ} (hUm : ∀ i, AEStronglyMeasurable (fun t => U t i)
        (volume.restrict (Ioo 0 T)))
    (hUb : ∀ t ∈ Icc 0 T, ∀ i, |U t i| ≤ C) {z : Fin 3 → ℝ × E 2 → ℝ}
    (hz : ∀ i, MemLp (z i) 2 (volume.restrict (cylinder T Ω))) (j : Fin 2) :
    MemLp (limitFlux P a U z j) 2 (volume.restrict (cylinder T Ω)) := by
  have hA := controlled_memLp_top hΩ hUm hUb (fun j => (ha j).continuous.div_const 2) j
  have hB := controlled_memLp_top hΩ hUm hUb (fun j =>
      ((spatial_partial_continuous (ha j) j).div_const 2).sub
    (drift_component_continuous P j)) j
  exact (hA.fun_mul (r := 2) (hz j.succ)).add (hB.fun_mul (r := 2) (hz 0))

private lemma cum_rep {Ω : Set (E 2)} (hΩ : Bornology.IsBounded Ω) {T : ℝ} (hT : 0 ≤ T)
    {J : Fin 2 → ℝ × E 2 → ℝ} (hJ : ∀ j, MemLp (J j) 2 (volume.restrict (cylinder T Ω)))
    {ψ : E 2 → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ContinuousOn (cum (Ω := Ω) J ψ) (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, cum (Ω := Ω) J ψ t =
      ∫ s in (0 : ℝ)..t, ∫ x in Ω, ∑ j, J j (s, x) * partialDeriv j ψ x := by
  have hψ₂ (j : Fin 2) : MemLp (partialDeriv j ψ) 2 (volume.restrict Ω) :=
    (memLp_two_iff_integrable_sq (partial_cont hψ j).aestronglyMeasurable).mpr
      (int_cont_bounded hΩ ((partial_cont hψ j).pow 2))
  have hkj (j) : IntegrableOn (fun p : ℝ × E 2 => J j p * partialDeriv j ψ p.2) (cylinder T Ω) := by
    apply (hJ j).integrable_mul (q := 2)
    rw [cylinder, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (hψ₂ j).comp_snd _
  have hsum := integrable_finsetSum Finset.univ (fun j _ => hkj j)
  let k (s : ℝ) := ∫ x in Ω, ∑ j, J j (s, x) * partialDeriv j ψ x
  have hk : IntervalIntegrable k volume 0 T := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mpr
    rw [cylinder, Measure.volume_eq_prod, ← Measure.prod_restrict] at hsum
    exact hsum.integral_prod_left
  have heq (t : ℝ) (ht : t ∈ Icc 0 T) : cum (Ω := Ω) J ψ t = ∫ s in (0 : ℝ)..t, k s := by
    have hsub : cylinder t Ω ⊆ cylinder T Ω := prod_mono (Ioo_subset_Ioo_right ht.2) Subset.rfl
    have hi := IntegrableOn.mono_set hsum hsub
    rw [cum, ← integral_finsetSum _ (fun j _ => (hkj j).mono_set hsub),
        intervalIntegral.integral_of_le ht.1,
      integral_Ioc_eq_integral_Ioo, cylinder, Measure.volume_eq_prod, ← Measure.prod_restrict]
    rw [IntegrableOn, cylinder, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
    exact integral_prod _ hi
  exact ⟨((uIcc_of_le hT) ▸ intervalIntegral.continuousOn_primitive_interval' hk
      left_mem_uIcc).congr heq, heq⟩

private lemma finite_moment_identity {m : ℕ} (P : Params) {a : E 2 → (Fin 3 → ℝ) → Fin 2 → ℝ}
    {Ω : Set (E 2)} (hΩ : IsBoundedLipschitzDomain Ω) (ha : ∀ j, ContDiff ℝ 2 fun p : XW =>
        a p.1 p.2 j)
    {T C : ℝ} (hT : 0 ≤ T) {U : ℝ → Fin 3 → ℝ} (hUm : ∀ i, AEStronglyMeasurable (fun t => U t i)
        (volume.restrict (Ioo 0 T)))
    (hUb : ∀ t ∈ Icc 0 T, ∀ i, |U t i| ≤ C) {φ : Fin m → E 2 → ℝ} (hφ : ∀ i, IsTestFunctionOn univ
        (φ i))
    (hgram : ∀ i j, (∫ x in Ω, φ i x * φ j x) = if i = j then 1 else 0) {u : ℝ → Fin m → ℝ}
        (hu : Continuous u)
    {b₀ : Fin m → ℝ} (hi : ∀ t ∈ Icc 0 T, u t = b₀ + ∫ s in (0 : ℝ)..t, evolutionMatrix P a Ω φ
        (U s) (u s))
    (t : ℝ) (ht : t ∈ Icc 0 T) (i : Fin m) : (∫ x in Ω, combine (u t) φ x * φ i x) =
      b₀ i - cum (Ω := Ω) (limitFlux P a U (fields u φ)) (φ i) t := by
  have hB : Continuous (evolutionMatrix P a Ω φ) := by
    apply continuous_finsetSum; intro i _
    apply continuous_finsetSum; intro j _
    exact (entry_continuous P ha Ω (hφ j).1 (hφ i)).neg.smul continuous_const
  have hU : AEMeasurable U (volume.restrict (Ioo 0 T)) := .of_eval fun i => (hUm i).aemeasurable
  let box : Set (Fin 3 → ℝ) := Icc (fun _ => -C) (fun _ => C)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := box) hB.continuousOn
  have hbound (t) (ht : t ∈ Icc 0 T) : ‖evolutionMatrix P a Ω φ (U t)‖ ≤ M :=
    hM (U t) ⟨fun i => (abs_le.mp (hUb t ht i)).1, fun i => (abs_le.mp (hUb t ht i)).2⟩
  let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i
  have hInt := lin_integrable (hB.comp_aestronglyMeasurable hU.aestronglyMeasurable) hbound u hu ht
  have hcoord := congrArg L (hi t ht)
  rw [L.map_add, ← L.intervalIntegral_comp_comm hInt] at hcoord
  rw [profile_moment hΩ.2.1 hφ hgram,
    (cum_rep hΩ.2.1 hT (flux_l2 P hΩ ha hUm hUb (fields_two hu hΩ.2.1 hφ T)) (hφ i).1).2 t ht]
  simp_rw [fun s => row_integral P ha hΩ.2.1 U u hφ i s, intervalIntegral.integral_neg,
      sub_neg_eq_add]
  exact hcoord

private lemma identify_slice_moment {Ω : Set (E 2)} {T : ℝ}
    {f : ℕ → ℝ × E 2 → ℝ} {z : ℝ × E 2 → ℝ} (hf : ∀ n, MemLp (f n) 2 (volume.restrict
        (cylinder T Ω)))
    (hz : MemLp z 2 (volume.restrict (cylinder T Ω))) (hw : WeakL2 (volume.restrict
        (cylinder T Ω)) f z)
    {ψ : E 2 → ℝ} (hψ : MemLp ψ 2 (volume.restrict Ω)) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 T))
    {B : ℝ} (hb : ∀ n, ∀ t ∈ Icc 0 T, ‖∫ x in Ω, f n (t, x) * ψ x‖ ≤ B)
    (hlim : ∀ t ∈ Icc 0 T, Tendsto (fun n => ∫ x in Ω, f n (t, x) * ψ x) atTop (𝓝 (g t))) :
    (fun t => ∫ x in Ω, z (t, x) * ψ x) =ᵐ[volume.restrict (Ioo 0 T)] g := by
  let μ := volume.restrict (Ioo 0 T)
  let ν := volume.restrict Ω
  have he : volume.restrict (cylinder T Ω) = μ.prod ν := (Measure.prod_restrict ..).symm
  rw [he] at hz hw
  simp_rw [he] at hf
  have hzI := (hz.integrable_mul (hψ.comp_snd μ)).integral_prod_left
  have hgi : Integrable g μ := hg.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ hzI hgi
  intro S hS _
  have h1 := weak_slice_integrals hf hz hw hψ hS
  have hm (n) := ((hf n).integrable_mul (hψ.comp_snd μ)).integral_prod_left.aestronglyMeasurable
  have ht : ∀ᵐ t ∂μ.restrict S, t ∈ Icc 0 T := ae_restrict_of_ae ((ae_restrict_mem (μ :=
      volume) measurableSet_Ioo).mono
    fun t h => Ioo_subset_Icc_self h)
  have h2 := tendsto_integral_of_dominated_convergence (μ := μ.restrict S) (fun _ => B)
    (fun n => (hm n).restrict) (integrable_const _) (fun n => ht.mono fun t ht => hb n t ht)
    (ht.mono fun t ht => hlim t ht)
  exact tendsto_nhds_unique h1 h2

private lemma total_ext {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {e : ι → H} (htot : Dense (Submodule.span ℝ (range e) : Set H)) {v w : H}
    (h : ∀ i, inner ℝ v (e i) = inner ℝ w (e i)) : v = w := by
  let L := (innerSL ℝ v - innerSL ℝ w : H →L[ℝ] ℝ)
  have hd : Submodule.span ℝ (range e) ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact sub_eq_zero.mpr (h i)
  apply ext_inner_right ℝ
  intro x
  apply sub_eq_zero.mp
  exact closure_minimal (t := (L.ker : Set H)) hd L.isClosed_ker (htot x)

private noncomputable def asL2 {X : Type*} [MeasurableSpace X] (ν : Measure X) (f : X → ℝ) :
    Lp ℝ 2 ν := by
  classical
  exact if h : MemLp f 2 ν then h.toLp f else 0

private lemma asL2_eq {X : Type*} [MeasurableSpace X] {ν : Measure X} {f : X → ℝ} (hf :
    MemLp f 2 ν) :
    asL2 ν f = hf.toLp f := by simp [asL2, hf]

private theorem nested_galerkin_trace (P : Params) {a : E 2 → (Fin 3 → ℝ) → Fin 2 → ℝ}
    {Ω : Set (E 2)} (hΩ : IsBoundedLipschitzDomain Ω) (ha : ∀ j, ContDiff ℝ 2 fun p : XW =>
        a p.1 p.2 j)
    {T c C : ℝ} (hT : 0 < T) (hc : 0 < c) {U : ℝ → Fin 3 → ℝ}
    (hUm : ∀ i, AEStronglyMeasurable (fun t => U t i) (volume.restrict (Ioo 0 T)))
    (hUb : ∀ t ∈ Icc 0 T, ∀ i, |U t i| ≤ C)
    (hell : ∀ x ∈ Ω, ∀ t ∈ Icc 0 T, ∀ j, c ≤ a x (U t) j) {f₀ : E 2 → ℝ} (hf₀ : MemLp f₀ 2
        (volume.restrict Ω))
    {ψ : ℕ → E 2 → ℝ} (hψ : ∀ k, IsTestFunctionOn univ (ψ k))
    (hgram : ∀ i j, (∫ x in Ω, ψ i x * ψ j x) = if i = j then 1 else 0)
    (htot : Dense (Submodule.span ℝ (range (fun k => asL2 (volume.restrict Ω)
        (ψ k))) : Set (Lp ℝ 2 (volume.restrict Ω)))) :
    ∃ (z : Fin 3 → ℝ × E 2 → ℝ) (W : ℝ → Lp ℝ 2 (volume.restrict Ω)),
      (∀ j, MemLp (z j) 2 (volume.restrict (cylinder T Ω))) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ j, MathlibExt.Analysis.PDE.CylinderSobolev.IsWeakDerivOn Ω
        (Pi.single j 1) (fun x => z 0 (t, x)) (fun x => z j.succ (t, x))) ∧
      (∀ y, Continuous (fun t => inner ℝ (W t) y)) ∧ W 0 = hf₀.toLp f₀ ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), W t = asL2 (volume.restrict Ω) (fun x => z 0 (t, x))) ∧
      ∀ t ∈ Icc 0 T, ∀ k, inner ℝ (W t) (asL2 (volume.restrict Ω) (ψ k)) =
        (∫ x in Ω, ψ k x * f₀ x) - cum (Ω := Ω) (limitFlux P a U z) (ψ k) t := by
  let ν := volume.restrict Ω
  let φ (m : ℕ) (i : Fin m) := ψ i.val
  have hφ m i : IsTestFunctionOn univ (φ m i) := hψ _
  have hG m (i j : Fin m) : (∫ x in Ω, φ m i x * φ m j x) = if i = j then 1 else 0 := by
    simpa only [φ, Fin.ext_iff] using hgram i.val j.val
  obtain ⟨u, B, hB, hs, σ, hσ, z, hw⟩ := galerkin_weak_limit P hΩ ha hT.le hc hUm hUb hell hf₀ hφ hG
  let F n := fields (u (σ n)) (φ (σ n))
  let val (n : ℕ) (t : ℝ) := asL2 ν (fun x => F n 0 (t, x))
  let e k := asL2 ν (ψ k)
  let g k t := (∫ x in Ω, ψ k x * f₀ x) - cum (Ω := Ω) (limitFlux P a U z) (ψ k) t
  have hF n j := fields_two (hs (σ n)).1 hΩ.2.1 (hφ (σ n)) T j
  have hν {p : E 2 → ℝ} (hp : Continuous p) : MemLp p 2 ν :=
    (memLp_two_iff_integrable_sq hp.aestronglyMeasurable).mpr (int_cont_bounded hΩ.2.1 (hp.pow 2))
  have hL (n t) : MemLp (fun x => F n 0 (t, x)) 2 ν := hν
    ((fields_cont (hs (σ n)).1 (hφ (σ n)) 0).comp ((continuous_const (y :=
        t)).prodMk continuous_id))
  have hpair n t k : inner ℝ (val n t) (e k) = ∫ x in Ω, F n 0 (t, x) * ψ k x := by
    dsimp only [val, e]
    rw [asL2_eq (hL n t), asL2_eq (hν (hψ k).1.continuous), l2_pair]
  let M := |B * ∫ x in Ω, f₀ x ^ 2| + 1
  have hbd n t (ht : t ∈ Icc 0 T) : ‖val n t‖ ≤ M := by
    have hdpos : 0 ≤ ∫ s in (0 : ℝ)..T, gradCost Ω (φ (σ n)) (u (σ n) s) :=
      intervalIntegral.integral_nonneg hT.le fun _ _ => integral_nonneg fun _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq := ((le_add_of_nonneg_right hdpos).trans ((hs (σ n)).2.2 t ht))
    change (∫ x in Ω, F n 0 (t, x) ^ 2) ≤ _ at hsq
    rw [← l2_sq (hL n t), ← asL2_eq] at hsq
    dsimp only [M, val]; nlinarith [sq_nonneg (‖asL2 ν (fun x => F n 0 (t, x))‖ - 1 / 2),
      le_abs_self (B * ∫ x in Ω, f₀ x ^ 2)]
  have hgc (k) : ContinuousOn (g k) (Icc 0 T) := continuousOn_const.sub
    (cum_rep hΩ.2.1 hT.le (flux_l2 P hΩ ha hUm hUb (fun i => (hw i).1)) (hψ k).1).1
  have hlim k t (ht : t ∈ Icc 0 T) : Tendsto (fun n => ∫ x in Ω, F n 0 (t, x) * ψ k x) atTop (𝓝
      (g k t)) := by
    have hcum := cumulative_flux_limit P hΩ ha hUm hUb hF (fun i => (hw i).1) (fun i =>
        (hw i).2) ht.2 (hψ k).1
    apply (tendsto_const_nhds.sub hcum).congr'
    filter_upwards [hσ.tendsto_atTop.eventually (eventually_gt_atTop k)] with n hn
    exact (finite_moment_identity P hΩ ha hT.le hUm hUb (hφ (σ n)) (hG (σ n)) (hs (σ n)).1
      (hs (σ n)).2.1 t ht ⟨k, hn⟩).symm
  obtain ⟨w, _, htr, hcont⟩ := realize_weak_trace (X := Icc 0 T) (fun n t => val n t.val) e
    (fun k t => g k t.val) (fun n t => hbd n _ t.2) htot
        (fun k => continuousOn_iff_continuous_domRestrict.mp (hgc k))
    (fun k t => by simpa only [hpair] using! hlim k t.val t.2)
  let W (t : ℝ) := w (projIcc 0 T hT.le t)
  have hW t (ht : t ∈ Icc 0 T) k : inner ℝ (W t) (e k) = g k t := by
    simpa only [W, projIcc_of_mem hT.le ht] using! htr ⟨t, ht⟩ k
  refine ⟨z, W, fun i => (hw i).1, limit_weak_derivatives hΩ hφ (fun m => (hs m).1) (fun i =>
      (hw i).1)
    (fun i => (hw i).2), fun y => (hcont y).comp continuous_projIcc, ?_, ?_, hW⟩
  · apply total_ext htot
    intro k
    change inner ℝ (W 0) (e k) = inner ℝ (hf₀.toLp _) (e k)
    rw [hW 0 ⟨le_rfl, hT.le⟩]
    dsimp only [g, e]
    rw [asL2_eq (hν (hψ k).1.continuous), l2_pair]
    simp [cum, cylinder, mul_comm]
  · have hbn (k n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) : ‖∫ x in Ω, F n 0 (t, x) * ψ k x‖ ≤ M * ‖e k‖ :=
        by
      rw [← hpair]
      exact (norm_inner_le_norm (𝕜 := ℝ) ..).trans (mul_le_mul_of_nonneg_right (hbd n t ht)
          (norm_nonneg _))
    have hm k := identify_slice_moment (f := fun n => F n 0) (fun n => hF n 0) (hw 0).1 (hw 0).2
      (hν (hψ k).1.continuous) (hgc k) (hbn k) (hlim k)
    have hz := (hw 0).1
    rw [cylinder, Measure.volume_eq_prod, ← Measure.prod_restrict] at hz
    filter_upwards [ae_all_iff.mpr hm, memLp_slices hz, ae_restrict_mem (μ :=
        volume) measurableSet_Ioo] with t ht hs' ht'
    apply total_ext htot
    intro k
    change inner ℝ (W t) (e k) = inner ℝ _ (e k)
    rw [hW t (Ioo_subset_Icc_self ht')]
    dsimp only [e]
    rw [asL2_eq hs', asL2_eq (hν (hψ k).1.continuous), l2_pair]
    exact (ht k).symm

end WeakRepresentative

section FullTrial
open MeasureTheory Set Topology Filter InnerProductSpace
open TrialFamily (Tests L2Ω JetΩ R J)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)

private lemma primitive_sq {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : MemLp f 2 μ) : (∫ x, f x ∂μ) ^ 2 ≤ μ.real univ * ∫ x, f x ^ 2 ∂μ := by
  have h1 : MemLp (fun _ : X => (1 : ℝ)) 2 μ := memLp_const 1
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℝ) (h1.toLp _) (hf.toLp _)) 2
  simpa only [l2_pair, one_mul, Real.norm_eq_abs, sq_abs, mul_pow, l2_sq, one_pow, integral_const,
    smul_eq_mul, mul_one] using h

private lemma time_primitive_l2 {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y} [SFinite ν] {F : X × Y → ℝ}
    (hF : MemLp F 2 (μ.prod ν)) : MemLp (fun y => ∫ x, F (x, y) ∂μ) 2 ν ∧
      (∫ y, (∫ x, F (x, y) ∂μ) ^ 2 ∂ν) ≤ μ.real univ * ∫ p, F p ^ 2 ∂μ.prod ν := by
  have hmm := hF.aestronglyMeasurable.prod_swap.integral_prod_right'
  have hI : Integrable (fun y => ∫ x, F (x, y) ^ 2 ∂μ) ν := hF.integrable_sq.integral_prod_right
  have hs : ∀ᵐ y ∂ν, MemLp (fun x => F (x, y)) 2 μ := by
    filter_upwards [hF.aestronglyMeasurable.prod_swap.prodMk_left,
        hF.integrable_sq.prod_left_ae] with y hy hiy
    exact (memLp_two_iff_integrable_sq hy).mpr hiy
  have hb := hs.mono fun y hy => primitive_sq hy
  have hpos y : 0 ≤ (∫ x, F (x, y) ∂μ) ^ 2 := sq_nonneg _
  have hi : Integrable (fun y => (∫ x, F (x, y) ∂μ) ^ 2) ν :=
      (hI.const_mul (μ.real univ)).mono' (hmm.pow 2) (by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (hpos _)] using hb)
  refine ⟨(memLp_two_iff_integrable_sq hmm).mpr hi, ?_⟩
  rw [integral_prod_symm _ hF.integrable_sq, ← integral_const_mul]
  exact integral_mono_ae hi (hI.const_mul _) hb

private noncomputable def timeFlux {Ω : Set (E 2)} (F : Fin 2 → ℝ × E 2 → ℝ) (t : ℝ) (j : Fin 2) :
    L2Ω Ω :=
  asL2 (volume.restrict Ω) (fun x => ∫ r in Ioo 0 t, F j (r, x))

private lemma timeFlux_spec {Ω : Set (E 2)} {T t : ℝ} (ht : t ≤ T) {F : Fin 2 → ℝ × E 2 → ℝ}
    (hF : ∀ j, MemLp (F j) 2 (volume.restrict (cylinder T Ω))) {g : E 2 → ℝ}
    (hg : MemLp g 2 (volume.restrict Ω)) (j : Fin 2) : inner ℝ (timeFlux (Ω :=
        Ω) F t j) (hg.toLp g) =
      ∫ p in cylinder t Ω, F j p * g p.2 := by
  let μ := volume.restrict (Ioo 0 t)
  let ν := volume.restrict Ω
  have hs : cylinder t Ω ⊆ cylinder T Ω := prod_mono (Ioo_subset_Ioo_right ht) Subset.rfl
  have hf : MemLp (F j) 2 (μ.prod ν) := by
    rw [Measure.prod_restrict]; exact (hF j).mono_measure (Measure.restrict_mono hs le_rfl)
  have hi : Integrable (fun p => F j p * g p.2) (μ.prod ν) := hf.integrable_mul (hg.comp_snd μ)
  rw [timeFlux, asL2_eq (time_primitive_l2 hf).1, l2_pair, cylinder, Measure.volume_eq_prod,
      ← Measure.prod_restrict,
    integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards with x using (integral_mul_const (g x) _).symm

private noncomputable def tracePair {D : Set (E 2)} (b : L2Ω D) (F : Fin 2 → L2Ω D) :
    JetΩ D →L[ℝ] ℝ :=
  (innerSL ℝ b).comp (ContinuousLinearMap.fst ℝ _ _) +
    ∑ j, (innerSL ℝ (F j)).comp ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ _ _))

private lemma tracePair_apply {D : Set (E 2)} (b : L2Ω D) (F : Fin 2 → L2Ω D) (q : JetΩ D) :
    tracePair b F q = inner ℝ b q.1 + ∑ j, inner ℝ (F j) (q.2 j) := by simp [tracePair]

private lemma RJ {D : Set (E 2)} (p : Tests) (k : Fin 2) :
    (J D p).2 k = asL2 (volume.restrict D) (partialDeriv k p) := by
  change R D (TrialFamily.dTest k p) = _
  have hf : (⇑(TrialFamily.dTest k p) : E 2 → ℝ) = partialDeriv k p :=
      funext (TrialFamily.dTest_apply k p)
  rw [← hf, asL2_eq (TrialFamily.test_two D _)]; rfl

private lemma tracePair_test {Ω : Set (E 2)} {T t : ℝ} (ht : t ≤ T) {F : Fin 2 → ℝ × E 2 → ℝ}
    (hF : ∀ j, MemLp (F j) 2 (volume.restrict (cylinder T Ω))) {f₀ : E 2 → ℝ} (hf₀ : MemLp f₀ 2
        (volume.restrict Ω))
    (W : L2Ω Ω) (p : Tests) : tracePair (W - hf₀.toLp f₀) (timeFlux F t) (J Ω p) =
      inner ℝ W (R Ω p) - (∫ x in Ω, p x * f₀ x) + cum (Ω := Ω) F p t := by
  rw [tracePair_apply, inner_sub_left]
  congr 1
  · change _ - inner ℝ (hf₀.toLp _) ((TrialFamily.test_two Ω p).toLp _) = _
    rw [l2_pair]; congr 1
    exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  · unfold cum
    apply Finset.sum_congr rfl
    intro j _
    have hg : MemLp (partialDeriv j p) 2 (volume.restrict Ω) :=
      ((p.contDiff.continuous_fderiv (by simp)).clm_apply
          continuous_const).memLp_of_hasCompactSupport
        (p.hasCompactSupport.fderiv_apply ℝ _)
    rw [RJ, asL2_eq hg, timeFlux_spec ht hF hg]

private theorem unrestricted_trace (P : Params) {a : E 2 → (Fin 3 → ℝ) → Fin 2 → ℝ}
    {Ω : Set (E 2)} (hΩ : IsBoundedLipschitzDomain Ω) (hne : Ω.Nonempty)
    (ha : ∀ j, ContDiff ℝ 2 fun p : XW => a p.1 p.2 j)
    {T c C : ℝ} (hT : 0 < T) (hc : 0 < c) {U : ℝ → Fin 3 → ℝ}
    (hUm : ∀ i, AEStronglyMeasurable (fun t => U t i) (volume.restrict (Ioo 0 T)))
    (hUb : ∀ t ∈ Icc 0 T, ∀ i, |U t i| ≤ C)
    (hell : ∀ x ∈ Ω, ∀ t ∈ Icc 0 T, ∀ j, c ≤ a x (U t) j) {f₀ : E 2 → ℝ} (hf₀ : MemLp f₀ 2
        (volume.restrict Ω)) :
    ∃ (z : Fin 3 → ℝ × E 2 → ℝ) (W : ℝ → L2Ω Ω),
      (∀ j, MemLp (z j) 2 (volume.restrict (cylinder T Ω))) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ j, MathlibExt.Analysis.PDE.CylinderSobolev.IsWeakDerivOn Ω
        (Pi.single j 1) (fun x => z 0 (t, x)) (fun x => z j.succ (t, x))) ∧
      (∀ y, Continuous (fun t => inner ℝ (W t) y)) ∧ W 0 = hf₀.toLp f₀ ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), W t = asL2 (volume.restrict Ω) (fun x => z 0 (t, x))) ∧
      ∀ t ∈ Icc 0 T, ∀ p : Tests, inner ℝ (W t) (R Ω p) =
        (∫ x in Ω, p x * f₀ x) - cum (Ω := Ω) (limitFlux P a U z) p t := by
  obtain ⟨e, hon, htotal, hjet⟩ := TrialFamily.trial_sequence hΩ.1 hΩ.2.1 hne
  let ψ (k : ℕ) := (e k : E 2 → ℝ)
  have hψ k : IsTestFunctionOn univ (ψ k) :=
      ⟨(e k).contDiff, (e k).hasCompactSupport, subset_univ _⟩
  have hg i j := orthonormal_iff_ite.mp hon i j
  have hgram (i j : ℕ) : (∫ x in Ω, ψ i x * ψ j x) = if i = j then 1 else 0 :=
    (l2_pair (TrialFamily.test_two Ω (e i)) (TrialFamily.test_two Ω (e j))).symm.trans (hg i j)
  have hR (k) : asL2 (volume.restrict Ω) (ψ k) = R Ω (e k) := asL2_eq (TrialFamily.test_two Ω (e k))
  obtain ⟨z, W, hz, hd, hcW, h0, hrep, hm⟩ :=
      nested_galerkin_trace P hΩ ha hT hc hUm hUb hell hf₀ hψ hgram
    (by simpa only [hR] using! htotal)
  refine ⟨z, W, hz, hd, hcW, h0, hrep, fun t ht p => ?_⟩
  let F := limitFlux P a U z
  have hF := flux_l2 P hΩ ha hUm hUb hz
  let L := tracePair (W t - hf₀.toLp _) (timeFlux F t)
  have hker : Submodule.span ℝ (range fun k => J Ω (e k)) ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    change tracePair _ _ _ = 0
    rw [tracePair_test ht.2 hF hf₀, ← hR, hm t ht]; ring
  have hmem : J Ω p ∈ L.ker := (closure_minimal (t :=
      (L.ker : Set (JetΩ Ω))) hker L.isClosed_ker) (hjet p)
  change tracePair _ _ _ = 0 at hmem
  rw [tracePair_test ht.2 hF hf₀] at hmem
  linarith

end FullTrial

-- Integrate one-sided energy differences at interior test times.
namespace EndpointWindow
open MeasureTheory Filter Set Topology

private theorem clamped_telescoping {s t h : ℝ} (hh : 0 < h) (hlen : s + h ≤ t) {E : ℝ → ℝ}
    (hE : IntegrableOn E (Icc s t)) :
    IntervalIntegrable (fun r => E r - E (max s (r - h))) volume s t ∧
    (∫ r in s..t, E r - E (max s (r - h))) = (∫ r in t - h..t, E r) - h * E s := by
  have hs : s ≤ s + h := by linarith
  have hab : s ≤ t := hs.trans hlen
  have hsplit : t - h ∈ Icc s t := ⟨by linarith, by linarith⟩
  have hi {x y : ℝ} (hx : x ∈ Icc s t) (hy : y ∈ Icc s t) : IntervalIntegrable E volume x y :=
    (hE.mono_set (uIcc_subset_Icc hx hy)).intervalIntegrable
  have h1 : EqOn (fun _ => E s) (fun r => E (max s (r - h))) (uIcc s (s + h)) := by
    rw [uIcc_of_le hs]; intro r hr; dsimp; rw [max_eq_left (by linarith [hr.2])]
  have h2 : EqOn (fun r => E (r - h)) (fun r => E (max s (r - h))) (uIcc (s + h) t) := by
    rw [uIcc_of_le hlen]; intro r hr; dsimp; rw [max_eq_right (by linarith [hr.1])]
  have hj1 := (intervalIntegrable_const (μ := volume)).congr (h1.mono uIoc_subset_uIcc)
  have htrans : IntervalIntegrable (fun r => E (r - h)) volume (s + h) t := by
    simpa using (hi (x := s) ⟨le_rfl, hab⟩ hsplit).comp_sub_right h
  have hj2 := htrans.congr (h2.mono uIoc_subset_uIcc)
  have hj := hj1.trans hj2
  have hfull := hi (x := s) (y := t) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
  refine ⟨hfull.sub hj, ?_⟩
  rw [intervalIntegral.integral_sub hfull hj,
      ← intervalIntegral.integral_add_adjacent_intervals hj1 hj2,
    ← intervalIntegral.integral_congr h1, ← intervalIntegral.integral_congr h2,
    intervalIntegral.integral_comp_sub_right, intervalIntegral.integral_const, smul_eq_mul,
        add_sub_cancel_left,
    add_sub_cancel_right, ← intervalIntegral.integral_add_adjacent_intervals (hi ⟨le_rfl,
        hab⟩ hsplit) (hi hsplit ⟨hab, le_rfl⟩)]
  ring

private lemma avg_at_zero {K : ℝ → ℝ} (hc : Continuous K) :
    Tendsto (fun h : ℝ => h⁻¹ * ∫ r in (0 : ℝ)..h, K r) (𝓝[>] 0) (𝓝 (K 0)) := by
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (0 : ℝ) 0)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  simpa only [zero_add, intervalIntegral.integral_same, sub_zero,
      smul_eq_mul] using hd.tendsto_slope_zero_right

private theorem terminal_bound {s t : ℝ} (hst : s < t) {E ℓ K : ℝ → ℝ} (hE :
    IntegrableOn E (Icc s t))
    (hℓ : Continuous ℓ) (htouch : ℓ t = E t) (hminor : ∀ r ∈ Icc s t, ℓ r ≤ E r)
    (hK : Continuous K)
    (hstep : ∀ h, 0 < h → s + h ≤ t → (∫ r in s..t, E r - E (max s (r - h))) ≤ ∫ q in (0 : ℝ)..h,
        K q) :
    E t - E s ≤ K 0 := by
  have havg := avg_at_zero (K := fun q : ℝ => ℓ (t - q))
      (hℓ.comp (continuous_const.sub continuous_id))
  change Tendsto (fun h : ℝ => h⁻¹ * ∫ q in (0 : ℝ)..h, ℓ (t - q)) _ (𝓝 (ℓ (t - 0))) at havg
  simp_rw [intervalIntegral.integral_comp_sub_left ℓ t, sub_zero] at havg
  rw [← htouch]
  apply le_of_tendsto_of_tendsto (havg.sub_const (E s)) (avg_at_zero hK)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
      (sub_pos.mpr hst))] with h hh hsmall
  have hp : 0 < h := hh
  have hb : s + h ≤ t := by change h < t - s at hsmall; linarith
  have hr : uIcc (t - h) t ⊆ Icc s t := uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨hst.le, le_rfl⟩
  have hlo := intervalIntegral.integral_mono_on (by linarith : t - h ≤ t)
      (hℓ.intervalIntegrable _ _)
    ((hE.mono_set hr).intervalIntegrable) (fun r hr' => hminor r (hr (Icc_subset_uIcc hr')))
  have hineq := hstep h hp hb
  rw [(clamped_telescoping hp hb hE).2] at hineq
  have h' := mul_le_mul_of_nonneg_left ((sub_le_sub_right hlo _).trans hineq) (inv_nonneg.mpr hp.le)
  calc
    _ = h⁻¹ * ((∫ r in t - h..t, ℓ r) - h * E s) := by field_simp
    _ ≤ _ := h'

open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
private abbrev X := ℝ × E 2
private local instance volInvariant : (volume : Measure X).IsAddLeftInvariant where
  map_add_left_eq_self z := ((measurePreserving_add_left volume z.1).prod
      (measurePreserving_add_left volume z.2)).map_eq
private def shift (q : ℝ) (p : X) : X := (-q, 0) + p
private lemma shift_mp (q : ℝ) : MeasurePreserving (shift q) volume volume :=
    measurePreserving_add_left volume _
private lemma shift_formula (q : ℝ) (p : X) : shift q p = (p.1 - q, p.2) :=
    by ext <;> simp [shift, sub_eq_add_neg, add_comm]
private noncomputable def corr (f g : X → ℝ) (q : ℝ) := ∫ p, f (shift q p) * g p

private lemma corr_cont {f g : X → ℝ} (hf : MemLp f 2) (hg : MemLp g 2) : Continuous (corr f g) :=
    by
  have hp2 : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have hreg : (volume : Measure X).InnerRegularCompactLTTop := inferInstance
  have hloc : IsLocallyFiniteMeasure (volume : Measure X) := inferInstance
  have hinv : VAddInvariantMeasure X X (volume : Measure X) := inferInstance
  have hact : ContinuousVAdd (DomAddAct X) (Lp ℝ 2 (volume : Measure X)) := inferInstance
  let x := hf.toLp f
  let y := hg.toLp g
  have hshiftC : Continuous (fun q : ℝ => DomAddAct.mk ((-q, 0) : X)) :=
    DomAddAct.continuous_mk.comp (continuous_neg.prodMk (continuous_const (y := (0 : E 2))))
  have hC : Continuous fun q : ℝ => DomAddAct.mk ((-q, 0) : X) +ᵥ x :=
    hshiftC.vadd (continuous_const (y := x))
  have he (q : ℝ) : inner ℝ (DomAddAct.mk ((-q, 0) : X) +ᵥ x) y = corr f g q := by
    rw [L2.inner_def, corr]
    dsimp only [x, y]
    rw [DomAddAct.mk_vadd_toLp]
    apply integral_congr_ae
    filter_upwards [(hf.comp_measurePreserving (shift_mp q)).coeFn_toLp,
        hg.coeFn_toLp] with p hp hpg
    change (MemLp.toLp (f ∘ shift q) _) p = _ at hp
    change inner ℝ ((hf.comp_measurePreserving (shift_mp q)).toLp _ p) ((hg.toLp _) p) = f
        (shift q p) * g p
    rw [hp, hpg]; simp [mul_comm]
  simpa only [funext he] using! (hC.inner (𝕜 := ℝ) (continuous_const (y := y)))

private lemma shifted_fubini {f g : X → ℝ} (hf : MemLp f 2) (hg : MemLp g 2) (h : ℝ) :
    Integrable (fun z : ℝ × X => f (shift z.1 z.2) * g z.2) ((volume.restrict
        (Ioo 0 h)).prod volume) := by
  let μ := volume.restrict (Ioo 0 h)
  have hm : Measurable (fun z : ℝ × X => shift z.1 z.2) := by unfold shift; fun_prop
  have hmp := QuasiMeasurePreserving.prod_of_right (μ := μ) (ν :=
      (volume : Measure X)) hm.aemeasurable
    (ae_of_all μ fun q => (shift_mp q).quasiMeasurePreserving)
  have hmeas := (hf.aestronglyMeasurable.comp_quasiMeasurePreserving hmp).mul
      (hg.aestronglyMeasurable.comp_snd (μ := μ))
  apply (integrable_prod_iff hmeas).mpr
  constructor
  · exact ae_of_all μ fun q => (hf.comp_measurePreserving (shift_mp q)).integrable_mul hg
  · change Integrable (fun q : ℝ => ∫ p : X, ‖f (shift q p) * g p‖) μ
    have hc := corr_cont hf.norm hg.norm
    have hi := (hc.continuousOn.integrableOn_Icc (a :=
        (0 : ℝ)) (b := h) (μ := volume)).mono_set Ioo_subset_Icc_self
    change Integrable (fun q : ℝ => ∫ p : X, ‖f (shift q p)‖ * ‖g p‖) μ at hi
    simpa only [Real.norm_eq_abs, abs_mul] using hi

private def box (s t : ℝ) (Ω : Set (E 2)) : Set X := Ioo s t ×ˢ Ω

private lemma cutoff_integral {F G : X → ℝ} {Ω : Set (E 2)} {s t h : ℝ} (hp : 0 < h)
    {r : ℝ} (hr : r ∈ Ioo s t) {x : E 2} (hx : x ∈ Ω) :
    (∫ q in Ioo 0 h, (box s t Ω).indicator F (shift q (r, x)) * (box s t Ω).indicator G (r, x)) =
      (∫ τ in Ioo (max s (r - h)) r, F (τ, x)) * G (r, x) := by
  have hQ : (r, x) ∈ box s t Ω := ⟨hr, hx⟩
  rw [indicator_of_mem hQ, integral_mul_const]
  congr 1
  let f τ := (Ioo s t).indicator (fun l => F (l, x)) τ
  have he q : (box s t Ω).indicator F (shift q (r, x)) = f (r - q) := by
    rw [shift_formula]; by_cases hm : r - q ∈ Ioo s t
    · simp [f, box, hm, hx]
    · simp [f, box, hm, hx]
  simp_rw [he]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hp.le,
    intervalIntegral.integral_comp_sub_left, sub_zero, intervalIntegral.integral_of_le
        (by linarith : r - h ≤ r),
    integral_Ioc_eq_integral_Ioo, show f = (Ioo s t).indicator (fun l => F (l, x)) from rfl,
    integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        Ioo_inter_Ioo,
    min_eq_right hr.2.le]

private noncomputable def innerWin (F G : X → ℝ) (Ω : Set (E 2)) (s h r : ℝ) :=
  ∫ x in Ω, (∫ τ in Ioo (max s (r - h)) r, F (τ, x)) * G (r, x)

private theorem window_fubini {s t h : ℝ} {Ω : Set (E 2)} (hΩ : MeasurableSet Ω) (hp : 0 < h)
    {F G : X → ℝ} (hF : MemLp F 2 (volume.restrict (box s t Ω))) (hG : MemLp G 2 (volume.restrict
        (box s t Ω))) :
    IntegrableOn (innerWin F G Ω s h) (Ioo s t) ∧
      (∫ r in Ioo s t, innerWin F G Ω s h r) =
        ∫ q in Ioo 0 h, corr ((box s t Ω).indicator F) ((box s t Ω).indicator G) q := by
  let Q := box s t Ω
  have hQ : MeasurableSet Q := measurableSet_Ioo.prod hΩ
  let L (z : ℝ × X) := Q.indicator F (shift z.1 z.2) * Q.indicator G z.2
  have hi : Integrable L ((volume.restrict (Ioo 0 h)).prod volume) := shifted_fubini
    ((memLp_indicator_iff_restrict hQ.nullMeasurableSet).mpr hF)
        ((memLp_indicator_iff_restrict hQ.nullMeasurableSet).mpr hG) h
  let V (p : X) := ∫ q in Ioo 0 h, L (q, p)
  have hV : Integrable V := hi.integral_prod_right
  have H (p : X) (hpQ : p ∈ Q) : V p = (∫ τ in Ioo (max s (p.1 - h)) p.1, F (τ, p.2)) * G p :=
    cutoff_integral hp hpQ.1 hpQ.2
  have hnon (p : X) (hpQ : p ∉ Q) : V p = 0 := by simp [V, L, indicator_of_notMem hpQ]
  have hf : IntegrableOn (fun p : X => (∫ τ in Ioo (max s (p.1 - h)) p.1, F (τ, p.2)) * G p) Q :=
    hV.integrableOn.congr (ae_restrict_of_forall_mem hQ H)
  have hprod : volume.restrict Q = (volume.restrict (Ioo s t)).prod (volume.restrict Ω) :=
      (Measure.prod_restrict ..).symm
  rw [IntegrableOn, hprod] at hf
  refine ⟨hf.integral_prod_left, ?_⟩
  calc
    _ = ∫ p in Q, (∫ τ in Ioo (max s (p.1 - h)) p.1, F (τ, p.2)) * G p := by
      rw [hprod]; exact (integral_prod _ hf).symm
    _ = ∫ p in Q, V p := integral_congr_ae (ae_restrict_of_forall_mem hQ fun p hpQ =>
        (H p hpQ).symm)
    _ = ∫ p, V p := setIntegral_eq_integral_of_forall_compl_eq_zero hnon
    _ = ∫ q in Ioo 0 h, corr (Q.indicator F) (Q.indicator G) q := by
      exact (integral_prod_symm L hi).symm.trans (integral_prod L hi)

private theorem one_sided_energy {s t : ℝ} (hst : s < t) {Ω : Set (E 2)} (hΩ : MeasurableSet Ω)
    {F G : Fin 2 → X → ℝ} (hF : ∀ j, MemLp (F j) 2 (volume.restrict (box s t Ω)))
    (hG : ∀ j, MemLp (G j) 2 (volume.restrict (box s t Ω))) {E ℓ : ℝ → ℝ} (hE : IntegrableOn E
        (Icc s t))
    (hℓ : Continuous ℓ) (htouch : ℓ t = E t) (hminor : ∀ r ∈ Icc s t, ℓ r ≤ E r)
    (htest : ∀ᵐ r ∂volume.restrict (Ioo s t), ∀ u ∈ Icc s r, E r - E u ≤
      -(∑ j, ∫ x in Ω, (∫ τ in Ioo u r, F j (τ, x)) * G j (r, x))) :
    E t - E s ≤ -(∑ j, ∫ p in box s t Ω, F j p * G j p) := by
  let Q := box s t Ω
  have hQ : MeasurableSet Q := measurableSet_Ioo.prod hΩ
  let K (q : ℝ) := -(∑ j, corr (Q.indicator (F j)) (Q.indicator (G j)) q)
  have hc (j : Fin 2) : Continuous (corr (Q.indicator (F j)) (Q.indicator (G j))) :=
    corr_cont ((memLp_indicator_iff_restrict hQ.nullMeasurableSet).mpr (hF j))
      ((memLp_indicator_iff_restrict hQ.nullMeasurableSet).mpr (hG j))
  have hzero j : corr (Q.indicator (F j)) (Q.indicator (G j)) 0 = ∫ p in Q, F j p * G j p := by
    rw [corr, ← integral_indicator hQ]
    apply integral_congr_ae; filter_upwards with p
    have h0 : shift 0 p = p := by simp [shift]
    by_cases hp : p ∈ Q <;> simp [h0, hp]
  change E t - E s ≤ -(∑ j, ∫ p in Q, F j p * G j p)
  rw [← show K 0 = -(∑ j, ∫ p in Q, F j p * G j p) by simp [K, hzero]]
  apply terminal_bound hst hE hℓ htouch hminor ((continuous_finsetSum _ fun j _ => hc j).neg)
  intro h hp hlen
  have H (j : Fin 2) := window_fubini hΩ hp (hF j) (hG j)
  have hI := (intervalIntegrable_iff_integrableOn_Ioo_of_le hst.le).mp
      (clamped_telescoping hp hlen hE).1
  have hi := (integrable_finsetSum Finset.univ fun j _ => (H j).1).neg
  have hineq := integral_mono_ae hI hi (htest.and (ae_restrict_mem (μ :=
      volume) measurableSet_Ioo) |>.mono
    (fun r ⟨hr, hr'⟩ => hr (max s (r - h)) ⟨le_max_left _ _, max_le hr'.1.le (by linarith)⟩))
  rw [intervalIntegral.integral_of_le hst.le, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hp.le, integral_Ioc_eq_integral_Ioo]
  calc
    _ ≤ ∫ r in Ioo s t, -(∑ j, innerWin (F j) (G j) Ω s h r) := hineq
    _ = ∫ q in Ioo 0 h, K q := by
      simp only [K, integral_neg, integral_finsetSum _ (fun j _ => (H j).1),
        integral_finsetSum _ (fun j _ => ((hc j).continuousOn.integrableOn_Icc (μ := volume)
          (a := 0) (b := h)).mono_set Ioo_subset_Icc_self), fun j => (H j).2, Q]

end EndpointWindow

section EnergyEvolution
open Set MeasureTheory Filter Topology InnerProductSpace
open TrialFamily (L2Ω JetΩ Tests J R)
open EndpointWindow (box)
open MathlibExt.Analysis.PDE.CylinderSobolev (IsWeakDerivOn)

private lemma test_jet_mem {Ω : Set (E 2)} (hΩ : IsBoundedLipschitzDomain Ω) {v : E 2 → ℝ} {g :
    Fin 2 → E 2 → ℝ}
    (hv : MemLp v 2 (volume.restrict Ω)) (hg : ∀ j, MemLp (g j) 2 (volume.restrict Ω))
    (hd : ∀ j, IsWeakDerivOn Ω (Pi.single j 1) v (g j)) :
    (hv.toLp _, fun j => (hg j).toLp _) ∈ (J Ω).range.topologicalClosure := by
  obtain ⟨w, hw, hv', hg'⟩ := SpatialDensity.smooth_tests_dense_h1 hΩ hv hg hd
  let p (n : ℕ) : Tests := ⟨w n, (hw n).1, (hw n).2.1, subset_univ _⟩
  apply mem_closure_iff_seq_limit.mpr
  refine ⟨fun n => J Ω (p n), fun n => ⟨p n, rfl⟩, ?_⟩
  apply Tendsto.prodMk_nhds
  · change Tendsto (fun n => (TrialFamily.test_two Ω (p n)).toLp _) _ _
    simpa only [tendsto_iff_edist_tendsto_0, Lp.edist_toLp_toLp, p] using! hv'
  · apply tendsto_pi_nhds.mpr; intro j
    have hw₂ n : MemLp (partialDeriv j (w n)) 2 (volume.restrict Ω) :=
      (((hw n).1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        ((hw n).2.1.fderiv_apply ℝ (EuclideanSpace.single j 1))
    have he n : (J Ω (p n)).2 j = (hw₂ n).toLp _ := (RJ (p n) j).trans (asL2_eq (hw₂ n))
    change Tendsto (fun n => (J Ω (p n)).2 j) atTop (𝓝 ((hg j).toLp _))
    simp_rw [he]
    simpa only [tendsto_iff_edist_tendsto_0, Lp.edist_toLp_toLp] using! hg' j

private lemma full_identity {Ω : Set (E 2)} (hΩ : IsBoundedLipschitzDomain Ω) {T r : ℝ} (hr : r ≤ T)
    {F : Fin 2 → ℝ × E 2 → ℝ} (hF : ∀ j, MemLp (F j) 2 (volume.restrict (cylinder T Ω)))
    {f₀ : E 2 → ℝ} (hf₀ : MemLp f₀ 2 (volume.restrict Ω)) {w : L2Ω Ω}
    (hweak : ∀ p : Tests, inner ℝ w (R Ω p) = (∫ x in Ω, p x * f₀ x) - cum (Ω := Ω) F p r)
    {v : E 2 → ℝ} {g : Fin 2 → E 2 → ℝ} (hv : MemLp v 2 (volume.restrict Ω))
    (hg : ∀ j, MemLp (g j) 2 (volume.restrict Ω)) (hd : ∀ j, IsWeakDerivOn Ω (Pi.single j 1) v
        (g j)) :
    inner ℝ (w - hf₀.toLp _) (hv.toLp _) = -∑ j, inner ℝ (timeFlux (Ω :=
        Ω) F r j) ((hg j).toLp _) := by
  let L := tracePair (w - hf₀.toLp _) (timeFlux F r)
  have hker : (J Ω).range ≤ L.ker := by
    rintro _ ⟨p, rfl⟩
    change tracePair _ _ _ = 0
    rw [tracePair_test hr hF hf₀, hweak]; ring
  have hmem := closure_minimal (t :=
      (L.ker : Set (JetΩ Ω))) hker L.isClosed_ker (test_jet_mem hΩ hv hg hd)
  change tracePair _ _ _ = 0 at hmem
  rw [tracePair_apply] at hmem
  exact add_eq_zero_iff_eq_neg.mp hmem

private lemma sub_time_flux {Ω : Set (E 2)} {T s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ T)
    {F : Fin 2 → ℝ × E 2 → ℝ} (hF : ∀ j, MemLp (F j) 2 (volume.restrict (cylinder T Ω))) (j : Fin 2)
    {g : E 2 → ℝ} (hg : MemLp g 2 (volume.restrict Ω)) :
    inner ℝ (timeFlux (Ω := Ω) F r j - timeFlux F s j) (hg.toLp g) =
      ∫ x in Ω, (∫ τ in Ioo s r, F j (τ, x)) * g x := by
  let ν := volume.restrict Ω
  let k (a b : ℝ) (x : E 2) := ∫ τ in Ioo a b, F j (τ, x)
  have hμ {a b} (ha : 0 ≤ a) (hb : b ≤ T) : MemLp (F j) 2 ((volume.restrict (Ioo a b)).prod ν) := by
    rw [Measure.prod_restrict]
    exact (hF j).mono_measure (Measure.restrict_mono (prod_mono
        (Ioo_subset_Ioo ha hb) Subset.rfl) le_rfl)
  have h₂ {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T) : MemLp (k a b) 2 ν :=
      (time_primitive_l2 (hμ ha hb)).1
  have ht' := (hμ (a := 0) (b := T) le_rfl le_rfl).integrable_sq.prod_left_ae
  have hm := (hμ (a := 0) (b := T) le_rfl le_rfl).aestronglyMeasurable.prod_swap.prodMk_left
  have he : k 0 r - k 0 s =ᵐ[ν] k s r := by
    filter_upwards [ht', hm] with x hx hm'
    have htI := ((memLp_two_iff_integrable_sq hm').mpr hx).integrable (by norm_num :
        (1 : ENNReal) ≤ 2)
    have hsub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) : IntervalIntegrable (fun τ => F j
        (τ, x)) volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr (IntegrableOn.mono_set htI
          (Ioo_subset_Ioo ha hb))
    have h := intervalIntegral.integral_add_adjacent_intervals (hsub le_rfl hs (hsr.trans hr))
        (hsub hs hsr hr)
    simp only [intervalIntegral.integral_of_le hs, intervalIntegral.integral_of_le hsr,
      intervalIntegral.integral_of_le (hs.trans hsr), integral_Ioc_eq_integral_Ioo] at h
    change k 0 r x - k 0 s x = k s r x; unfold k; linarith
  have h₁ := h₂ le_rfl hr
  have h₀ := h₂ le_rfl (hsr.trans hr)
  change inner ℝ (asL2 ν (k 0 r) - asL2 ν (k 0 s)) _ = _
  rw [asL2_eq h₁, asL2_eq h₀, ← MemLp.toLp_sub h₁ h₀, l2_pair]
  exact integral_congr_ae (he.mono fun x hx => congrArg (· * g x) hx)

private structure Evolution (Ω : Set (E 2)) (T : ℝ) where
  z : ℝ × E 2 → ℝ
  d : Fin 2 → ℝ × E 2 → ℝ
  j : Fin 2 → ℝ × E 2 → ℝ
  w : ℝ → L2Ω Ω
  zm : MemLp z 2 (volume.restrict (cylinder T Ω))
  dm : ∀ k, MemLp (d k) 2 (volume.restrict (cylinder T Ω))
  jm : ∀ k, MemLp (j k) 2 (volume.restrict (cylinder T Ω))
  wc : ∀ y, Continuous (fun t => inner ℝ (w t) y)
  rep : ∀ᵐ r ∂volume.restrict (Ioo 0 T), ∃ h : MemLp (fun x => z (r, x)) 2 (volume.restrict Ω),
    h.toLp _ = w r ∧ ∀ k, MemLp (fun x => d k (r, x)) 2 (volume.restrict Ω) ∧
      IsWeakDerivOn Ω (Pi.single k 1) (fun x => z (r, x)) (fun x => d k (r, x))
  incr : ∀ s ∈ Icc 0 T, ∀ r ∈ Icc 0 T, s ≤ r → ∀ {v : E 2 → ℝ} {g : Fin 2 → E 2 → ℝ}
    (hv : MemLp v 2 (volume.restrict Ω)), (∀ k, MemLp (g k) 2 (volume.restrict Ω)) →
    (∀ k, IsWeakDerivOn Ω (Pi.single k 1) v (g k)) → inner ℝ (w r - w s) (hv.toLp v) =
      -∑ k, ∫ x in Ω, (∫ τ in Ioo s r, j k (τ, x)) * g k x

private lemma make_evolution {Ω : Set (E 2)} (hΩ : IsBoundedLipschitzDomain Ω) {T : ℝ}
    {f₀ : E 2 → ℝ} (hf₀ : MemLp f₀ 2 (volume.restrict Ω)) {z : ℝ × E 2 → ℝ} {d F : Fin 2 →
        ℝ × E 2 → ℝ}
    {W : ℝ → L2Ω Ω} (hz : MemLp z 2 (volume.restrict (cylinder T Ω)))
    (hd : ∀ k, MemLp (d k) 2 (volume.restrict (cylinder T Ω))) (hF : ∀ k, MemLp (F k) 2
        (volume.restrict (cylinder T Ω)))
    (hgrad : ∀ᵐ r ∂volume.restrict (Ioo 0 T), ∀ k, IsWeakDerivOn Ω (Pi.single k 1) (fun x => z (r,
        x)) (fun x => d k (r, x)))
    (hwc : ∀ y, Continuous (fun r => inner ℝ (W r) y))
    (hrep : ∀ᵐ r ∂volume.restrict (Ioo 0 T), W r = asL2 (volume.restrict Ω) (fun x => z (r, x)))
    (htest : ∀ r ∈ Icc 0 T, ∀ p : Tests, inner ℝ (W r) (R Ω p) = (∫ x in Ω, p x * f₀ x) - cum (Ω :=
        Ω) F p r) :
    ∃ L : Evolution Ω T, L.w = W ∧ L.z = z ∧ L.d = d ∧ L.j = F := by
  refine ⟨⟨z, d, F, W, hz, hd, hF, hwc, ?_, ?_⟩, rfl, rfl, rfl, rfl⟩
  · have hs {v : ℝ × E 2 → ℝ} (h : MemLp v 2 (volume.restrict (cylinder T Ω))) :
        ∀ᵐ t ∂volume.restrict (Ioo 0 T), MemLp (fun x => v (t, x)) 2 (volume.restrict Ω) := by
      rw [cylinder, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
      exact memLp_slices h
    filter_upwards [hs hz, hrep, ae_all_iff.mpr fun k => hs (hd k), hgrad] with t ht he hm hg
    exact ⟨ht, (asL2_eq ht).symm.trans he.symm, fun k => ⟨hm k, hg k⟩⟩
  · intro s hs r hr hsr v g hv hg hgd
    have e₁ := full_identity hΩ hs.2 hF hf₀ (htest s hs) hv hg hgd
    have e₂ := full_identity hΩ hr.2 hF hf₀ (htest r hr) hv hg hgd
    rw [show W r - W s = (W r - hf₀.toLp _) - (W s - hf₀.toLp _) by abel, inner_sub_left, e₁, e₂]
    simp_rw [← fun j => sub_time_flux hs.1 hsr hr.2 hF j (hg j), inner_sub_left,
        Finset.sum_sub_distrib]; ring

private lemma evolution_energy {Ω : Set (E 2)} (hΩ : MeasurableSet Ω) {T s t : ℝ}
    (L : Evolution Ω T) (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) :
    ‖L.w t‖ ^ 2 / 2 - ‖L.w s‖ ^ 2 / 2 ≤ -(∑ k, ∫ p in box s t Ω, L.j k p * L.d k p) := by
  have hQ : box s t Ω ⊆ cylinder T Ω := prod_mono (Ioo_subset_Ioo hs ht) Subset.rfl
  let ℓ (r : ℝ) := inner ℝ (L.w r) (L.w t) - ‖L.w t‖ ^ 2 / 2
  have hconv (b a : L2Ω Ω) : ‖b‖ ^ 2 / 2 - ‖a‖ ^ 2 / 2 ≤ inner ℝ (b - a) b := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
    nlinarith [real_inner_le_norm a b, sq_nonneg (‖a‖ - ‖b‖)]
  apply EndpointWindow.one_sided_energy hst hΩ (fun k =>
      (L.jm k).mono_measure (Measure.restrict_mono hQ le_rfl))
    (fun k => (L.dm k).mono_measure (Measure.restrict_mono hQ le_rfl)) (E :=
        fun r => ‖L.w r‖ ^ 2 / 2) (ℓ := ℓ)
  · have hz := L.zm.integrable_sq
    rw [cylinder, Measure.volume_eq_prod, ← Measure.prod_restrict] at hz
    have he : IntegrableOn (fun r => ‖L.w r‖ ^ 2 / 2) (Ioo 0 T) := by
      apply (hz.integral_prod_left.div_const 2).congr
      filter_upwards [L.rep] with r ⟨hm, hr, _⟩
      rw [← hr, l2_sq hm]
    change Integrable _ (volume.restrict (Icc s t))
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact he.mono_set (Ioo_subset_Ioo hs ht)
  · exact (L.wc _).sub continuous_const
  · dsimp [ℓ]; rw [real_inner_self_eq_norm_sq]; ring
  · intro r _; dsimp [ℓ]
    nlinarith [real_inner_le_norm (L.w r) (L.w t), sq_nonneg (‖L.w r‖ - ‖L.w t‖)]
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hs ht) L.rep,
      ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := s) (b := t))] with r ⟨hm, hr,
          hd⟩ hrI u hu
    have hrT : r ∈ Icc 0 T := ⟨hs.trans hrI.1.le, hrI.2.le.trans ht⟩
    have huT : u ∈ Icc 0 T := ⟨hs.trans hu.1, hu.2.trans hrT.2⟩
    exact (hconv (L.w r) (L.w u)).trans (hr ▸ L.incr u huT r hrT hu.2 hm (fun k =>
        (hd k).1) (fun k => (hd k).2)).le

private def revX (T : ℝ) (p : ℝ × E 2) := (T - p.1, p.2)

private lemma rev_mp (T a b : ℝ) : MeasurePreserving (fun x => T - x)
    (volume.restrict (Ioo (T - b) (T - a))) (volume.restrict (Ioo a b)) := by
  have h : MeasurePreserving (fun x : ℝ => T - x) volume volume := by
    simpa only [Function.comp_def, sub_eq_add_neg] using (measurePreserving_add_left volume T).comp
        (Measure.measurePreserving_neg (μ := volume))
  have hpre : (fun x : ℝ => T - x) ⁻¹' Ioo a b = Ioo (T - b) (T - a) := by
    ext x; change (a < T - x ∧ T - x < b) ↔ T - b < x ∧ x < T - a; constructor <;> rintro ⟨h₁,
        h₂⟩ <;> constructor <;> linarith
  simpa only [hpre] using h.restrict_preimage (s := Ioo a b) measurableSet_Ioo

private lemma rev_box_mp (T a b : ℝ) (Ω : Set (E 2)) : MeasurePreserving (revX T)
    (volume.restrict (box (T - b) (T - a) Ω)) (volume.restrict (box a b Ω)) := by
  simpa only [box, Measure.volume_eq_prod, ← Measure.prod_restrict] using! (rev_mp T a b).prod
      (MeasurePreserving.id (volume.restrict Ω))

private noncomputable def reverse_flow {Ω : Set (E 2)} {T : ℝ} (L : Evolution Ω T) :
    Evolution Ω T := by
  have hmp : MeasurePreserving (revX T) (volume.restrict (cylinder T Ω)) (volume.restrict
      (cylinder T Ω)) := by
    simpa only [box, cylinder, sub_self, sub_zero] using rev_box_mp T 0 T Ω
  refine ⟨L.z ∘ revX T, fun k => L.d k ∘ revX T, fun k p => -L.j k (revX T p), fun r => L.w (T - r),
    L.zm.comp_measurePreserving hmp, (fun k => (L.dm k).comp_measurePreserving hmp),
        (fun k => ((L.jm k).comp_measurePreserving hmp).neg),
    (fun y => (L.wc y).comp (continuous_const.sub continuous_id)), ?_, ?_⟩
  · have htime : MeasurePreserving (fun x => T - x) (volume.restrict (Ioo 0 T))
        (volume.restrict (Ioo 0 T)) := by simpa using rev_mp T 0 T
    exact htime.quasiMeasurePreserving.ae L.rep
  · intro s hs r hr hsr v g hv hg hd
    have hsr' : T - r ≤ T - s := by linarith
    have h := L.incr (T - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩ (T - s) ⟨by linarith [hs.2],
        by linarith [hs.1]⟩ hsr' hv hg hd
    have he k x : (∫ τ in Ioo s r, -L.j k (revX T (τ, x))) = -(∫ τ in Ioo (T - r) (T - s),
        L.j k (τ, x)) := by
      rw [integral_neg, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hsr]
      change - (∫ τ in s..r, (fun l => L.j k (l, x)) (T - τ)) = _
      rw [intervalIntegral.integral_comp_sub_left (fun l => L.j k (l, x)) T,
          intervalIntegral.integral_of_le hsr', integral_Ioc_eq_integral_Ioo]
    simp_rw [he, neg_mul, integral_neg, Finset.sum_neg_distrib, neg_neg]
    rw [← neg_sub (L.w (T - s)) (L.w (T - r)), inner_neg_left, h, neg_neg]

private lemma evolution_identity {Ω : Set (E 2)} (hΩ : MeasurableSet Ω) {T s t : ℝ}
    (L : Evolution Ω T) (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) :
    ‖L.w t‖ ^ 2 / 2 - ‖L.w s‖ ^ 2 / 2 = -(∑ k, ∫ p in box s t Ω, L.j k p * L.d k p) := by
  apply le_antisymm (evolution_energy hΩ L hs hst ht)
  have h := evolution_energy (s := T - t) (t := T - s) hΩ (reverse_flow L) (by linarith)
      (by linarith) (by linarith)
  change ‖L.w (T - (T - s))‖ ^ 2 / 2 - ‖L.w (T - (T - t))‖ ^ 2 / 2 ≤ -(∑ k, ∫ p in box (T - t)
      (T - s) Ω,
    -L.j k (revX T p) * L.d k (revX T p)) at h
  have he (k) : (∫ p in box (T - t) (T - s) Ω, L.j k (revX T p) * L.d k (revX T p)) =
      ∫ p in box s t Ω, L.j k p * L.d k p := (rev_box_mp T s t Ω).integral_comp
    ((MeasurableEquiv.subLeft T).prodCongr (MeasurableEquiv.refl (E 2))).measurableEmbedding
        (fun p => L.j k p * L.d k p)
  simp only [sub_sub_cancel, neg_mul, integral_neg, he, Finset.sum_neg_distrib, neg_neg] at h
  linarith

private lemma evolution_continuous {Ω : Set (E 2)} (hΩ : MeasurableSet Ω) {T : ℝ} (hT : 0 < T)
    (L : Evolution Ω T) : ContinuousOn L.w (Icc 0 T) := by
  let G (p : ℝ × E 2) := ∑ j, L.j j p * L.d j p
  have hi j : IntegrableOn (fun p => L.j j p * L.d j p) (cylinder T Ω) :=
      (L.jm j).integrable_mul (L.dm j)
  have hG : IntegrableOn G (cylinder T Ω) := integrable_finsetSum _ fun j _ => hi j
  let g s := ∫ x in Ω, G (s, x)
  have hg : IntervalIntegrable g volume 0 T := by
    rw [IntegrableOn, cylinder, Measure.volume_eq_prod, ← Measure.prod_restrict] at hG
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hG.integral_prod_left
  have he t (ht : t ∈ Icc 0 T) : ‖L.w t‖ ^ 2 = ‖L.w 0‖ ^ 2 - 2 * ∫ s in (0 : ℝ)..t, g s := by
    rcases ht.1.eq_or_lt with hh | hh
    · simp [← hh]
    have H := evolution_identity hΩ L le_rfl hh ht.2
    have hsub : box 0 t Ω ⊆ cylinder T Ω := prod_mono (Ioo_subset_Ioo_right ht.2) Subset.rfl
    have eqn : (∑ j, ∫ p in box 0 t Ω, L.j j p * L.d j p) = ∫ s in (0 : ℝ)..t, g s := by
      rw [← integral_finsetSum _ (fun j _ => (hi j).mono_set hsub),
          intervalIntegral.integral_of_le ht.1,
        integral_Ioc_eq_integral_Ioo, box, Measure.volume_eq_prod, ← Measure.prod_restrict]
      have := hG.mono_set hsub
      rw [IntegrableOn, box, Measure.volume_eq_prod, ← Measure.prod_restrict] at this
      exact integral_prod _ this
    rw [eqn] at H; linarith
  have hnorm : ContinuousOn (fun t => ‖L.w t‖ ^ 2) (Icc 0 T) :=
    (continuousOn_const.sub (continuousOn_const.mul
        ((uIcc_of_le hT.le) ▸ intervalIntegral.continuousOn_primitive_interval' hg
        left_mem_uIcc))).congr he
  intro t ht
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have h := ((hnorm t ht).sub (((L.wc
      (L.w t)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).const_mul 2)).add_const
      (‖L.w t‖ ^ 2)
  have hsq : Tendsto (fun r => ‖L.w r - L.w t‖ ^ 2) (𝓝[Icc 0 T] t) (𝓝 0) := by
    have heq : ‖L.w t‖ ^ 2 - 2 * inner ℝ (L.w t) (L.w t) + ‖L.w t‖ ^ 2 = 0 :=
        by rw [real_inner_self_eq_norm_sq]; ring
    change Tendsto (fun r => ‖L.w r‖ ^ 2 - 2 * inner ℝ (L.w r) (L.w t) + ‖L.w t‖ ^ 2) _
      (𝓝 (‖L.w t‖ ^ 2 - 2 * inner ℝ (L.w t) (L.w t) + ‖L.w t‖ ^ 2)) at h
    rw [heq] at h
    exact h.congr fun r => (norm_sub_sq_real ..).symm
  simpa only [dist_eq_norm, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt

open MathlibExt.Analysis.PDE.CylinderSobolev
open scoped Distributions ENNReal
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)

open MathlibExt.Analysis.PDE.WeakMollification (norm_of_weak_deriv)

private lemma sob_zero_eq {D : Set (E 2)} (hD : IsOpen D) {v : E 2 → ℝ} (hv :
    MemLp v 2 (volume.restrict D)) :
    sobolevNorm 0 2 D v = eLpNorm v 2 (volume.restrict D) := by
  rw [sobolevNorm, multiIndices_zero, Finset.sum_singleton]
  exact norm_of_weak_deriv hD (isWeakDerivOn_zero_self
      (locallyIntegrableOn_of_locallyIntegrable_restrict (hv.locallyIntegrable
      (by norm_num)))) hv.aestronglyMeasurable

private lemma sob_cont_iff {D : Set (E 2)} (hD : IsOpen D) {T : ℝ} {f : ℝ → E 2 → ℝ}
    (hf : ∀ t ∈ Icc 0 T, MemLp (f t) 2 (volume.restrict D)) {w : ℝ → L2Ω D}
    (hw : ∀ t (ht : t ∈ Icc 0 T), (hf t ht).toLp (f t) = w t) :
    MemCSobolev 0 T D f ↔ ContinuousOn w (Icc 0 T) := by
  have he t (ht : t ∈ Icc 0 T) : (fun s => sobolevNorm 0 2 D (f s - f t)) =ᶠ[𝓝[Icc 0 T] t] fun s =>
      edist (w s) (w t) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [← hw t ht, ← hw s hs, Lp.edist_toLp_toLp, sob_zero_eq hD ((hf s hs).sub (hf t ht))]
  constructor
  · intro h t ht; apply tendsto_iff_edist_tendsto_0.mpr; exact (h.2 t ht).congr' (he t ht)
  · intro h; refine ⟨fun t ht => memSobolevOn_zero_order (hf t ht)
        (locallyIntegrableOn_of_locallyIntegrable_restrict
      ((hf t ht).locallyIntegrable (by norm_num))), fun t ht => ?_⟩
    exact (tendsto_iff_edist_tendsto_0.mp (h t ht)).congr' (he t ht).symm

private def ModelFlux {D : Set (E 2)} {T : ℝ} (L : Evolution D T) (P : Params)
    (a : E 2 → (Fin 3 → ℝ) → Fin 2 → ℝ) (U : ℝ → Fin 3 → ℝ) : Prop :=
  ∀ j p, L.j j p = (a p.2 (U p.1) j * L.d j p + partialDeriv j (fun y => a y
      (U p.1) j) p.2 * L.z p) / 2 - drift P p.2 (U p.1) j * L.z p

private lemma solution_of_evolution {Ω : Set (E 2)} (hΩ : IsBoundedLipschitzDomain Ω) {T :
    ℝ} (hT : 0 < T)
    (L : Evolution Ω T) {P : Params} {a : E 2 → (Fin 3 → ℝ) → Fin 2 → ℝ} {U : ℝ → Fin 3 → ℝ}
        (hflux : ModelFlux L P a U)
    {f₀ : E 2 → ℝ} (hf₀ : MemLp f₀ 2 (volume.restrict Ω))
    (htest : ∀ t ∈ Icc 0 T, ∀ p : Tests, inner ℝ (L.w t) (R Ω p) =
        (∫ x in Ω, p x * f₀ x) - cum (Ω := Ω) L.j p t) :
    ∃ f : ℝ → E 2 → ℝ, IsStateSolution P a Ω T U f₀ f ∧ ∀ t,
        (L.w t : E 2 → ℝ) =ᵐ[volume.restrict Ω] f t := by
  classical
  let ν := volume.restrict Ω
  let good t := ∃ h : MemLp (fun x => L.z (t, x)) 2 ν, h.toLp _ = L.w t
  let f t : E 2 → ℝ := if good t then fun x => L.z (t, x) else (L.w t : E 2 → ℝ)
  have hcmp t : (L.w t : E 2 → ℝ) =ᵐ[ν] f t := by
    by_cases h : good t
    · have hf : f t = fun x => L.z (t, x) := by simp only [f, ite_eq_left h]
      obtain ⟨hm, he⟩ := h
      rw [hf, ← he]; exact hm.coeFn_toLp
    · simp [f, h]
  have hf t : MemLp (f t) 2 ν := (Lp.memLp (L.w t)).ae_eq (hcmp t)
  have hw t : (hf t).toLp (f t) = L.w t := Lp.ext ((hf t).coeFn_toLp.trans (hcmp t).symm)
  have hag : ∀ᵐ t ∂volume.restrict (Ioo 0 T), good t := L.rep.mono fun t ⟨hm, hi, _⟩ => ⟨hm, hi⟩
  have hae : Function.uncurry f =ᵐ[volume.restrict (cylinder T Ω)] L.z := by
    rw [cylinder, Measure.volume_eq_prod, ← Measure.prod_restrict]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hag] with p hp; simp [f, hp,
        Function.uncurry_def]
  refine ⟨f, ⟨hf₀, (sob_cont_iff hΩ.1 (fun t _ => hf t) (fun t _ => hw t)).mpr
      (evolution_continuous hΩ.1.measurableSet hT L),
    L.zm.ae_eq hae.symm, fun k t x => L.d k (t, x), L.dm, ?_, ?_⟩, hcmp⟩
  · filter_upwards [L.rep, hag] with t ⟨_, _, hd⟩ ht k; simpa only [f, ite_eq_left ht] using!
        (hd k).2
  · intro ψ hψ t ht
    let p : Tests := ⟨ψ, hψ.1, hψ.2.1, subset_univ _⟩
    have hm := htest t ht p
    rw [← hw t] at hm
    change inner ℝ ((hf t).toLp _) ((TrialFamily.test_two Ω p).toLp _) = _ at hm
    rw [l2_pair] at hm
    change (∫ x in Ω, f t x * ψ x) = (∫ x in Ω, ψ x * f₀ x) - cum (Ω := Ω) L.j ψ t at hm
    rw [(cum_rep hΩ.2.1 hT.le L.jm hψ.1).2 t ht, intervalIntegral.integral_of_le ht.1,
        integral_Ioc_eq_integral_Ioo] at hm
    change (∫ x in Ω, f t x * ψ x) = _
    rw [hm]
    congr 1
    · exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
    · apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (Ioo_subset_Ioo_right ht.2) hag] with s hs
      apply integral_congr_ae; filter_upwards with x
      exact Finset.sum_congr rfl fun j _ => by rw [hflux j (s, x)]; simp only [f, ite_eq_left hs]

private theorem existence_only (P : Params) {a : E 2 → (Fin 3 → ℝ) → Fin 2 → ℝ}
    {Ω : Set (E 2)} (hΩ : IsBoundedLipschitzDomain Ω) (hne : Ω.Nonempty)
    (ha : ∀ j, ContDiff ℝ 2 fun p : XW => a p.1 p.2 j)
    {T c C : ℝ} (hT : 0 < T) (hc : 0 < c) {U : ℝ → Fin 3 → ℝ}
    (hUm : ∀ i, AEStronglyMeasurable (fun t => U t i) (volume.restrict (Ioo 0 T)))
    (hUb : ∀ t ∈ Icc 0 T, ∀ i, |U t i| ≤ C)
    (hell : ∀ x ∈ Ω, ∀ t ∈ Icc 0 T, ∀ j, c ≤ a x (U t) j) {f₀ : E 2 → ℝ} (hf₀ : MemLp f₀ 2
        (volume.restrict Ω)) :
    ∃ f, IsStateSolution P a Ω T U f₀ f := by
  obtain ⟨z, W, hz, hd, hcW, _, hrep, hh⟩ := unrestricted_trace P hΩ hne ha hT hc hUm hUb hell hf₀
  obtain ⟨L, hw, hz', hd', hj⟩ := make_evolution hΩ hf₀ (hz 0) (fun k => hz k.succ)
      (flux_l2 P hΩ ha hUm hUb hz) hd hcW hrep hh
  have hflux : ModelFlux L P a U := by intro j p; rw [hj, hd', hz', limitFlux]; ring
  obtain ⟨f, hf, _⟩ := solution_of_evolution hΩ hT L hflux hf₀ (by rw [hw, hj]; exact hh)
  exact ⟨f, hf⟩

private theorem evolution_of_state {P : Params} {a : E 2 → (Fin 3 → ℝ) → Fin 2 → ℝ}
    {Ω : Set (E 2)} (hΩ : IsBoundedLipschitzDomain Ω) (ha : ∀ j, ContDiff ℝ 2 fun p : XW =>
        a p.1 p.2 j)
    {T C : ℝ} (hT : 0 < T) {U : ℝ → Fin 3 → ℝ} (hUm : ∀ i, AEStronglyMeasurable (fun t => U t i)
        (volume.restrict (Ioo 0 T)))
    (hUb : ∀ t ∈ Icc 0 T, ∀ i, |U t i| ≤ C) {f₀ : E 2 → ℝ} {f : ℝ → E 2 → ℝ}
        (hf : IsStateSolution P a Ω T U f₀ f) :
    ∃ L : Evolution Ω T, ModelFlux L P a U ∧ L.z = Function.uncurry f ∧
      (∀ t ∈ Icc 0 T, L.w t = asL2 (volume.restrict Ω) (f t)) ∧ L.w 0 = asL2
          (volume.restrict Ω) f₀ := by
  have he₀ := state_initial_trace hT.le hf
  obtain ⟨hf₀, hcont, hQ, d, hd, hw, htest⟩ := hf
  let ν := volume.restrict Ω
  let I := Icc 0 T
  let w t := asL2 ν (f t)
  have hm t (ht : t ∈ I) := (hcont.1 t ht).1
  have hwc : ContinuousOn w I := (sob_cont_iff hΩ.1 hm (fun t ht =>
      (asL2_eq (hm t ht)).symm)).mp hcont
  let W t := w (projIcc 0 T hT.le t).val
  have hW t (ht : t ∈ I) : W t = w t := by simp only [W, projIcc_of_mem hT.le ht]
  have hWC : Continuous W :=
      (continuousOn_iff_continuous_domRestrict.mp hwc).comp continuous_projIcc
  let F j p := flux P a U f d p j
  have hF (j : Fin 2) := flux_memLp (P := P) hΩ ha hUm hUb hQ hd j
  have htest' t (ht : t ∈ I) (p : Tests) : inner ℝ (W t) (R Ω p) =
      (∫ x in Ω, p x * f₀ x) - cum (Ω := Ω) F p t := by
    rw [hW t ht]; dsimp only [w]; rw [asL2_eq (hm t ht)]
    change inner ℝ _ ((TrialFamily.test_two Ω p).toLp _) = _
    rw [l2_pair, (cum_rep hΩ.2.1 hT.le hF p.contDiff).2 t ht, intervalIntegral.integral_of_le ht.1,
        integral_Ioc_eq_integral_Ioo]
    rw [htest p ⟨p.contDiff, p.hasCompactSupport, subset_univ _⟩ t ht]
    simp only [flux, mul_comm (f₀ _) _]
  have hrep : ∀ᵐ t ∂volume.restrict (Ioo 0 T), W t = asL2 ν (f t) :=
      ae_restrict_of_forall_mem measurableSet_Ioo
    (fun t ht => hW t (Ioo_subset_Icc_self ht))
  obtain ⟨L, hLW, hLz, hLd, hLj⟩ := make_evolution hΩ hf₀ (z := Function.uncurry f) (d :=
      fun j => Function.uncurry (d j))
    hQ hd hF hw (fun y => hWC.inner continuous_const) hrep htest'
  refine ⟨L, ?_, hLz, fun t ht => (congrFun hLW t).trans (hW t ht), ?_⟩
  · intro j p; rw [hLj, hLz, hLd]; rfl
  · rw [hLW, hW 0 ⟨le_rfl, hT.le⟩]; dsimp only [w]
    rw [asL2_eq (hm 0 ⟨le_rfl, hT.le⟩), asL2_eq hf₀]
    exact Lp.ext ((hm 0 ⟨le_rfl, hT.le⟩).coeFn_toLp.trans (he₀.trans hf₀.coeFn_toLp.symm))

private lemma weak_sub {D : Set (E 2)} {f₁ f₂ d₁ d₂ : E 2 → ℝ} (j : Fin 2)
    (h₁ : MemLp f₁ 2 (volume.restrict D)) (h₂ : MemLp f₂ 2 (volume.restrict D))
    (g₁ : MemLp d₁ 2 (volume.restrict D)) (g₂ : MemLp d₂ 2 (volume.restrict D))
    (hd₁ : IsWeakDerivOn D (Pi.single j 1) f₁ d₁) (hd₂ : IsWeakDerivOn D (Pi.single j 1) f₂ d₂) :
    IsWeakDerivOn D (Pi.single j 1) (f₁ - f₂) (d₁ - d₂) := by
  apply (SpatialDensity.weak_first_iff (h₁.sub h₂) (g₁.sub g₂) j).mpr
  intro ψ hψ
  have hp : MemLp ψ 2 (volume.restrict D) := hψ.1.continuous.memLp_of_hasCompactSupport hψ.2.1
  have hdp : MemLp (partialDeriv j ψ) 2 (volume.restrict D) :=
    (partial_cont hψ.1 j).memLp_of_hasCompactSupport (hψ.2.1.fderiv_apply ℝ _)
  simp only [Pi.sub_apply, sub_mul]
  have hi {a b : E 2 → ℝ} (ha : MemLp a 2 (volume.restrict D)) (hb : MemLp b 2
      (volume.restrict D)) :
      IntegrableOn (fun x => a x * b x) D := ha.integrable_mul hb
  rw [integral_sub (hi h₁ hdp) (hi h₂ hdp), integral_sub (hi g₁ hp) (hi g₂ hp),
    (SpatialDensity.weak_first_iff h₁ g₁ j).mp hd₁ ψ hψ,
        (SpatialDensity.weak_first_iff h₂ g₂ j).mp hd₂ ψ hψ]; ring

private noncomputable def difference {Ω : Set (E 2)} {T : ℝ} (A B : Evolution Ω T) :
    Evolution Ω T := by
  refine ⟨A.z - B.z, fun k => A.d k - B.d k, fun k => A.j k - B.j k, fun t => A.w t - B.w t,
    A.zm.sub B.zm, fun k => (A.dm k).sub (B.dm k), fun k => (A.jm k).sub (B.jm k), ?_, ?_, ?_⟩
  · intro y; simpa only [inner_sub_left, Pi.sub_def] using (A.wc y).sub (B.wc y)
  · filter_upwards [A.rep, B.rep] with t ⟨ha, ea, da⟩ ⟨hb, eb, db⟩
    refine ⟨ha.sub hb, ?_, fun k => ⟨(da k).1.sub (db k).1, weak_sub k ha hb (da k).1 (db k).1
        (da k).2 (db k).2⟩⟩
    rw [← ea, ← eb, ← MemLp.toLp_sub ha hb]; rfl
  · intro s hs r hr hsr v g hv hg hd
    have he : A.w r - B.w r - (A.w s - B.w s) = (A.w r - A.w s) - (B.w r - B.w s) := by abel
    have hsub : box s r Ω ⊆ cylinder T Ω := prod_mono (Ioo_subset_Ioo hs.1 hr.2) Subset.rfl
    let μ := volume.restrict (Ioo s r)
    let ν := volume.restrict Ω
    have hF (L : Evolution Ω T) (k : Fin 2) : MemLp (L.j k) 2 (μ.prod ν) := by
      rw [Measure.prod_restrict]; exact (L.jm k).mono_measure (Measure.restrict_mono hsub le_rfl)
    have hInt (L : Evolution Ω T) (k : Fin 2) : Integrable (fun x => (∫ τ in Ioo s r, L.j k (τ,
        x)) * g k x) ν :=
      (time_primitive_l2 (hF L k)).1.integrable_mul (hg k)
    have hsl (L : Evolution Ω T) (k : Fin 2) : ∀ᵐ x ∂ν, Integrable (fun τ => L.j k (τ, x)) μ := by
      filter_upwards [(hF L k).integrable_sq.prod_left_ae,
          (hF L k).aestronglyMeasurable.prod_swap.prodMk_left] with x hx hm
      exact ((memLp_two_iff_integrable_sq hm).mpr hx).integrable (by norm_num)
    have heq k : (∫ x in Ω, (∫ τ in Ioo s r, (A.j k - B.j k) (τ, x)) * g k x) =
        (∫ x in Ω, (∫ τ in Ioo s r, A.j k (τ, x)) * g k x) - ∫ x in Ω,
            (∫ τ in Ioo s r, B.j k (τ, x)) * g k x := by
      rw [← integral_sub (hInt A k) (hInt B k)]
      apply integral_congr_ae; filter_upwards [hsl A k, hsl B k] with x hx hy
      simp only [Pi.sub_apply]; rw [integral_sub hx hy, sub_mul]
    rw [he, inner_sub_left, A.incr s hs r hr hsr hv hg hd, B.incr s hs r hr hsr hv hg hd]
    simp only [heq, Finset.sum_sub_distrib]; ring

private lemma energy_zero {Ω : Set (E 2)} (hΩ : MeasurableSet Ω) {T K : ℝ} (hK : 0 ≤ K)
    {E : ℝ → ℝ} (he : ContinuousOn E (Icc 0 T)) (hpos : ∀ t ∈ Icc 0 T, 0 ≤ E t)
    {z : EndpointWindow.X → ℝ} {F D : Fin 2 → EndpointWindow.X → ℝ} (hm : MemLp z 2 (volume.restrict
        (cylinder T Ω)))
    (hF : ∀ k, MemLp (F k) 2 (volume.restrict (cylinder T Ω))) (hD : ∀ k, MemLp (D k) 2
        (volume.restrict (cylinder T Ω)))
    (hsq : ∀ᵐ s ∂volume.restrict (Ioo 0 T), E s = ∫ x in Ω, z (s, x) ^ 2)
    (hg : ∀ t ∈ Icc 0 T, ∀ x ∈ Ω, -K * z (t, x) ^ 2 ≤ ∑ j, F j (t, x) * D j (t, x))
    (h₀ : E 0 = 0) (hineq : ∀ t ∈ Icc 0 T, E t / 2 - E 0 / 2 ≤ -∑ j, ∫ p in cylinder t Ω,
        F j p * D j p) :
    ∀ t ∈ Icc 0 T, E t = 0 := by
  have hi j : IntegrableOn (fun p => F j p * D j p) (cylinder T Ω) := (hF j).integrable_mul (hD j)
  have hg' t (ht : t ∈ Icc 0 T) : E t ≤ 0 + (2 * K) * ∫ r in (0 : ℝ)..t, E r := by
    have hsub : cylinder t Ω ⊆ cylinder T Ω := prod_mono (Ioo_subset_Ioo_right ht.2) Subset.rfl
    have hzs : IntegrableOn (fun p => z p ^ 2) (cylinder t Ω) :=
        IntegrableOn.mono_set hm.integrable_sq hsub
    have hl := integral_mono_ae (hzs.const_mul (-K)) (integrable_finsetSum _ fun j _ =>
        (hi j).mono_set hsub)
      (ae_restrict_of_forall_mem (measurableSet_Ioo.prod hΩ) fun p hp => hg p.1 ⟨hp.1.1.le,
          hp.1.2.le.trans ht.2⟩ p.2 hp.2)
    have hval : (∫ p in cylinder t Ω, z p ^ 2) = ∫ r in (0 : ℝ)..t, E r := by
      rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
      calc
        _ = ∫ r in Ioo 0 t, ∫ x in Ω, z (r, x) ^ 2 := by
          exact square_cylinder (f := Function.curry z) hzs
        _ = _ := integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2)
            (hsq.mono fun _ h => h.symm))
    rw [integral_const_mul, hval, integral_finsetSum _ fun j _ => (hi j).mono_set hsub] at hl
    linarith [hineq t ht]
  intro t ht
  refine le_antisymm ?_ (hpos t ht)
  simpa using MathlibExt.Analysis.ODE.le_mul_exp_of_le_add_integral
    (by positivity) he.integrableOn_Icc hpos hg' t ht

private lemma flux_lower (P : Params) {a : E 2 → (Fin 3 → ℝ) → Fin 2 → ℝ} {Ω : Set (E 2)}
    (hΩ : IsBoundedLipschitzDomain Ω) (ha : ∀ j, ContDiff ℝ 2 fun p : XW => a p.1 p.2 j)
    {T c C : ℝ} (hc : 0 < c) {U : ℝ → Fin 3 → ℝ} (hUb : ∀ t ∈ Icc 0 T, ∀ i, |U t i| ≤ C)
    (hell : ∀ x ∈ Ω, ∀ t ∈ Icc 0 T, ∀ j, c ≤ a x (U t) j) (L : Evolution Ω T)
        (hflux : ModelFlux L P a U) :
    ∃ K ≥ 0, ∀ t ∈ Icc 0 T, ∀ x ∈ Ω, -K * L.z (t, x) ^ 2 ≤ ∑ k, L.j k (t, x) * L.d k (t, x) := by
  obtain ⟨K, hK, h⟩ := flux_garding P hΩ ha hc hUb hell
  refine ⟨K, hK, fun t ht x hx => ?_⟩
  simp_rw [fun k => hflux k (t, x)]
  have hpos : 0 ≤ c / 4 * ∑ j, L.d j (t, x) ^ 2 := by positivity
  linarith [h t ht x hx (L.z (t, x)) (fun k => L.d k (t, x))]

private lemma identical_states {P : Params} {a : E 2 → (Fin 3 → ℝ) → Fin 2 → ℝ} {Ω : Set (E 2)}
    (hΩ : IsBoundedLipschitzDomain Ω) (ha : ∀ j, ContDiff ℝ 2 fun p : XW => a p.1 p.2 j)
    {T c C : ℝ} (hT : 0 < T) (hc : 0 < c) {U : ℝ → Fin 3 → ℝ} (hUm : ∀ i, AEStronglyMeasurable
        (fun t => U t i) (volume.restrict (Ioo 0 T)))
    (hUb : ∀ t ∈ Icc 0 T, ∀ i, |U t i| ≤ C) (hell : ∀ x ∈ Ω, ∀ t ∈ Icc 0 T, ∀ j, c ≤ a x (U t) j)
    {f₀ : E 2 → ℝ} {f g : ℝ → E 2 → ℝ} (hf : IsStateSolution P a Ω T U f₀ f)
        (hg : IsStateSolution P a Ω T U f₀ g) :
    ∀ t ∈ Icc 0 T, g t =ᵐ[volume.restrict Ω] f t := by
  obtain ⟨A, hA, _, haW, ha₀⟩ := evolution_of_state hΩ ha hT hUm hUb hg
  obtain ⟨B, hB, _, hbW, hb₀⟩ := evolution_of_state hΩ ha hT hUm hUb hf
  let L := difference A B
  have hmodel : ModelFlux L P a U := by
    intro j p
    change A.j j p - B.j j p = _
    rw [hA j p, hB j p]
    change _ = (a p.2 (U p.1) j * (A.d j p - B.d j p) + _ * (A.z p - B.z p)) / 2 - _ *
        (A.z p - B.z p)
    ring
  obtain ⟨K, hK, hbound⟩ := flux_lower P hΩ ha hc hUb hell L hmodel
  have hzero : L.w 0 = 0 := by change A.w 0 - B.w 0 = 0; rw [ha₀, hb₀, sub_self]
  have heq := energy_zero (E := fun t => ‖L.w t‖ ^ 2) hΩ.1.measurableSet hK
      ((evolution_continuous hΩ.1.measurableSet hT L).norm.pow 2)
    (fun _ _ => sq_nonneg _) L.zm L.jm L.dm (L.rep.mono fun t ⟨hm, hr, _⟩ => by rw [← hr,
        l2_sq hm]) hbound
    (by simp [hzero]) (fun t ht => by
      rcases ht.1.eq_or_lt with hh | hh
      · simp [← hh, cylinder]
      · exact (evolution_identity hΩ.1.measurableSet L le_rfl hh ht.2).le)
  intro t ht
  have h := (sq_eq_zero_iff.mp (heq t ht))
  have hab : A.w t = B.w t := sub_eq_zero.mp (norm_eq_zero.mp h)
  have hm₁ := (hg.2.1.1 t ht).1
  have hm₂ := (hf.2.1.1 t ht).1
  rw [haW t ht, hbW t ht, asL2_eq hm₁, asL2_eq hm₂] at hab
  exact hm₁.coeFn_toLp.symm.trans (hab ▸ hm₂.coeFn_toLp)

private lemma neg_convex (a b : ℝ) : max (-b) 0 ^ 2 / 2 - max (-a) 0 ^ 2 / 2 ≤
    (b - a) * -max (-b) 0 := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · rw [max_eq_left (neg_nonneg.mpr hb), max_eq_left (neg_nonneg.mpr ha)]; nlinarith [sq_nonneg
        (a - b)]
  · rw [max_eq_right (neg_nonpos.mpr hb), max_eq_left (neg_nonneg.mpr ha)]; nlinarith [sq_nonneg a]
  · rw [max_eq_left (neg_nonneg.mpr hb), max_eq_right (neg_nonpos.mpr ha)]; nlinarith [sq_nonneg b,
        mul_nonpos_of_nonneg_of_nonpos ha hb]
  · rw [max_eq_right (neg_nonpos.mpr hb), max_eq_right (neg_nonpos.mpr ha)]; ring_nf; rfl

private lemma neg_convex_L2 {Ω : Set (E 2)} (a b : L2Ω Ω) :
    ‖(Lp.negPart b)‖^2 / 2 - ‖(Lp.negPart a)‖^2 / 2 ≤
    inner ℝ (b - a) (-(Lp.negPart b)) := by
  let ν := volume.restrict Ω
  have hsq (a : L2Ω Ω) : ‖a‖^2 = ∫ x, a x ^ 2 ∂ν := by simpa using l2_sq (Lp.memLp a)
  have he := integral_mono_ae (((Lp.memLp (Lp.negPart b)).integrable_sq.div_const 2).sub ((Lp.memLp
      (Lp.negPart a)).integrable_sq.div_const 2))
    (show Integrable (fun x => (b - a) x * (-(Lp.negPart b)) x) ν from (Lp.memLp
        (b - a)).integrable_mul (Lp.memLp (-(Lp.negPart b))))
    (by filter_upwards [Lp.coeFn_negPart_eq_max a, Lp.coeFn_negPart_eq_max b, Lp.coeFn_sub b a,
        Lp.coeFn_neg (Lp.negPart b)] with x ha hb hs hn
        simpa only [Pi.sub_apply, Pi.neg_apply, hs, hn, hb, ha] using! neg_convex (a x) (b x))
  simp only [Pi.sub_apply, integral_sub ((Lp.memLp (Lp.negPart b)).integrable_sq.div_const 2)
      ((Lp.memLp (Lp.negPart a)).integrable_sq.div_const 2), integral_div] at he
  rw [hsq, hsq, L2.inner_def]
  simpa only [Real.inner_apply, mul_comm ((-(Lp.negPart b)) _) _] using he

private lemma neg_l2_eq {Ω : Set (E 2)} {z : E 2 → ℝ} {y : L2Ω Ω} (h :
    MemLp z 2 (volume.restrict Ω))
    (hy : h.toLp z = y) (hm : MemLp (fun x => max (-z x) 0) 2 (volume.restrict Ω)) : hm.toLp _ =
        Lp.negPart y := by
  apply Lp.ext
  filter_upwards [hm.coeFn_toLp, Lp.coeFn_negPart_eq_max y, hy ▸ h.coeFn_toLp] with x hx hy' hz
  exact hx.trans (by rw [hy', hz])

private lemma positive_state {P : Params} {a : E 2 → (Fin 3 → ℝ) → Fin 2 → ℝ} {Ω : Set (E 2)}
    (hΩ : IsBoundedLipschitzDomain Ω) (ha : ∀ j, ContDiff ℝ 2 fun p : XW => a p.1 p.2 j)
    {T c C : ℝ} (hT : 0 < T) (hc : 0 < c) {U : ℝ → Fin 3 → ℝ} (hUm : ∀ i, AEStronglyMeasurable
        (fun t => U t i) (volume.restrict (Ioo 0 T)))
    (hUb : ∀ t ∈ Icc 0 T, ∀ i, |U t i| ≤ C) (hell : ∀ x ∈ Ω, ∀ t ∈ Icc 0 T, ∀ j, c ≤ a x (U t) j)
    {f₀ : E 2 → ℝ} {f : ℝ → E 2 → ℝ} (hf : IsStateSolution P a Ω T U f₀ f)
    (hinit : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ f₀ x) : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂volume.restrict Ω,
        0 ≤ f t x := by
  obtain ⟨L, hflux, _, hW, h₀⟩ := evolution_of_state hΩ ha hT hUm hUb hf
  let v (p : ℝ × E 2) := max (-L.z p) 0
  let D k (p : ℝ × E 2) := if L.z p < 0 then - L.d k p else 0
  let F k := -L.j k
  let en (t : ℝ) := ‖Lp.negPart (L.w t)‖ ^ 2
  have hEn : ContinuousOn en (Icc 0 T) :=
      (Lp.continuous_negPart.comp_continuousOn (evolution_continuous hΩ.1.measurableSet hT
      L)).norm.pow 2
  have h₀' : Lp.negPart (L.w 0) = 0 := by
    rw [h₀, asL2_eq hf.1, Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [Lp.coeFn_negPart_eq_max (hf.1.toLp _), hf.1.coeFn_toLp, hinit] with x hx hy hz
    simp [hx, hy, max_eq_right (neg_nonpos.mpr hz)]
  have hvm : MemLp v 2 (volume.restrict (cylinder T Ω)) := L.zm.mono
    ((continuous_neg.max (continuous_const (y :=
        (0 : ℝ)))).comp_aestronglyMeasurable L.zm.aestronglyMeasurable)
    (ae_of_all _ fun p => by change |max (-L.z p) 0| ≤ |L.z p|; rw [abs_of_nonneg
        (le_max_right _ _)]; exact max_le (neg_le_abs _) (abs_nonneg _))
  have hDm k : MemLp (D k) 2 (volume.restrict (cylinder T Ω)) := (L.dm k).neg.indicator (s :=
      {p | L.z p < 0})
    (nullMeasurableSet_lt L.zm.aemeasurable aemeasurable_const)
  have hFm k : MemLp (F k) 2 (volume.restrict (cylinder T Ω)) := (L.jm k).neg
  have hrep : ∀ᵐ r ∂volume.restrict (Ioo 0 T), ∃ hv : MemLp (fun x => v (r,
      x)) 2 (volume.restrict Ω),
      hv.toLp _ = Lp.negPart (L.w r) ∧ ∀ k, MemLp (fun x => D k (r, x)) 2 (volume.restrict Ω) ∧
        IsWeakDerivOn Ω (Pi.single k 1) (fun x => v (r, x)) (fun x => D k (r, x)) := by
    filter_upwards [L.rep] with r ⟨hm, hr, hd⟩
    obtain ⟨hv, hvj⟩ := SpatialDensity.negative_part_h1 hΩ hm (fun k => (hd k).1) (fun k =>
        (hd k).2)
    exact ⟨hv, neg_l2_eq hm hr hv, hvj⟩
  have hineq t (ht : t ∈ Icc 0 T) : en t / 2 - en 0 / 2 ≤ -∑ j, ∫ p in cylinder t Ω,
      F j p * D j p := by
    rcases ht.1.eq_or_lt with h | h
    · simp [← h, cylinder]
    have hsub : box 0 t Ω ⊆ cylinder T Ω := prod_mono (Ioo_subset_Ioo_right ht.2) Subset.rfl
    let ell (r : ℝ) := en (projIcc 0 T hT.le r).val / 2
    have he r (hr : r ∈ Icc 0 T) : ell r = en r / 2 := by simp only [ell, projIcc_of_mem hT.le hr]
    have hI : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    apply EndpointWindow.one_sided_energy h hΩ.1.measurableSet
      (fun k => (hFm k).mono_measure (Measure.restrict_mono hsub le_rfl))
      (fun k => (hDm k).mono_measure (Measure.restrict_mono hsub le_rfl))
      (E := fun r => en r / 2) (ℓ := ell) ((hEn.div_const 2).integrableOn_Icc.mono_set hI)
      (((continuousOn_iff_continuous_domRestrict.mp hEn).comp continuous_projIcc).div_const 2)
          (he t ht)
      (fun r hr => (he r (hI hr)).le)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hrep,
      ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := t))] with r ⟨hm, hr,
          hd⟩ hrI u hu
    have hrT := hI (Ioo_subset_Icc_self hrI)
    have huT := hI (show u ∈ Icc 0 t from ⟨hu.1, hu.2.trans hrI.2.le⟩)
    have key := L.incr u huT r hrT hu.2 hm (fun k => (hd k).1) (fun k => (hd k).2)
    have H := neg_convex_L2 (L.w u) (L.w r)
    rw [inner_neg_right, ← hr, key, neg_neg] at H
    rw [hr] at H
    simpa only [en, F, Pi.neg_apply, integral_neg, neg_mul, Finset.sum_neg_distrib,
        neg_neg] using! H
  obtain ⟨K, hK, hbound⟩ := flux_lower P hΩ ha hc hUb hell L hflux
  have hnew t (ht : t ∈ Icc 0 T) x (hx : x ∈ Ω) : -K * v (t, x) ^ 2 ≤ ∑ k, F k (t, x) * D k (t,
      x) := by
    by_cases hp : L.z (t, x) < 0
    · simpa only [v, D, F, ite_eq_left hp, max_eq_left (neg_nonneg.mpr hp.le), neg_sq, Pi.neg_apply,
          neg_mul_neg] using! hbound t ht x hx
    · simp [v, D, max_eq_right (neg_nonpos.mpr (le_of_not_gt hp)), hp]
  have hstate := energy_zero hΩ.1.measurableSet hK hEn (fun _ _ => sq_nonneg _) hvm hFm hDm
    (hrep.mono fun t ⟨hm, hr, _⟩ => by change ‖Lp.negPart (L.w t)‖ ^ 2 = _; rw [← hr,
        l2_sq hm]) hnew
    (by simp [en, h₀']) hineq
  intro t ht
  have hn : Lp.negPart (L.w t) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (hstate t ht))
  have hfn := (hf.2.1.1 t ht).1
  rw [hW t ht, asL2_eq hfn, Lp.eq_zero_iff_ae_eq_zero] at hn
  filter_upwards [hn, Lp.coeFn_negPart_eq_max (hfn.toLp _), hfn.coeFn_toLp] with x hx hy hz
  have := le_max_left (-(f t x)) 0; rw [← hz, ← hy, hx] at this; simpa [hz] using this

end EnergyEvolution

namespace WantedExt.Biology.Epidemiology.StochasticSIRFokkerPlanckControlWanted

/-- **Existence, uniqueness and nonnegativity of the state** (Parkinson and Roy,
Proposition 2.1). Let `Ω ⊆ ℝ²` be a bounded Lipschitz domain (`IsBoundedLipschitzDomain`), let
`T > 0`, let the squared noise intensities `σsq` be jointly twice continuously differentiable in
`(x, w)` (`ContDiff ℝ 2` for each component), let `c > 0`, let `U` be a control whose components
are almost everywhere strongly measurable on `(0, T)`, with `|U t i| ≤ C` for `t ∈ [0, T]` and
`σⱼ²(x, U(t)) ≥ c` for `x ∈ Ω`, `t ∈ [0, T]` and every `j`, and let `f₀ ∈ L²(Ω)`. Then the
Fokker–Planck system for `U` has a weak solution `f` (`IsStateSolution`), with `f(t) ≥ 0` almost
everywhere in `Ω` for every `t ∈ [0, T]` when `f₀ ≥ 0` almost everywhere in `Ω`, and every weak
solution `g` for the same data has `g(t) = f(t)` almost everywhere in `Ω` for every
`t ∈ [0, T]`.

Source: C. Parkinson and S. Roy, "A Fokker-Planck framework for control of epidemics",
arXiv:2601.20181, Section 2, Proposition 2.1. -/
public theorem existsUnique_stateSolution (P : Params)
    {σsq : E 2 → (Fin 3 → ℝ) → Fin 2 → ℝ} {Ω : Set (E 2)} {T c C : ℝ} {U : ℝ → Fin 3 → ℝ}
    {f₀ : E 2 → ℝ} (hΩ : IsBoundedLipschitzDomain Ω) (hT : 0 < T)
    (hσ : ∀ j, ContDiff ℝ 2 fun p : E 2 × (Fin 3 → ℝ) => σsq p.1 p.2 j) (hc : 0 < c)
    (hUm : ∀ i, AEStronglyMeasurable (fun t => U t i) (volume.restrict (Ioo 0 T)))
    (hUb : ∀ t ∈ Icc 0 T, ∀ i, |U t i| ≤ C)
    (hell : ∀ x ∈ Ω, ∀ t ∈ Icc 0 T, ∀ j, c ≤ σsq x (U t) j)
    (hf₀ : MemLp f₀ 2 (volume.restrict Ω)) :
    ∃ f : ℝ → E 2 → ℝ, IsStateSolution P σsq Ω T U f₀ f ∧
      ((∀ᵐ x ∂volume.restrict Ω, 0 ≤ f₀ x) →
        ∀ t ∈ Icc 0 T, ∀ᵐ x ∂volume.restrict Ω, 0 ≤ f t x) ∧
      ∀ g : ℝ → E 2 → ℝ, IsStateSolution P σsq Ω T U f₀ g →
        ∀ t ∈ Icc 0 T, g t =ᵐ[volume.restrict Ω] f t := by
  rcases Ω.eq_empty_or_nonempty with rfl | hne
  · refine ⟨0, ⟨hf₀, MathlibExt.Analysis.PDE.CylinderSobolev.memCSobolev_zero 0 T ∅,
      MemLp.zero, 0, fun _ => MemLp.zero, ae_of_all _ fun _ _ =>
        MathlibExt.Analysis.PDE.CylinderSobolev.isWeakDerivOn_zero ∅ _, ?_⟩, ?_, ?_⟩
    · intro ψ _ t _; simp
    · simp
    · intro g _ t _
      simp [Filter.EventuallyEq]
  · obtain ⟨f, hf⟩ := existence_only P hΩ hne hσ hT hc hUm hUb hell hf₀
    exact ⟨f, hf, positive_state hΩ hσ hT hc hUm hUb hell hf,
      fun _ hg => identical_states hΩ hσ hT hc hUm hUb hell hf hg⟩

end WantedExt.Biology.Epidemiology.StochasticSIRFokkerPlanckControlWanted
