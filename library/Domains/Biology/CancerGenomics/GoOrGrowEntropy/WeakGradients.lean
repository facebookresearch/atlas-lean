/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.GoOrGrowEntropy.Passage
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import MathlibExt.Probability.Moments.CorrelationCauchySchwarz

/-!
# Identifying the spatial derivatives of the limit

Test on arbitrary measurable time sets. A countable dense subset of the graph of the spatial
test derivative lets us remove a single null set of times for all spatial tests.
-/

open Filter MeasureTheory Set Topology
open scoped ContDiff RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)

@[expose] public section

namespace Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis.EntropyModel

variable {n : ℕ} (M : EntropyModel n)

/-- An interior compactly supported smooth test gives the weak partial derivative identity for
any field `C¹` on the closure, using `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`. -/
lemma smooth_partial {u : E n → ℝ} (hu : ContDiffOn ℝ 1 u (closure M.Ω)) (i : Fin n) :
    IsWeakPartialDerivOn M.Ω i u (M.dx u i) := by
  intro ψ hψ
  let e := EuclideanSpace.single i (1 : ℝ)
  have hzero (x : E n) (hx : x ∉ M.Ω) : ψ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hψ.2.2 h))
  have hzero' (x : E n) (hx : x ∉ M.Ω) : partialDeriv i ψ x = 0 := by
    have hz : fderiv ℝ ψ x = 0 := image_eq_zero_of_notMem_tsupport
      fun h => hx (hψ.2.2 (tsupport_fderiv_subset ℝ h))
    simp [partialDeriv, hz]
  have hmem {f : E n → ℝ} (hc : ContinuousOn f (closure M.Ω)) {g : E n → ℝ}
      (he : EqOn f g M.Ω) (hz : ∀ x ∉ M.Ω, g x = 0) : Integrable g := by
    have hi := (hc.integrableOn_compact (μ := volume) M.domain.2.2.2.1.isCompact_closure).mono_set
      subset_closure
    apply (integrableOn_iff_integrable_of_support_subset (by
      intro x hx; exact by_contra fun h => hx (hz x h))).mp
    exact hi.congr_fun he M.open_domain.measurableSet
  have hder (x) (hx : x ∈ M.Ω) : M.dx u i x = partialDeriv i u x := by
    rw [dx, partialDeriv, (M.hasFDerivAt_interior hu hx).fderiv]
  have hdψ : Continuous (partialDeriv i ψ) :=
    (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have h₁ : Integrable (fun x => partialDeriv i u x * ψ x) :=
    hmem ((M.dx_continuous hu i).mul hψ.1.continuous.continuousOn)
      (fun x hx => congrArg (· * ψ x) (hder x hx)) (fun x hx => by rw [hzero x hx, mul_zero])
  have h₂ : Integrable (fun x => u x * partialDeriv i ψ x) :=
    hmem (hu.continuousOn.mul hdψ.continuousOn) (fun _ _ => rfl)
      (fun x hx => by rw [hzero' x hx, mul_zero])
  have h₃ : Integrable (fun x => u x * ψ x) :=
    hmem (hu.continuousOn.mul hψ.1.continuous.continuousOn) (fun _ _ => rfl)
      (fun x hx => by rw [hzero x hx, mul_zero])
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := u) (g := ψ) (v := e)
    h₁ h₂ h₃ (fun _ hx => (M.hasFDerivAt_interior hu (hψ.2.2 hx)).differentiableAt)
    (fun x _ => hψ.1.differentiable (by simp) x)
  rw [setIntegral_congr_fun M.open_domain.measurableSet (f := fun x => M.dx u i x * ψ x)
      (g := fun x => partialDeriv i u x * ψ x) (fun x hx => congrArg (· * ψ x) (hder x hx)),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hzero' x hx, mul_zero]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hzero x hx, mul_zero])]
  exact he

section Product

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure ν]

private lemma set_pairing [SFinite μ] {f : X × Y → ℝ} (hf : MemLp f 2 (μ.prod ν))
    {g : X → ℝ} (hg : MemLp g 2 μ) {s : Set Y} (hs : MeasurableSet s) :
    (∫ t in s, ∫ x, f (x, t) * g x ∂μ ∂ν) =
      ∫ z, f z * (Prod.snd ⁻¹' s).indicator (fun z => g z.1) z ∂μ.prod ν := by
  have hi : Integrable (fun z => f z * (Prod.snd ⁻¹' s).indicator (fun z => g z.1) z)
      (μ.prod ν) :=
    hf.integrable_mul ((hg.comp_fst ν).indicator (measurable_snd hs).nullMeasurableSet)
  rw [← integral_indicator hs, integral_prod_symm _ hi]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  by_cases ht : t ∈ s
  · simp [ht]
  · simp [ht]

private lemma slice_pairing [SFinite μ]
    {f d : ℕ → X × Y → ℝ} {v w : X × Y → ℝ} (hf : StrongTwo (μ.prod ν) f v)
    (hd : WeakTwo (μ.prod ν) d w) {ψ χ : X → ℝ} (hψ : MemLp ψ 2 μ) (hχ : MemLp χ 2 μ)
    (he : ∀ j, ∀ᵐ t ∂ν, (∫ x, f j (x, t) * χ x ∂μ) = -∫ x, d j (x, t) * ψ x ∂μ) :
    ∀ᵐ t ∂ν, (∫ x, v (x, t) * χ x ∂μ) = -∫ x, w (x, t) * ψ x ∂μ := by
  have hl : Integrable (fun t => ∫ x, v (x, t) * χ x ∂μ) ν :=
    (hf.limit.integrable_mul (hχ.comp_fst ν)).integral_prod_right
  have hr : Integrable (fun t => ∫ x, w (x, t) * ψ x ∂μ) ν :=
    (hd.limit.integrable_mul (hψ.comp_fst ν)).integral_prod_right
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ hl hr.neg
  intro s hs _
  have h₁ := (hχ.comp_fst ν).indicator (measurable_snd hs).nullMeasurableSet
  have h₂ := (hψ.comp_fst ν).indicator (measurable_snd hs).nullMeasurableSet
  have hw : WeakTwo (μ.prod ν) (fun _ : ℕ => (Prod.snd ⁻¹' s).indicator
      (fun z : X × Y => χ z.1)) ((Prod.snd ⁻¹' s).indicator (fun z => χ z.1)) :=
    ⟨fun _ => h₁, h₁, ⟨_, fun _ => le_rfl⟩, fun _ _ => tendsto_const_nhds⟩
  have hleft := hw.pair hf
  have hright := (hd.test _ h₂).neg
  have heq (a : X × Y → ℝ) (ha : MemLp a 2 (μ.prod ν)) :
      (∫ z, (Prod.snd ⁻¹' s).indicator (fun z => χ z.1) z * a z ∂μ.prod ν) =
        ∫ t in s, ∫ x, a (x, t) * χ x ∂μ ∂ν := by
    rw [set_pairing ha hχ hs]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  simp_rw [heq v hf.limit, heq _ (hf.terms _)] at hleft
  simp only [Pi.neg_apply, integral_neg, set_pairing hd.limit hψ hs]
  apply tendsto_nhds_unique hleft
  apply hright.congr'
  refine Eventually.of_forall fun i => ?_
  dsimp only
  rw [← set_pairing (hd.terms i) hψ hs, ← integral_neg]
  exact integral_congr_ae ((ae_restrict_of_ae (he i)).mono fun _ hx => hx.symm)

end Product

private lemma interior_mem {ψ : E n → ℝ} (hψ : IsTestFunctionOn M.Ω ψ) (i : Fin n) :
    MemLp ψ 2 (volume.restrict M.Ω) ∧ MemLp (partialDeriv i ψ) 2 (volume.restrict M.Ω) := by
  have hc : Continuous (partialDeriv i ψ) :=
    (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  exact ⟨hψ.1.continuous.memLp_of_hasCompactSupport hψ.2.1,
    hc.memLp_of_hasCompactSupport (hψ.2.1.fderiv_apply ℝ (EuclideanSpace.single i 1))⟩

private lemma all_tests {ν : Measure ℝ} [IsFiniteMeasure ν]
    {u d : E n × ℝ → ℝ} (hu : MemLp u 2 ((volume.restrict M.Ω).prod ν))
    (hd : MemLp d 2 ((volume.restrict M.Ω).prod ν)) (i : Fin n)
    (he : ∀ ψ, IsTestFunctionOn M.Ω ψ → ∀ᵐ t ∂ν,
      (∫ x in M.Ω, u (x, t) * partialDeriv i ψ x) = -∫ x in M.Ω, d (x, t) * ψ x) :
    ∀ᵐ t ∂ν, IsWeakPartialDerivOn M.Ω i (fun x => u (x, t)) (fun x => d (x, t)) := by
  let μ := volume.restrict M.Ω
  let H := Lp ℝ 2 μ
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let : SecondCountableTopology (Lp ℝ 2 μ) := by
    unfold μ
    infer_instance
  let J (ψ : E n → ℝ) (hψ : IsTestFunctionOn M.Ω ψ) : H × H :=
    ((interior_mem M hψ i).1.toLp ψ, (interior_mem M hψ i).2.toLp (partialDeriv i ψ))
  let S : Set (H × H) := {p | ∃ ψ, ∃ hψ : IsTestFunctionOn M.Ω ψ, J ψ hψ = p}
  obtain ⟨D, hD, hcount, hclosure⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace S).exists_countable_dense_subset
  have hpair (p : H × H) (hp : p ∈ D) : ∀ᵐ t ∂ν,
      ∀ (hu' : MemLp (fun x => u (x, t)) 2 μ) (hd' : MemLp (fun x => d (x, t)) 2 μ),
        ⟪hu'.toLp _, p.2⟫ = -⟪hd'.toLp _, p.1⟫ := by
    obtain ⟨ψ, hψ, rfl⟩ := hD hp
    filter_upwards [he ψ hψ] with t ht
    intro hu' hd'
    simp only [J, CDIS.inner_toLp_two]
    exact ht
  filter_upwards [memLp_slices hu, memLp_slices hd, (ae_ball_iff hcount).mpr hpair] with t ht hd' hp
  have heq : EqOn (fun p : H × H => ⟪ht.toLp _, p.2⟫)
      (fun p : H × H => -⟪hd'.toLp _, p.1⟫) D := fun p h => hp p h ht hd'
  have heq' := heq.closure (continuous_const.inner continuous_snd)
    (continuous_const.inner continuous_fst).neg
  intro ψ hψ
  have he'' := heq' (hclosure (show J ψ hψ ∈ S from ⟨ψ, hψ, rfl⟩))
  simpa only [J, CDIS.inner_toLp_two] using he''

/-- On a finite cylinder, if each approximating slice is `C¹` on the closure at almost every
time, the fields converge strongly in `L²` and each coordinate derivative within the closure
converges weakly in `L²`, then the limits satisfy `MemL2H1` with those derivatives. -/
theorem limit_memL2H1 {T : ℝ} {f : ℕ → E n × ℝ → ℝ} {v : E n × ℝ → ℝ}
    {G : Fin n → E n × ℝ → ℝ}
    (hs : ∀ j, ∀ᵐ t ∂volume.restrict (Ioo 0 T), ContDiffOn ℝ 1 (fun x => f j (x, t)) (closure M.Ω))
    (hf : StrongTwo (volume.restrict (M.Ω ×ˢ Ioo 0 T)) f v)
    (hg : ∀ i, WeakTwo (volume.restrict (M.Ω ×ˢ Ioo 0 T))
      (fun j z => M.dx (fun x => f j (x, z.2)) i z.1) (G i)) :
    MemL2H1 M.Ω T (fun x t => v (x, t)) (fun i x t => G i (x, t)) := by
  refine ⟨hf.limit, fun i => (hg i).limit, ?_⟩
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hf hg
  have hall (i : Fin n) : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      IsWeakPartialDerivOn M.Ω i (fun x => v (x, t)) (fun x => G i (x, t)) := by
    apply all_tests M hf.limit (hg i).limit i
    intro ψ hψ
    obtain ⟨h₁, h₂⟩ := interior_mem M hψ i
    exact slice_pairing hf (hg i) h₁ h₂ fun j => (hs j).mono fun _ ht =>
      M.smooth_partial ht i ψ hψ
  filter_upwards [memLp_slices hf.limit, ae_all_iff.mpr hall,
    ae_all_iff.mpr (fun i => memLp_slices (hg i).limit)] with t hv h₁ h₂
  exact ⟨hv, fun i => ⟨h₂ i, h₁ i⟩⟩

section Extraction

variable {M} {k : ℕ} {K h ε δ C : ℝ} {φ : Fin k → E n → ℝ}

/-- Spatial field whose derivative is to be taken weakly: `√(1+m)` for migrating cells,
and the state value itself for the other two fields. -/
noncomputable def State.carrier (u : M.State K) (c : Component) : E n → ℝ :=
  if c = .migrating then u.root c else u.value c

/-- Each carrier is `C¹` on the closure. -/
lemma State.carrier_smooth (u : M.State K) (c : Component) :
    ContDiffOn ℝ 1 (u.carrier c) (closure M.Ω) := by
  unfold carrier
  split
  · exact u.root_smooth _
  · exact u.value_smooth _

/-- The coordinate derivative of a carrier, optionally multiplied by the square root of the
migrating density for the two nondiffusing components. -/
noncomputable def State.spatial (u : M.State K) (c : Component) (i : Fin n) (b : Bool)
    (x : E n) : ℝ :=
  if b ∧ c ≠ .migrating then √(u.m x) * M.dx (u.carrier c) i x else M.dx (u.carrier c) i x

/-- Each spatial factor is continuous on the closure. -/
lemma State.spatial_continuous (u : M.State K) (c : Component) (i : Fin n) (b : Bool) :
    ContinuousOn (u.spatial c i b) (closure M.Ω) := by
  have hc := M.dx_continuous (u.carrier_smooth c) i
  unfold spatial
  split
  · exact u.cm.continuousOn.sqrt.mul hc
  · exact hc

private lemma spatial_unweighted (M : EntropyModel n) :
    ∃ A > 0, ∀ {K} (u : M.State K) (c : Component), c ≠ .migrating → ∀ i,
      (∫ x in M.Ω, M.dx (u.carrier c) i x ^ 2) ≤ A * u.total := by
  obtain ⟨A, hA, h⟩ := state_gradient_bound M
  refine ⟨A, hA, ?_⟩
  intro K u c hc i
  have hle {f : E n → ℝ} (hf : ContDiffOn ℝ 1 f (closure M.Ω)) :
      (∫ x in M.Ω, M.dx f i x ^ 2) ≤ ∫ x in M.Ω, ‖fderivWithin ℝ f (closure M.Ω) x‖ ^ 2 := by
    apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      (M.integrable_sq (hf.continuousOn_fderivWithin M.domain.uniqueDiffOn_closure le_rfl).norm)
    exact ae_of_all _ fun x => by
      change M.dx f i x ^ 2 ≤ ‖fderivWithin ℝ f (closure M.Ω) x‖ ^ 2
      rw [dx_norm_sq]
      exact Finset.single_le_sum (f := fun j => M.dx f j x ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)
  apply (hle (u.carrier_smooth c)).trans
  apply le_trans _ (h u)
  cases c with
  | migrating => exact False.elim (hc rfl)
  | proliferating => exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)
  | tissue => exact le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)

private lemma spatial_weighted (t : M.Trajectory K h ε δ C φ) (j : ℕ) (c : Component) (i : Fin n) :
    let u := t.u (j + 1)
    (∫ x in M.Ω, u.spatial c i true x ^ 2) ≤ u.loss (t.q j) := by
  intro u
  have he := t.weighted_gradient_bound j (c := 1) zero_le_one
  let r := u.root .migrating
  let D := ∫ x in M.Ω, ‖fderivWithin ℝ r (closure M.Ω) x‖ ^ 2
  let W (f : E n → ℝ) := ∫ x in M.Ω, ∑ l, (√(u.m x) * M.dx f l x) ^ 2
  change 4 * D + W u.p + W u.v ≤ u.loss (t.q j) at he
  have hd : 0 ≤ D := integral_nonneg fun _ => sq_nonneg _
  have hw (f) : 0 ≤ W f := integral_nonneg fun _ => by positivity
  have hle {f : E n → ℝ} (hf : ContDiffOn ℝ 1 f (closure M.Ω)) :
      (∫ x in M.Ω, (√(u.m x) * M.dx f i x) ^ 2) ≤ W f := by
    have hi : IntegrableOn (fun x => ∑ l, (√(u.m x) * M.dx f l x) ^ 2) M.Ω :=
      integrable_finsetSum _ fun l _ => M.integrable_sq
        (u.cm.continuousOn.sqrt.mul (M.dx_continuous hf l))
    exact integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hi (ae_of_all _ fun x =>
      Finset.single_le_sum (f := fun l => (√(u.m x) * M.dx f l x) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  cases c with
  | migrating =>
    apply le_trans (b := D) _ (by linarith only [he, hd, hw u.p, hw u.v])
    have hc := (u.root_smooth .migrating).continuousOn_fderivWithin M.domain.uniqueDiffOn_closure
      le_rfl
    apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (M.integrable_sq hc.norm)
    apply ae_of_all
    intro x
    change M.dx r i x ^ 2 ≤ ‖fderivWithin ℝ r (closure M.Ω) x‖ ^ 2
    rw [dx_norm_sq]
    exact Finset.single_le_sum (f := fun l => M.dx r l x ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
  | proliferating => exact (hle u.cp).trans (by linarith only [he, hd, hw u.v])
  | tissue => exact (hle u.cv).trans (by linarith only [he, hd, hw u.p])

/-- The integral of any squared spatial factor in the new state is bounded by a model constant
times the cell size, including the case of zero tissue density. -/
theorem spatial_estimate (M : EntropyModel n) :
    ∃ A > 0, ∀ {k : ℕ} {K h ε δ C : ℝ} {φ : Fin k → E n → ℝ}
      (t : M.Trajectory K h ε δ C φ) (j : ℕ) (c : Component) (i : Fin n) (b : Bool),
      (∫ x in M.Ω, (t.u (j + 1)).spatial c i b x ^ 2) ≤ A * t.size j := by
  obtain ⟨A, hA, he⟩ := spatial_unweighted M
  refine ⟨1 + A, by positivity, ?_⟩
  intro k K h ε δ C φ t j c i b
  have hs := t.size_nonneg j
  have hl : (t.u (j + 1)).loss (t.q j) ≤ t.size j :=
    le_add_of_nonneg_left (add_nonneg ((t.u j).mass_bounds.1.trans (t.u j).mass_bounds.2)
      ((t.u (j + 1)).mass_bounds.1.trans (t.u (j + 1)).mass_bounds.2))
  have hw := ((spatial_weighted t j c i).trans hl).trans
    (le_mul_of_one_le_left hs (le_add_of_nonneg_right hA.le))
  cases b with
  | true => exact hw
  | false =>
    by_cases h : c = .migrating
    · simpa [State.spatial, h] using hw
    · exact ((he _ c h i).trans (mul_le_mul_of_nonneg_left (t.sample_total_le true j) hA.le)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left one_pos.le) hs)

/-- Volume on the spatial domain and a finite open time interval. -/
noncomputable abbrev cylinder (M : EntropyModel n) (T : ℝ) := volume.restrict (M.Ω ×ˢ Ioo 0 T)

/-- The space-time cylinder of a model has finite volume for any real endpoint. -/
lemma finite_cylinder (M : EntropyModel n) (T : ℝ) : IsFiniteMeasure (M.cylinder T) := by
  apply isFiniteMeasure_restrict.mpr
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_ne_top M.domain.2.2.2.1.measure_lt_top.ne measure_Ioo_lt_top.ne

namespace Approximation

variable {P : M.Probes} (F : M.Approximation P)

/-- Spatial factors of the right time interpolant. -/
noncomputable def grad (c : Component) (i : Fin n) (b : Bool) (l : ℕ) (z : E n × ℝ) : ℝ :=
  ((F.path l).u (⌊z.2 / F.h l⌋₊ + 1)).spatial c i b z.1

private lemma lift_estimate {f : ℕ → ℕ → E n → ℝ}
    (hf : ∀ l j, ContinuousOn (f l j) (closure M.Ω)) {A : ℝ} (ha : 0 < A)
    (hb : ∀ l j, (∫ x in M.Ω, f l j x ^ 2) ≤ A * (F.path l).size j) {T : ℝ} (hT : 0 < T) :
    (∀ l, MemLp (fun z : E n × ℝ => f l ⌊z.2 / F.h l⌋₊ z.1) 2 (M.cylinder T)) ∧
      ∃ B : ℝ, ∀ l, (∫ z, f l ⌊z.2 / F.h l⌋₊ z.1 ^ 2 ∂M.cylinder T) ≤ B := by
  obtain ⟨D, hD, hd⟩ := F.size_bound hT
  let g (l : ℕ) (z : E n × ℝ) := f l ⌊z.2 / F.h l⌋₊ z.1
  have hi (l) : Integrable (g l) (M.cylinder T) ∧
      Integrable (fun z => g l z ^ 2) (M.cylinder T) := by
    have hsub : M.Ω ×ˢ Ioo 0 T ⊆ M.Ω ×ˢ Ioo 0 (F.count T l * F.h l) :=
      prod_mono subset_rfl (Ioo_subset_Ioo_right (F.count_bounds hT.le l).1.le)
    have hh := (F.path l).step.pos
    have hi (j) := ((hf l j).integrableOn_compact (μ := volume)
      M.domain.2.2.2.1.isCompact_closure).mono_set subset_closure
    exact ⟨(grid_space_integral M.open_domain hh (f := f l) hi _).1.mono_set hsub,
      (grid_space_integral M.open_domain hh (f := fun j x => f l j x ^ 2)
        (fun j => M.integrable_sq (hf l j)) _).1.mono_set hsub⟩
  refine ⟨fun l => (memLp_two_iff_integrable_sq (hi l).1.aestronglyMeasurable).mpr (hi l).2,
    A * D, ?_⟩
  intro l
  have hint : Integrable (fun z => g l z ^ 2)
      ((volume.restrict M.Ω).prod (volume.restrict (Ioo 0 T))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hi l).2
  change (∫ z, g l z ^ 2 ∂M.cylinder T) ≤ _
  unfold cylinder
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hint]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hd l).2 ha.le)
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => integral_nonneg fun _ => sq_nonneg _)
    ((hd l).1.const_mul A) (ae_of_all _ fun t => hb l ⌊t / F.h l⌋₊)

/-- On every positive finite time horizon, the shifted square root derivatives, both other
spatial derivatives, and the latter two multiplied by `√m` have weak `L²` limits along a common
further subsequence of any given subsequence. -/
theorem extract_gradients {T : ℝ} (hT : 0 < T) (σ : ℕ → ℕ) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ c i b, ∃ v : E n × ℝ → ℝ,
      WeakTwo (M.cylinder T) (fun j => F.grad c i b (σ (τ j))) v := by
  obtain ⟨A, hA, h⟩ := spatial_estimate M
  have hm (c i b) := F.lift_estimate (f := fun l j => ((F.path l).u (j + 1)).spatial c i b)
    (fun l j => State.spatial_continuous _ _ _ _) hA (fun _ _ => h _ _ _ _ _) hT
  have hb (p : Component × Fin n × Bool) : ∃ B : ℝ, ∀ j,
      (∫ z, F.grad p.1 p.2.1 p.2.2 (σ j) z ^ 2 ∂M.cylinder T) ≤ B := by
    obtain ⟨B, hB⟩ := (hm p.1 p.2.1 p.2.2).2
    exact ⟨B, fun _ => hB _⟩
  obtain ⟨τ, hτ, he⟩ := simultaneous_weak (μ := M.cylinder T)
    (f := fun p : Component × Fin n × Bool => fun j => F.grad p.1 p.2.1 p.2.2 (σ j))
    (fun p j => (hm p.1 p.2.1 p.2.2).1 (σ j)) hb
  exact ⟨τ, hτ, fun c i b => he (c, i, b)⟩

end Approximation

end Extraction

section Limits

variable {M} {P : M.Probes} {F : M.Approximation P} {T : ℝ}

/-- Global representatives and one subsequence giving strong `L¹` convergence of the three
fields and both lagged nondiffusing fields on all finite cylinders. -/
structure FieldLimit (F : M.Approximation P) where
  /-- The limiting fields. -/
  v : Component → E n × ℝ → ℝ
  /-- Subsequence used for convergence on every cylinder. -/
  σ : ℕ → ℕ
  strict : StrictMono σ
  strong : ∀ T : ℝ, 0 < T → ∀ c a, (c = .migrating → a = true) →
    StrongOne (M.cylinder T) (fun i => F.density a c (σ i)) (v c)

/-- In dimension at most three every refining family admits global `L¹` limits on finite
cylinders, by `Approximation.strong_limits`. -/
theorem Approximation.fieldLimit (F : M.Approximation P) (hn : n ≤ 3) :
    Nonempty (FieldLimit F) := by
  obtain ⟨σ, hσ, v, h⟩ := F.strong_limits hn
  exact ⟨⟨v, σ, hσ, fun T hT c a ha => ⟨fun _ => F.density_integrable a c hT _,
    (h c T hT).1, (h c T hT).2 a ha⟩⟩⟩

/-- A further subsequence on a fixed positive finite cylinder, with all five limits almost
everywhere and weak `L²` convergence of each spatial factor. The spatial limits are denoted by
`G`. For a nondiffusing component, `true` selects its derivative multiplied by `√m`. -/
structure CylinderLimit (L : FieldLimit F) (T : ℝ) where
  pos : 0 < T
  /-- Subsequent grid indices. -/
  τ : ℕ → ℕ
  strict : StrictMono τ
  point : ∀ᵐ z ∂M.cylinder T, ∀ c a, (c = .migrating → a = true) →
    Tendsto (fun j => F.density a c (L.σ (τ j)) z) atTop (𝓝 (L.v c z))
  /-- Spatial weak limit representatives. -/
  G : Component → Fin n → Bool → E n × ℝ → ℝ
  weak : ∀ c i b, WeakTwo (M.cylinder T) (fun j => F.grad c i b (L.σ (τ j))) (G c i b)

/-- For any positive finite horizon, choose the common almost everywhere subsequence and then
extract weak limits of all spatial factors. -/
theorem FieldLimit.extract (L : FieldLimit F) (hT : 0 < T) : Nonempty (CylinderLimit L T) := by
  let I := {p : Component × Bool // p.1 = .migrating → p.2 = true}
  obtain ⟨σ, hσ, hs⟩ := simultaneous_ae (μ := M.cylinder T)
    (f := fun p : I => fun i => F.density p.val.2 p.val.1 (L.σ i))
    (g := fun p => L.v p.val.1) (fun p => L.strong T hT _ _ p.property)
  obtain ⟨τ, hτ, ht⟩ := F.extract_gradients hT (L.σ ∘ σ)
  choose G hG using ht
  refine ⟨⟨hT, σ ∘ τ, hσ.comp hτ, ?_, G, hG⟩⟩
  exact hs.mono fun _ hz c a h => (hz ⟨(c, a), h⟩).comp hτ.tendsto_atTop

namespace CylinderLimit

variable {L : FieldLimit F} (W : CylinderLimit L T)

/-- Original grid index of the `j`th term on this cylinder. -/
def idx (j : ℕ) := L.σ (W.τ j)

/-- The map back to original grid indices is strictly increasing. -/
lemma strict_idx : StrictMono W.idx := L.strict.comp W.strict

/-- The right interpolated component along the selected grids. -/
noncomputable def current (c : Component) (j : ℕ) := F.density true c (W.idx j)

/-- Both current and lagged interpolants inherit integral convergence for their respective
components. The migrating component is required to be current. -/
lemma strong (c : Component) (a : Bool) (ha : c = .migrating → a = true) :
    StrongOne (M.cylinder T) (fun j => F.density a c (W.idx j)) (L.v c) :=
  (L.strong T W.pos c a ha).subseq W.strict

include W in
/-- Nonnegativity and both invariant boxes hold almost everywhere on the cylinder. -/
lemma boxes : ∀ᵐ z ∂M.cylinder T, 0 ≤ L.v .migrating z ∧
    L.v .proliferating z ∈ Icc 0 M.A ∧ L.v .tissue z ∈ Icc 0 M.L := by
  filter_upwards [W.point, ae_restrict_mem (M.open_domain.measurableSet.prod measurableSet_Ioo)]
    with z hz hz'
  have hx := subset_closure hz'.1
  let u := fun j => (F.path (W.idx j)).u (⌊z.2 / F.h (W.idx j)⌋₊ + 1)
  exact ⟨ge_of_tendsto (hz .migrating true (fun _ => rfl))
      (Eventually.of_forall fun j => ((u j).bm z.1 hx).1),
    isClosed_Icc.mem_of_tendsto (hz .proliferating true (fun _ => rfl))
      (Eventually.of_forall fun j => (u j).bp z.1 hx),
    isClosed_Icc.mem_of_tendsto (hz .tissue true (fun _ => rfl))
      (Eventually.of_forall fun j => (u j).bv z.1 hx)⟩

/-- The current right field and each allowed lagged field of a nondiffusing component converge
strongly in `L²` on the cylinder, by bounded convergence. -/
lemma strong_bounded (c : Component) (hc : c ≠ .migrating) (a : Bool) :
    StrongTwo (M.cylinder T) (fun j => F.density a c (W.idx j)) (L.v c) := by
  have := M.finite_cylinder T
  have he := W.strong c a (fun h => False.elim (hc h))
  apply bounded_strong_two (B := max M.A M.L) (fun j => (he.terms j).aestronglyMeasurable)
    he.limit.aestronglyMeasurable _ (W.point.mono fun _ hz => hz c a (fun h => False.elim (hc h)))
  intro j
  apply ae_restrict_of_forall_mem (M.open_domain.measurableSet.prod measurableSet_Ioo)
  intro z hz
  let u := (F.path (W.idx j)).sample a ⌊z.2 / F.h (W.idx j)⌋₊
  have hx := subset_closure hz.1
  change |u.value c z.1| ≤ _
  rw [abs_of_nonneg (u.value_nonneg _ hx)]
  cases c with
  | migrating => exact False.elim (hc rfl)
  | proliferating => exact (u.bp _ hx).2.trans (le_max_left _ _)
  | tissue => exact (u.bv _ hx).2.trans (le_max_right _ _)

/-- The square root of the migrating density, shifted by `b ≥ 0` before taking the root,
converges strongly in `L²` on the cylinder. -/
lemma strong_root {b : ℝ} (hb : 0 ≤ b) :
    StrongTwo (M.cylinder T) (fun j z => √(b + W.current .migrating j z))
      (fun z => √(b + L.v .migrating z)) := by
  have := M.finite_cylinder T
  have hm : StrongOne (M.cylinder T) (W.current .migrating) (L.v .migrating) :=
    W.strong .migrating true (fun _ => rfl)
  have h : StrongOne (M.cylinder T) (fun j z => b + W.current .migrating j z)
      (fun z => b + L.v .migrating z) := by
    refine ⟨fun i => (integrable_const _).add (hm.terms i), (integrable_const _).add hm.limit, ?_⟩
    simpa only [add_sub_add_left_eq_sub] using hm.tends
  apply h.sqrt _ (W.boxes.mono fun _ hz => add_nonneg hb hz.1)
  intro j
  apply ae_restrict_of_forall_mem (M.open_domain.measurableSet.prod measurableSet_Ioo)
  intro z hz
  exact add_nonneg hb (((F.path (W.idx j)).u (⌊z.2 / F.h (W.idx j)⌋₊ + 1)).bm _
    (subset_closure hz.1)).1

end CylinderLimit

/-- The carriers of the limiting weak derivatives: `√(1+m)`, `p` and `v`. -/
noncomputable def FieldLimit.carrier
    (L : FieldLimit F) (c : Component) (z : E n × ℝ) : ℝ :=
  if c = .migrating then √(1 + L.v .migrating z) else L.v c z

namespace CylinderLimit

variable {L : FieldLimit F} (W : CylinderLimit L T)

/-- On this cylinder the three carriers belong to `L²` in time with values in `H¹` and their
weak derivatives are the extracted unweighted limits. -/
theorem carrier_mem (c : Component) :
    MemL2H1 M.Ω T (fun x t => L.carrier c (x, t)) (fun i x t => W.G c i false (x, t)) := by
  let f (j : ℕ) (z : E n × ℝ) :=
    ((F.path (W.idx j)).u (⌊z.2 / F.h (W.idx j)⌋₊ + 1)).carrier c z.1
  have h : StrongTwo (M.cylinder T) f (L.carrier c) := by
    by_cases hc : c = .migrating
    · subst c
      exact W.strong_root zero_le_one
    · have he : L.carrier c = L.v c := by funext z; simp [FieldLimit.carrier, hc]
      rw [he]
      simp only [f, State.carrier, ite_eq_right hc]
      exact W.strong_bounded c hc true
  exact M.limit_memL2H1 (f := f) (fun j => ae_of_all _ fun t =>
    ((F.path (W.idx j)).u (⌊t / F.h (W.idx j)⌋₊ + 1)).carrier_smooth c)
    h (fun i => W.weak c i false)

/-- For either nondiffusing component, its weighted gradients converge weakly in `L²` to the
limiting square root of migrating density times the unweighted weak gradient. -/
theorem weighted (c : Component) (hc : c ≠ .migrating) (i : Fin n) :
    WeakTwo (M.cylinder T) (fun j => F.grad c i true (W.idx j))
      (fun z => √(L.v .migrating z) * W.G c i false z) := by
  have := M.finite_cylinder T
  have hs : StrongTwo (M.cylinder T) (fun j z => √(W.current .migrating j z))
      (fun z => √(L.v .migrating z)) := by simpa only [zero_add] using W.strong_root le_rfl
  have he : (fun j => F.grad c i true (W.idx j)) =
      (fun j z => √(W.current .migrating j z) * F.grad c i false (W.idx j) z) := by
    funext j z
    simp [Approximation.grad, State.spatial, hc, current, Approximation.density, Trajectory.sample,
      State.value]
  have hw : WeakTwo (M.cylinder T) (fun j => F.grad c i true (W.idx j)) (W.G c i true) :=
    W.weak c i true
  rw [he] at hw ⊢
  exact (W.weak c i false).identify hs hw

end CylinderLimit

end Limits

section Bounds

variable {M} {P : M.Probes} {F : M.Approximation P} {T : ℝ} {L : FieldLimit F}
    {m₀ p₀ v₀ : E n → ℝ}

private lemma mem_current (F : M.Approximation P) (l : ℕ) (t : ℝ) :
    MemLp (fun x => F.density true .migrating l (x, t)) 2 (volume.restrict M.Ω) := by
  let u := (F.path l).u (⌊t / F.h l⌋₊ + 1)
  have hc := u.cm.continuousOn
  exact (memLp_two_iff_integrable_sq ((hc.mono subset_closure).aestronglyMeasurable
    M.open_domain.measurableSet)).mpr (M.integrable_sq hc)

private lemma current_bound (F : M.Approximation P) (hn : n ≤ 3) (hT : 0 < T) :
    ∃ B : ℝ, ∀ l, let f := fun t =>
        (eLpNorm (fun x => F.density true .migrating l (x, t)) 2 (volume.restrict M.Ω)).toReal
      IntegrableOn f (Ioo 0 T) ∧ (∫ t in Ioo 0 T, f t) ≤ B := by
  obtain ⟨B, hB, hs⟩ := Trajectory.slice_bound M hn
  obtain ⟨D, _, hd⟩ := F.size_bound hT
  refine ⟨B * D, ?_⟩
  intro l f
  let t := F.path l
  let d (j : ℕ) := √(∫ x in M.Ω, (t.u (j + 1)).m x ^ 2)
  have he (s) : f s = d ⌊s / F.h l⌋₊ := by
    have h := mem_current F l s
    rw [show f s = ‖h.toLp _‖ from (Lp.norm_toLp _ h).symm, CDIS.norm_toLp_two]
    rfl
  have hsub : Ioo 0 T ⊆ Ioo 0 (F.count T l * F.h l) :=
    Ioo_subset_Ioo_right (F.count_bounds hT.le l).1.le
  have hi : IntegrableOn f (Ioo 0 T) :=
    ((grid_integral t.step.pos d (F.count T l)).1.mono_set hsub).congr_fun
      (fun s _ => (he s).symm) measurableSet_Ioo
  refine ⟨hi, le_trans ?_ (mul_le_mul_of_nonneg_left (hd l).2 hB.le)⟩
  rw [← integral_const_mul]
  apply integral_mono hi ((hd l).1.const_mul B)
  intro s
  rw [he]
  let j := ⌊s / F.h l⌋₊
  apply (hs t j).trans
  have h₀ := (t.u j).mass_bounds.1.trans (t.u j).mass_bounds.2
  exact mul_le_mul_of_nonneg_left (add_le_add (le_add_of_nonneg_of_le h₀
    (t.u (j + 1)).mass_bounds.2) le_rfl) hB.le

/-- On any finite cylinder of positive duration and in dimension at most three, the migrating
limit has square-integrable spatial slices at almost every time, and the slice norms are
integrable in time. -/
theorem CylinderLimit.migrating_slices (W : CylinderLimit L T) (hn : n ≤ 3) :
    (∀ᵐ t ∂volume.restrict (Ioo 0 T), MemLp (fun x => L.v .migrating (x, t)) 2
      (volume.restrict M.Ω)) ∧ IntegrableOn (fun t => (eLpNorm
        (fun x => L.v .migrating (x, t)) 2 (volume.restrict M.Ω)).toReal) (Ioo 0 T) := by
  obtain ⟨B, hB⟩ := current_bound F hn W.pos
  have h := W.strong .migrating true (fun _ => rfl)
  have ht := W.point.mono fun _ hz => hz .migrating true (fun _ => rfl)
  unfold cylinder at h ht
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at h ht
  exact slice_limit (fun j => (h.terms j).aestronglyMeasurable) h.limit.aestronglyMeasurable ht
    (fun j => ae_of_all _ (mem_current F (W.idx j))) (fun j => (hB (W.idx j)).1)
    (fun j => (hB (W.idx j)).2)

/-- A time-independent bound used in `FieldLimit.global_mass` for almost every positive time. -/
noncomputable def Approximation.massCap (F : M.Approximation P) : ℝ :=
  max F.B (M.P.lam * M.A * volume.real M.Ω / M.P.γ) + 1

private lemma mass_eventually (F : M.Approximation P) (hr : Refines F m₀ p₀ v₀) (hT : 0 < T) :
    ∀ᶠ l in atTop, ∀ t ∈ Ioo 0 T, (∫ x in M.Ω, ‖F.density true .migrating l (x, t)‖) ≤
      F.massCap := by
  have he := ((hr.penalties.const_mul (T + 1)).mul_const (F.bound T)).sqrt
  rw [mul_zero, zero_mul, Real.sqrt_zero] at he
  filter_upwards [he.eventually (gt_mem_nhds one_pos)] with l hl
  intro t ht
  let N := ⌊t / F.h l⌋₊ + 1
  let u := (F.path l).u N
  have hn : N ≤ F.count T l := Nat.succ_le_succ
    (Nat.floor_mono (div_le_div_of_nonneg_right ht.2.le (F.path l).step.pos.le))
  have htime := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn)
    (F.path l).step.pos.le).trans (F.count_bounds hT.le l).2
  have heq : (∫ x in M.Ω, ‖F.density true .migrating l (x, t)‖) = u.mass := by
    apply setIntegral_congr_fun M.open_domain.measurableSet
    intro x hx
    exact Real.norm_of_nonneg (u.bm x (subset_closure hx)).1
  rw [heq]
  obtain ⟨j, hj⟩ := hr.constant l
  apply ((F.path l).mass_bound j hj N).trans
  apply add_le_add (max_le_max (((F.path l).u 0).mass_bounds.2.trans (F.initial l)) le_rfl)
  have hc : 0 ≤ (F.path l).ceiling N :=
    mul_nonneg (((F.path l).u 0).mass_bounds.1.trans ((F.path l).u 0).mass_bounds.2)
      (Real.exp_pos _).le
  apply le_trans _ (le_of_lt hl)
  apply Real.sqrt_le_sqrt
  exact mul_le_mul (mul_le_mul_of_nonneg_right htime (F.path l).penalty.le)
    (F.ceiling_le hT.le l N hn) hc (mul_nonneg (by positivity) (F.path l).penalty.le)

private lemma mass_limit (W : CylinderLimit L T) (hr : Refines F m₀ p₀ v₀) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), MemLp (fun x => L.v .migrating (x, t)) 1
      (volume.restrict M.Ω) ∧ (∫ x in M.Ω, ‖L.v .migrating (x, t)‖) ≤ F.massCap := by
  let μ := volume.restrict M.Ω
  have ht := W.point.mono fun _ hz => hz .migrating true (fun _ => rfl)
  have hm := (W.strong .migrating true (fun _ => rfl)).limit
  unfold cylinder at ht hm
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at ht hm
  have h₀ : 0 ≤ F.massCap := by
    have hB := (((F.path 0).u 0).mass_bounds.1.trans ((F.path 0).u 0).mass_bounds.2).trans
      (F.initial 0)
    exact add_nonneg (hB.trans (le_max_left _ _)) zero_le_one
  filter_upwards [ae_slices ht, hm.prod_left_ae, ae_restrict_mem measurableSet_Ioo]
    with t hlim hv ht
  refine ⟨memLp_one_iff_integrable.mpr hv, ?_⟩
  let f (j : ℕ) (x : E n) := W.current .migrating j (x, t)
  have hμ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr M.domain.2.2.2.1.measure_lt_top.ne
  have hf (j) : Integrable (f j) μ := (mem_current F (W.idx j) t).integrable (by norm_num)
  have he := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 1) (f := f)
    (fun j => (hf j).aestronglyMeasurable) _ hv.aestronglyMeasurable hlim
  have hu : ∀ᶠ j in atTop, eLpNorm (f j) 1 μ ≤ ENNReal.ofReal F.massCap := by
    filter_upwards [W.strict_idx.tendsto_atTop.eventually (mass_eventually F hr W.pos)] with j hj
    rw [eLpNorm_one_eq_lintegral_eNorm (hf j).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hf j)]
    exact ENNReal.ofReal_le_ofReal (hj t ht)
  rw [eLpNorm_one_eq_lintegral_eNorm hv.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hv] at he
  exact (ENNReal.ofReal_le_ofReal_iff h₀).mp (he.trans (liminf_le_of_frequently_le hu.frequently))

private lemma positive_horizons : Ioi (0 : ℝ) = ⋃ i : ℕ, Ioo 0 ((i : ℝ) + 1) := by
  ext x
  constructor
  · intro hx
    obtain ⟨j, hj⟩ := exists_nat_gt x
    exact mem_iUnion.mpr ⟨j, hx, hj.trans (lt_add_one _)⟩
  · intro hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact hj.1

/-- For a family refining the specified initial data, its limiting migrating density has an
almost everywhere uniform mass bound on the full positive time axis. -/
theorem FieldLimit.global_mass (L : FieldLimit F) (hr : Refines F m₀ p₀ v₀) :
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), MemLp (fun x => L.v .migrating (x, t)) 1
      (volume.restrict M.Ω) ∧ (∫ x in M.Ω, ‖L.v .migrating (x, t)‖) ≤ F.massCap := by
  rw [positive_horizons, ae_restrict_iUnion_iff]
  intro i
  obtain ⟨W⟩ := L.extract (show 0 < (i : ℝ) + 1 by positivity)
  exact mass_limit W hr

/-- Each nondiffusing limit is essentially bounded on the full space-time domain. -/
theorem FieldLimit.global_bounded (L : FieldLimit F) (c : Component) (hc : c ≠ .migrating) :
    MemLp (L.v c) ⊤ (volume.restrict (M.Ω ×ˢ Ioi 0)) := by
  rw [positive_horizons, prod_iUnion]
  apply memLp_top_of_bound _ (max M.A M.L)
  · rw [ae_restrict_iUnion_iff]
    intro i
    obtain ⟨W⟩ := L.extract (show 0 < (i : ℝ) + 1 by positivity)
    filter_upwards [W.boxes] with z hz
    rw [Real.norm_eq_abs]
    cases c with
    | migrating => exact False.elim (hc rfl)
    | proliferating => rw [abs_of_nonneg hz.2.1.1]; exact hz.2.1.2.trans (le_max_left _ _)
    | tissue => rw [abs_of_nonneg hz.2.2.1]; exact hz.2.2.2.trans (le_max_right _ _)
  · rw [aestronglyMeasurable_iUnion_iff]
    intro i
    exact (L.strong _ (by positivity) c true (fun _ => rfl)).limit.aestronglyMeasurable

end Bounds

end Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis.EntropyModel
