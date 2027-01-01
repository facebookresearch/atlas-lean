/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DarcyPermeabilityLimit.Surface
import Domains.Biology.CancerGenomics.CahnHilliardDarcySolute
import Domains.Biology.CancerGenomics.CahnHilliardEarlyStates
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import MathlibExt.Analysis.PDE.WeakMollification
import MathlibExt.Analysis.PDE.SobolevEmbeddingContinuous
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Spatial averages on an inward patch

A compactly supported smooth density averages translates of the zero extension. At points
where the scaled support stays inside the domain, the first partial derivatives of the average
are averages of the corresponding weak derivatives. The approximation in square mean uses
continuity of translation, not differentiability of the zero extension across the boundary.
A finite smooth partition of unity then gives a simultaneous approximation of the function
and its weak first derivatives on the entire domain.
-/

open Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
  (E partialDeriv mixedDeriv)
open Domains.Biology.CancerGenomics.CahnHilliardEarlyStates (mixedDeriv_single)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open MathlibExt.Analysis.PDE.CylinderSobolev
open MathlibExt.Analysis.PDE.WeakMollification
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal ContDiff Convolution RealInnerProductSpace

namespace Domains.Biology.CancerGenomics.DarcyPermeabilityLimit

local notation "X" => E 3

variable {Ω : Set X} {u g : X → ℝ} {t : ℝ} {x : X} {i : Fin 3}

private theorem witness_controls_norm {D : (Fin 3 → ℕ) → X → ℝ}
    (hu : IsSobolevWitness 2 2 Ω u D) :
    MemSobolevOn 2 2 Ω u ∧ sobolevNorm 2 2 Ω u ≤ witnessSobolevNorm 2 2 Ω D := by
  have hm (m : Fin 3 → ℕ) (h : m ∈ multiIndices 3 2) :=
    hu.2 m (Finset.mem_filter.mp h).2
  have he : sobolevNorm 2 2 Ω u ≤ witnessSobolevNorm 2 2 Ω D := by
    apply Finset.sum_le_sum
    intro m h
    exact iInf₂_le (D m) ⟨(hm m h).1.aestronglyMeasurable, (hm m h).2⟩
  exact ⟨⟨hu.1, he.trans_lt (ENNReal.sum_lt_top.mpr fun m h => (hm m h).1.eLpNorm_lt_top)⟩, he⟩

/-- On a bounded three-dimensional domain with `C³` boundary, the essential supremum of any
function with an `H²` witness is bounded by a common finite constant times its witness norm.
This is `WantedExt.Analysis.SobolevEmbeddingContinuousWanted.sobolev_embedding_continuous`
with dimension three, order two and exponent two. -/
public theorem h2_sup_bound (hΩ : IsBoundedC3Domain Ω) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (f : X → ℝ) (D : (Fin 3 → ℕ) → X → ℝ),
      IsSobolevWitness 2 2 Ω f D →
        eLpNorm f ⊤ (volume.restrict Ω) ≤ C * witnessSobolevNorm 2 2 Ω D := by
  have hreg : (3 : ℝ≥0∞) / 2 < 2 := by
    rw [ENNReal.div_lt_iff (by simp) (by simp)]
    norm_num
  obtain ⟨C, _, hc, _, h⟩ :=
    (WantedExt.Analysis.SobolevEmbeddingContinuousWanted.sobolev_embedding_continuous
      3 (by decide) Ω (lipschitz_domain hΩ) hΩ.1.nonempty 2 (by norm_num) 2 (by decide)
      (.inr ⟨by norm_num, by simpa using hreg⟩)).2
  exact ⟨C, hc, fun f D hu => (h f (witness_controls_norm hu).1).trans
    (mul_le_mul_right (witness_controls_norm hu).2 C)⟩

/-- A nonnegative, smooth, compactly supported density of mass one on three-dimensional
Euclidean space, with an open ball containing its closed support. -/
public structure Profile where
  density : X → ℝ
  smooth : ContDiff ℝ ∞ density
  compact : HasCompactSupport density
  nonneg : ∀ w, 0 ≤ density w
  mass : ∫ w, density w = 1
  center : X
  radius : ℝ
  supported : tsupport density ⊆ ball center radius

namespace Profile

/-- A smooth probability density supported inside the ball of positive radius `δ` about `a`. -/
@[expose] public noncomputable def inBall (a : X) {δ : ℝ} (hδ : 0 < δ) : Profile :=
  let h := unit_mass_in_ball a hδ
  let hs := h.choose_spec
  ⟨h.choose, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, a, δ, hs.2.2.2.2⟩

variable (p : Profile)

/-- The average of `f` at the translates `x + t • v`, weighted by the density `p`. -/
@[expose] public noncomputable def average (t : ℝ) (f : X → ℝ) (x : X) : ℝ :=
  ∫ v, p.density v * f (x + t • v)

private theorem average_eq_convolution (ht : 0 < t) (f : X → ℝ) :
    p.average t f = f ⋆ inward_kernel p.density t := by
  funext z
  let G := fun y => f (z - y) * p.density (-(t⁻¹ • y))
  have hs := Measure.integral_comp_smul_of_nonneg volume G t (hR := ht.le)
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at hs
  rw [convolution_lsmul_swap]
  simp only [inward_kernel, neg_smul, smul_eq_mul, mul_left_comm (f _), integral_const_mul]
  change p.average t f z = (t ^ 3)⁻¹ * ∫ y, G y
  rw [← hs, ← integral_neg_eq_self (fun y => G (t • y))]
  simp only [G, inv_smul_smul₀ ht.ne', neg_neg, smul_neg, sub_neg_eq_add, average]
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)

/-- At a positive scale, averaging the zero extension of a square-integrable function on a
bounded three-dimensional domain with `C³` boundary gives a smooth function of compact support. -/
public theorem smooth_average (ht : 0 < t) (hΩ : IsBoundedC3Domain Ω)
    (hu : MemLp u 2 (volume.restrict Ω)) :
    ContDiff ℝ ∞ (p.average t (Ω.indicator u)) ∧
      HasCompactSupport (p.average t (Ω.indicator u)) := by
  have hl := ((memLp_indicator_iff_restrict hΩ.2.2.1.measurableSet.nullMeasurableSet).mpr
    hu).locallyIntegrable (by norm_num)
  have hc : HasCompactSupport (Ω.indicator u) :=
    HasCompactSupport.intro hΩ.2.1.isCompact_closure fun _ h =>
      indicator_of_notMem (fun hx => h (subset_closure hx)) _
  obtain ⟨hs, hk, -⟩ := inward_kernel_properties p.smooth p.compact p.nonneg p.mass ht
  rw [p.average_eq_convolution ht]
  exact ⟨hk.contDiff_convolution_right _ hl hs, hc.convolution _ hk⟩

/-- When all directions in the profile ball point into `Ω` at positive scale `t`, the average
at `x` is the integral over `Ω` against the translated inward kernel. -/
public theorem average_eq_setIntegral (ht : 0 < t)
    (hin : ∀ v ∈ ball p.center p.radius, x + t • v ∈ Ω) (u : X → ℝ) :
    p.average t u x = ∫ y in Ω, u y * inward_kernel p.density t (x - y) := by
  rw [p.average_eq_convolution ht, convolution_lsmul]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)
    (f := fun y => u y * inward_kernel p.density t (x - y)) ?_).symm
  intro y hy
  exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport
    (f := fun z => inward_kernel p.density t (x - z)) (x := y)
    fun h => hy (inward_kernel_supported ht hin p.supported h))

private theorem tendsto_restrict (ho : IsOpen Ω) (hg : MemLp g 2 (volume.restrict Ω))
    {U : Set X} (hU : MeasurableSet U) (hsub : U ⊆ Ω) {f : ℝ → X → ℝ}
    (he : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ z ∈ U,
      f t z = (Ω.indicator g ⋆ inward_kernel p.density t) z) :
    Tendsto (fun t => eLpNorm (f t - g) 2 (volume.restrict U)) (𝓝[>] 0) (𝓝 0) := by
  have hm := (memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).mpr hg
  have h := smooth_tendsto (by norm_num) (by simp) hm p.smooth p.compact p.nonneg p.mass p.supported
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with t ht ht'
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (eLpNorm_mono_measure _ Measure.restrict_le_self)
  filter_upwards [ae_restrict_mem hU] with z hz
  rw [Pi.sub_apply, Pi.sub_apply, he t ⟨ht, ht'.le⟩ z hz, indicator_of_mem (hsub hz)]

/-- On any measurable patch where the scaled profile ball stays in an open set for all scales in
`(0, 1]`, averaging the zero extension of a square-integrable function recovers each specified
square-integrable first weak derivative in `L²` on the patch as the scale tends to zero. -/
public theorem partial_average_tendsto (ho : IsOpen Ω) (hu : MemLp u 2 (volume.restrict Ω))
    (hg : MemLp g 2 (volume.restrict Ω)) (hw : IsWeakDerivOn Ω (Pi.single i 1) u g)
    {U : Set X} (hU : MeasurableSet U) (hsub : U ⊆ Ω)
    (hin : ∀ z ∈ U, ∀ v ∈ ball p.center p.radius, ∀ t ∈ Ioc (0 : ℝ) 1, z + t • v ∈ Ω) :
    Tendsto (fun t => eLpNorm (partialDeriv i (p.average t (Ω.indicator u)) - g) 2
      (volume.restrict U)) (𝓝[>] 0) (𝓝 0) := by
  refine p.tendsto_restrict ho hg hU hsub ?_
  intro t ht z hz
  obtain ⟨hs, hc, -⟩ := inward_kernel_properties p.smooth p.compact p.nonneg p.mass ht.1
  rw [p.average_eq_convolution ht.1, ← mixedDeriv_single]
  exact smooth_weak_mollification ho (by norm_num) hu hw hs hc z
    (inward_kernel_supported ht.1 (fun v hv => hin z hz v hv t ht) p.supported)

end Profile

/-! ### Gluing the local averages -/

open scoped Manifold

private theorem inward_partition (hΩ : IsBoundedC3Domain Ω) :
    ∃ (n : ℕ) (U : Fin n → Set X) (b : Fin n → X → ℝ) (p : Fin n → Profile),
      (∀ z ∈ closure Ω, ∑ j, b j z = 1) ∧
      ∀ j, IsOpen (U j) ∧ ContDiff ℝ ∞ (b j) ∧ HasCompactSupport (b j) ∧
        tsupport (b j) ⊆ U j ∧ ∀ z ∈ U j ∩ closure Ω, ∀ v ∈ ball (p j).center (p j).radius,
          ∀ t ∈ Ioc (0 : ℝ) 1, z + t • v ∈ Ω := by
  classical
  obtain ⟨s, r, hr, hcov, hin⟩ := exists_inward_cover hΩ
  let e := (Fintype.equivFin s).symm
  let U := fun j => ball (e j).val.val (2 * r (e j).val)
  have cover : closure Ω ⊆ ⋃ j, U j := by
    intro z hz
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hcov hz)
    obtain ⟨hk, hz'⟩ := mem_iUnion.mp hk
    obtain ⟨j, hj⟩ := e.surjective ⟨k, hk⟩
    refine mem_iUnion.mpr ⟨j, ?_⟩
    dsimp only [U]
    rw [hj]
    exact ball_subset_ball (by simpa only [two_mul] using le_add_of_nonneg_left (hr k).le) hz'
  obtain ⟨b, hb⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, X) isClosed_closure U
    (fun _ => isOpen_ball) cover
  choose a δ hδ h using fun j => hin (e j).val (e j).property
  let p := fun j => Profile.inBall (a j) (hδ j)
  refine ⟨_, U, fun j => b j, p, fun z hz => ?_, fun j => ⟨isOpen_ball,
    contMDiff_iff_contDiff.mp (b j).contMDiff, ?_, hb j, ?_⟩⟩
  · simpa only [finsum_eq_sum_of_fintype] using b.sum_eq_one hz
  · exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
      ((subset_tsupport _).trans ((hb j).trans ball_subset_closedBall))
  · exact fun z hz v hv => h j z ⟨hz.2, hz.1⟩ v hv

private theorem cutoff_error {b : X → ℝ} {U : Set X} (hU : MeasurableSet U)
    (hb : Continuous b) (hc : HasCompactSupport b) (hs : tsupport b ⊆ U) {f : ℝ → X → ℝ}
    (h : Tendsto (fun t => eLpNorm (f t) 2 (volume.restrict (U ∩ Ω))) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t => eLpNorm (b * f t) 2 (volume.restrict Ω)) (𝓝[>] 0) (𝓝 0) := by
  have htop : MemLp b ⊤ (volume.restrict Ω) := hb.memLp_of_hasCompactSupport hc
  have ht := ENNReal.Tendsto.const_mul h (.inr htop.ne)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le) ?_
  intro t
  have e : b * f t = b • U.indicator (f t) := by
    ext z
    by_cases hz : z ∈ U
    · simp [hz]
    · have hbz := image_eq_zero_of_notMem_tsupport (fun h => hz (hs h))
      simp [hbz]
  dsimp only
  rw [e, ← Measure.restrict_restrict hU, ← eLpNorm_indicator_eq_eLpNorm_restrict
    hU.nullMeasurableSet]
  exact eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm_of_pos 2 (by norm_num)

private theorem sum_error {n : ℕ} {f : Fin n → ℝ → X → ℝ} {g : ℝ → X → ℝ}
    (ho : IsOpen Ω) (he : ∀ t > 0, ∀ z ∈ Ω, g t z = ∑ j, f j t z)
    (h : ∀ j, Tendsto (fun t => eLpNorm (f j t) 2 (volume.restrict Ω)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t => eLpNorm (g t) 2 (volume.restrict Ω)) (𝓝[>] 0) (𝓝 0) := by
  have ht := tendsto_finsetSum Finset.univ (fun j _ => h j)
  rw [Finset.sum_const_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_))
    (eLpNorm_sum_le (f := fun j => f j t) (by norm_num))
  filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
  rw [Finset.sum_apply, he t ht z hz]

private theorem partial_glue_error {n : ℕ} {b a : Fin n → X → ℝ}
    (hb : ∀ j, ContDiff ℝ ∞ (b j)) (ha : ∀ j, ContDiff ℝ ∞ (a j))
    (he : ∀ᶠ z in 𝓝 x, ∑ j, b j z = 1) (i : Fin 3) (c d : ℝ) :
    partialDeriv i (∑ j, b j * a j) x - d =
      ∑ j, (b j x * (partialDeriv i (a j) x - d) + partialDeriv i (b j) x * (a j x - c)) := by
  have db (j) := (hb j).differentiable (by simp) x
  have da (j) := (ha j).differentiable (by simp) x
  have he' : (fun z => ∑ j, b j z) =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := he
  have hz : ∑ j, partialDeriv i (b j) x = 0 := by
    have h := he'.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_fun_sum (fun j _ => db j), fderiv_const_apply] at h
    rw [show (∑ j, partialDeriv i (b j) x) =
      (∑ j, fderiv ℝ (b j) x) (EuclideanSpace.single i (1 : ℝ)) from
        (sum_apply ..).symm, h]
    rfl
  have ha' (j) : partialDeriv i (b j * a j) x =
      b j x * partialDeriv i (a j) x + partialDeriv i (b j) x * a j x := by
    simp [partialDeriv, fderiv_mul (db j) (da j), mul_comm]
  have hs : partialDeriv i (∑ j, b j * a j) x = ∑ j, partialDeriv i (b j * a j) x := by
    rw [partialDeriv, fderiv_sum (fun j _ => (db j).mul (da j)), sum_apply]
    rfl
  simp only [hs, ha', mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    hz, zero_mul, sub_zero, he'.eq_of_nhds, one_mul]
  abel

/-- On a bounded three-dimensional domain with `C³` boundary, one sequence of smoothing
operators preserves joint measurability for time-dependent inputs. For every function with
an `H¹` witness, the outputs are smooth compactly supported functions on the ambient space
that converge in `L²` on the domain to the input, with the three first partial derivatives
converging in `L²` on the domain to the given witnesses. -/
public theorem smooth_approximation (hΩ : IsBoundedC3Domain Ω) :
    ∃ S : ℕ → (X → ℝ) → X → ℝ,
      (∀ k (w : ℝ → X → ℝ), Measurable (Function.uncurry w) →
        Measurable (Function.uncurry fun t => S k (w t))) ∧
      ∀ (u : X → ℝ) (D : (Fin 3 → ℕ) → X → ℝ), IsSobolevWitness 1 2 Ω u D →
        (∀ j, ContDiff ℝ ∞ (S j u) ∧ HasCompactSupport (S j u)) ∧
        Tendsto (fun j => eLpNorm (S j u - u) 2 (volume.restrict Ω)) atTop (𝓝 0) ∧
        ∀ i : Fin 3, Tendsto (fun j => eLpNorm (partialDeriv i (S j u) - D (Pi.single i 1)) 2
          (volume.restrict Ω)) atTop (𝓝 0) := by
  obtain ⟨n, U, b, p, hsum, hp⟩ := inward_partition hΩ
  have ho := hΩ.2.2.1
  have hb (j) := (hp j).2.1
  have hc (j) := (hp j).2.2.1
  have hs (j) := (hp j).2.2.2.1
  obtain ⟨s, -, hspos, hs0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  refine ⟨fun k u => ∑ j, b j * (p j).average (s k) (Ω.indicator u), ?_, fun u D hu => ?_⟩
  · intro k w hw
    change Measurable fun z : ℝ × X => (∑ j, b j * (p j).average (s k) (Ω.indicator (w z.1))) z.2
    simp only [Finset.sum_apply, Pi.mul_apply]
    apply Finset.measurable_sum
    intro j _
    apply Measurable.mul ((hb j).continuous.measurable.comp measurable_snd)
    let F := fun z : (ℝ × X) × X => z.1.2 + s k • z.2
    have hF : Measurable F := by unfold F; fun_prop
    have hG : Measurable fun z : (ℝ × X) × X => Ω.indicator (w z.1.1) (F z) := by
      convert (hw.comp (measurable_fst.fst.prodMk hF)).indicator (ho.measurableSet.preimage hF)
        using 1
      funext z
      by_cases h : F z ∈ Ω <;> simp [h]
    have hI := (((p j).smooth.continuous.measurable.comp measurable_snd).mul hG)
    exact (hI.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  let a := fun j t => (p j).average t (Ω.indicator u)
  have ha (j) {t : ℝ} (ht : 0 < t) : ContDiff ℝ ∞ (a j t) :=
    ((p j).smooth_average ht hΩ hu.1).1
  let ψ := fun t => ∑ j, b j * a j t
  have hv (j) : Tendsto (fun t => eLpNorm (a j t - u) 2 (volume.restrict (U j ∩ Ω)))
      (𝓝[>] 0) (𝓝 0) := by
    refine (p j).tendsto_restrict ho hu.1 ((hp j).1.measurableSet.inter ho.measurableSet)
      inter_subset_right ?_
    exact fun _ ht _ _ => congrFun ((p j).average_eq_convolution ht.1 _) _
  have ht : Tendsto s atTop (𝓝[>] 0) := tendsto_inf.mpr
    ⟨hs0, tendsto_principal.mpr (Eventually.of_forall hspos)⟩
  refine ⟨fun k => ⟨?_, ?_⟩,
    Tendsto.comp (f := s) (g := fun t => eLpNorm (ψ t - u) 2 (volume.restrict Ω)) ?_ ht,
    fun i => Tendsto.comp (f := s) (g := fun t => eLpNorm
      (partialDeriv i (ψ t) - D (Pi.single i 1)) 2 (volume.restrict Ω)) ?_ ht⟩
  · change ContDiff ℝ ∞ (ψ (s k))
    rw [show ψ (s k) = fun z => ∑ j, b j z * a j (s k) z by ext; simp [ψ]]
    exact ContDiff.sum fun j _ => (hb j).mul (ha j (hspos k))
  · apply HasCompactSupport.intro (isCompact_iUnion fun j => (hc j).isCompact)
    intro z hz
    simp only [Finset.sum_apply, Pi.mul_apply]
    exact Finset.sum_eq_zero fun j _ => mul_eq_zero_of_left
      (image_eq_zero_of_notMem_tsupport (fun h => hz (mem_iUnion.mpr ⟨j, h⟩))) _
  · refine sum_error (f := fun j t => b j * (a j t - u)) ho ?_
      (fun j => cutoff_error (hp j).1.measurableSet (hb j).continuous (hc j) (hs j) (hv j))
    intro t _ z hz
    simp only [ψ, Finset.sum_apply, Pi.mul_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hsum z (subset_closure hz), one_mul]
  · let d := D (Pi.single i 1)
    refine sum_error (f := fun j t => b j * (partialDeriv i (a j t) - d) +
      partialDeriv i (b j) * (a j t - u)) ho ?_ ?_
    · intro t ht z hz
      exact partial_glue_error hb (fun j => ha j ht)
        (by filter_upwards [ho.mem_nhds hz] with y hy using hsum y (subset_closure hy))
        i (u z) (d z)
    intro j
    have hD := hu.2 (Pi.single i 1) (by simp)
    have h₁ := cutoff_error (hp j).1.measurableSet (hb j).continuous (hc j) (hs j)
      ((p j).partial_average_tendsto ho hu.1 hD.1 hD.2
        ((hp j).1.measurableSet.inter ho.measurableSet) inter_subset_right
        (fun z hz => (hp j).2.2.2.2 z ⟨hz.1, subset_closure hz.2⟩))
    have h₂ := cutoff_error (b := partialDeriv i (b j)) (hp j).1.measurableSet
      (((hb j).continuous_fderiv (by simp)).clm_apply continuous_const)
      ((hc j).fderiv_apply ℝ _) ((tsupport_fderiv_apply_subset ℝ _).trans (hs j)) (hv j)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using h₁.add h₂) (fun _ => zero_le) ?_
    exact fun _ => eLpNorm_add_le (by norm_num)

/-! ### Derivative witnesses of the first partials -/

variable {D : (Fin 3 → ℕ) → X → ℝ} {m : Fin 3 → ℕ}

private theorem iterated_test {φ : X → ℝ} (h : IsTestFunctionOn Ω φ) (j : Fin 3) (k : ℕ) :
    IsTestFunctionOn Ω ((partialDeriv j)^[k] φ) := by
  have hm : MapsTo (partialDeriv j) {f | IsTestFunctionOn Ω f} {f | IsTestFunctionOn Ω f} :=
    fun _ hf => CahnHilliardDarcySolute.isTestFunctionOn_partialDeriv hf j
  exact hm.iterate k h

private theorem commute_iterate {φ : X → ℝ} (h : IsTestFunctionOn Ω φ) (i j : Fin 3) (k : ℕ) :
    (partialDeriv j)^[k] (partialDeriv i φ) = partialDeriv i ((partialDeriv j)^[k] φ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' _ k φ, ih]
    have hs := (iterated_test h j k).1
    generalize (partialDeriv j)^[k] φ = f at hs ⊢
    ext z
    have hd := (hs.fderiv_right (m := 1) (by simp)).differentiable_one z
    unfold partialDeriv
    rw [fderiv_clm_apply hd (differentiableAt_const _),
      fderiv_clm_apply hd (differentiableAt_const _)]
    simpa using (hs.contDiffAt.isSymmSndFDerivAt (by simp)).eq
      (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))

private theorem mixed_test_succ {φ : X → ℝ} (h : IsTestFunctionOn Ω φ) (i : Fin 3)
    (m : Fin 3 → ℕ) : IsTestFunctionOn Ω (mixedDeriv m φ) ∧
      mixedDeriv (m + Pi.single i 1) φ = partialDeriv i (mixedDeriv m φ) := by
  have h₂ := iterated_test h 2 (m 2)
  have h₁ := iterated_test h₂ 1 (m 1)
  simp only [mixedDeriv, show List.finRange 3 = [0, 1, 2] by decide, List.foldr_cons,
    List.foldr_nil]
  refine ⟨iterated_test h₁ 0 (m 0), ?_⟩
  fin_cases i <;> simp [Function.iterate_succ_apply', commute_iterate h₂, commute_iterate h₁]

/-- For an `H^(k+1)` witness on an arbitrary set in three dimensions, the derivatives with
one extra differentiation in direction `i` form an `H^k` witness of the `i`th weak partial. -/
public theorem partial_witness {k : ℕ} (h : IsSobolevWitness (k + 1) 2 Ω u D) (i : Fin 3) :
    IsSobolevWitness k 2 Ω (D (Pi.single i 1)) (fun m => D (m + Pi.single i 1)) := by
  have h₁ := h.2 (Pi.single i 1) (by simp)
  refine ⟨h₁.1, fun m hm => ?_⟩
  have hs : ∑ j, (m + (Pi.single i 1 : Fin 3 → ℕ)) j = (∑ j, m j) + 1 := by
    simp [Finset.sum_add_distrib]
  have h₂ := h.2 (m + Pi.single i 1) (hs.le.trans (Nat.add_le_add_right hm _))
  refine ⟨h₂.1, h₁.2.2.1, h₂.2.2.1, fun φ hφ => ?_⟩
  obtain ⟨ht, he⟩ := mixed_test_succ hφ i m
  have heq := h₂.2.2.2 φ hφ
  rw [he, ← mixedDeriv_single, h₁.2.2.2 _ ht, hs, pow_succ] at heq
  simpa [mul_assoc, mul_neg] using heq

/-- Two square-integrable functions on an open set in three dimensions agree almost everywhere
if their integrals against every compactly supported smooth test on that set coincide. -/
public theorem ae_eq_of_test (ho : IsOpen Ω) (hu : MemLp u 2 (volume.restrict Ω))
    (hg : MemLp g 2 (volume.restrict Ω))
    (h : ∀ φ, IsTestFunctionOn Ω φ → (∫ x in Ω, u x * φ x) = ∫ x in Ω, g x * φ x) :
    u =ᵐ[volume.restrict Ω] g := by
  have hl := locallyIntegrableOn_of_locallyIntegrable_restrict
    ((hu.sub hg).locallyIntegrable (by norm_num))
  have hz : ∀ᵐ x ∂volume, x ∈ Ω → (u - g) x = 0 := by
    apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero hl
    intro φ hφ hc hs
    have hm : MemLp φ 2 (volume.restrict Ω) := hφ.continuous.memLp_of_hasCompactSupport hc
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) (fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hs h)), zero_smul])]
    simp only [smul_eq_mul, mul_comm (φ _), Pi.sub_apply, sub_mul]
    rw [integral_sub (f := fun x => u x * φ x) (g := fun x => g x * φ x)
      (hu.integrable_mul hm) (hg.integrable_mul hm), h φ ⟨hφ, hc, hs⟩, sub_self]
  filter_upwards [(ae_restrict_iff' ho.measurableSet).mpr hz] with z hz
  exact sub_eq_zero.mp hz

/-- The order-zero witness of an `H^k` function on an open set in three dimensions equals
that function almost everywhere on the set. -/
public theorem witness_zero (ho : IsOpen Ω) {k : ℕ} (h : IsSobolevWitness k 2 Ω u D) :
    D 0 =ᵐ[volume.restrict Ω] u := by
  have h₀ := h.2 0 (by simp)
  apply ae_eq_of_test ho h₀.1 h.1
  intro φ hφ
  simpa [mixedDeriv, show List.finRange 3 = [0, 1, 2] by decide] using (h₀.2.2.2 φ hφ).symm

/-! ### Square estimates on measures with quadratic ball growth

For a displacement of length proportional to `s`, reversing the order of integration costs
`1 / s`: three powers from the rescaled density and two gained from the ball measure.
Parametrizing the segment by `s = t * r²` cancels the singularity with the square of `2 * t * r`.
-/

namespace Profile

variable (p : Profile) {μ : Measure X} [IsFiniteMeasure μ] {R M B : ℝ}

private theorem kernel_mass (ht : 0 < t) (hR : tsupport p.density ⊆ ball 0 R)
    (hM : ∀ v, p.density v ≤ M) (hM₀ : 0 ≤ M)
    (hg : ∀ y, μ.real (ball y (t * R)) ≤ B * t ^ 2) (y : X) :
    (∫ x, inward_kernel p.density t (x - y) ∂μ) ≤ B * M / t := by
  let c := (t ^ 3)⁻¹ * M
  have hpos (x : X) : 0 ≤ inward_kernel p.density t (x - y) :=
    (inward_kernel_properties p.smooth p.compact p.nonneg p.mass ht).2.2.1 _
  calc
    _ ≤ ∫ x, (ball y (t * R)).indicator (fun _ => c) x ∂μ := by
      refine integral_mono_of_nonneg (Eventually.of_forall hpos)
        ((integrable_const c).indicator measurableSet_ball) (Eventually.of_forall fun x => ?_)
      by_cases h : x ∈ ball y (t * R)
      · rw [indicator_of_mem h]
        exact mul_le_mul_of_nonneg_left (hM _) (by positivity)
      rw [indicator_of_notMem h]
      have hv : -(t⁻¹ • (x - y)) ∉ tsupport p.density := by
        intro hv
        have h' := mem_ball_zero_iff.mp (hR hv)
        rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
          ← div_eq_inv_mul, div_lt_iff₀ ht, mul_comm R, ← dist_eq_norm] at h'
        exact h h'
      simp only [inward_kernel, neg_smul, image_eq_zero_of_notMem_tsupport hv, mul_zero, le_refl]
    _ = μ.real (ball y (t * R)) * c := integral_indicator_const _ measurableSet_ball
    _ ≤ (B * t ^ 2) * c := mul_le_mul_of_nonneg_right (hg y) (by unfold c; positivity)
    _ = _ := by unfold c; field_simp

private theorem shift_bound (ht : 0 < t)
    (hR : tsupport p.density ⊆ ball 0 R) (hM : ∀ v, p.density v ≤ M) (hM₀ : 0 ≤ M)
    (hg : ∀ y, μ.real (ball y (t * R)) ≤ B * t ^ 2)
    (hin : ∀ᵐ x ∂μ, ∀ v ∈ ball p.center p.radius, x + t • v ∈ Ω)
    {w : X → ℝ} (hw : IntegrableOn w Ω) (hn : ∀ y, 0 ≤ w y) :
    Integrable (p.average t w) μ ∧
      (∫ x, p.average t w x ∂μ) ≤ B * M / t * ∫ y in Ω, w y := by
  let F := fun x y => inward_kernel p.density t (x - y) * w y
  obtain ⟨hs, hc, -⟩ := inward_kernel_properties p.smooth p.compact p.nonneg p.mass ht
  obtain ⟨A, hA⟩ := (hc.isCompact_range hs.continuous).isBounded.exists_norm_le
  have hi : Integrable (Function.uncurry F) (μ.prod (volume.restrict Ω)) :=
    (hw.comp_snd μ).bdd_mul (hs.continuous.comp (continuous_fst.sub continuous_snd)
      |>.aestronglyMeasurable) (Eventually.of_forall fun _ => hA _ (mem_range_self _))
  have he : p.average t w =ᵐ[μ] (fun x => ∫ y in Ω, F x y) := by
    filter_upwards [hin] with x hx
    rw [p.average_eq_setIntegral ht hx]
    exact integral_congr_ae (Eventually.of_forall fun y => mul_comm (w y) _)
  refine ⟨hi.integral_prod_left.congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_integral_swap hi, ← integral_const_mul]
  refine integral_mono hi.integral_prod_right (hw.const_mul _) fun y => ?_
  dsimp only [Function.uncurry, F]
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (p.kernel_mass ht hR hM hM₀ hg y) (hn y)

private theorem average_square {f : X → ℝ} (hf : Continuous f) (x : X) (t c : ℝ) :
    (p.average t f x - c) ^ 2 ≤ p.average t (fun y => (f y - c) ^ 2) x := by
  let a := p.average t f x
  let g := fun v => f (x + t • v)
  have hg : Continuous g := by unfold g; fun_prop
  have hi (w : X → ℝ) (h : Continuous w) : Integrable (fun v => p.density v * w v) :=
    (p.smooth.continuous.mul h).integrable_of_hasCompactSupport p.compact.mul_right
  have hi₁ := (hi g hg).const_mul (2 * (a - c))
  have hi₂ := (p.smooth.continuous.integrable_of_hasCompactSupport p.compact
    (μ := volume)).const_mul (c ^ 2 - a ^ 2)
  have he : (a - c) ^ 2 = ∫ v, 2 * (a - c) * (p.density v * g v) +
      (c ^ 2 - a ^ 2) * p.density v := by
    rw [integral_add hi₁ hi₂, integral_const_mul, integral_const_mul, p.mass]
    change (a - c) ^ 2 = 2 * (a - c) * a + (c ^ 2 - a ^ 2) * 1
    ring
  rw [he]
  refine integral_mono (hi₁.add hi₂) (hi (fun v => (g v - c) ^ 2) (by fun_prop)) ?_
  intro v
  dsimp only [Pi.add_apply]
  nlinarith [mul_nonneg (p.nonneg v) (sq_nonneg (g v - a))]

private theorem average_square_bound (ht : 0 < t)
    (hR : tsupport p.density ⊆ ball 0 R) (hM : ∀ v, p.density v ≤ M) (hM₀ : 0 ≤ M)
    (hg : ∀ y, μ.real (ball y (t * R)) ≤ B * t ^ 2)
    (hin : ∀ᵐ x ∂μ, ∀ v ∈ ball p.center p.radius, x + t • v ∈ Ω)
    {f : X → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    (∫ x, (p.average t f x) ^ 2 ∂μ) ≤ B * M / t * ∫ y in Ω, f y ^ 2 := by
  have hm : MemLp f 2 (volume.restrict Ω) := hf.memLp_of_hasCompactSupport hc
  obtain ⟨hi, hb⟩ := p.shift_bound ht hR hM hM₀ hg hin hm.integrable_sq (fun _ => sq_nonneg _)
  refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hi ?_) hb
  exact Eventually.of_forall fun z => by simpa using p.average_square hf z t 0

variable {q : X → ℝ} {f : X → ℝ}

private theorem ray_error (hf : ContDiff ℝ ∞ f) (hq : Continuous q) (x v : X)
    (hgrad : ∀ y, (fderiv ℝ f y v) ^ 2 ≤ R ^ 2 * q y) (t : ℝ) :
    (f (x + t • v) - f x) ^ 2 ≤
      ∫ r in Ioc (0 : ℝ) 1, ((2 * t * r) ^ 2 * R ^ 2) * q (x + (t * r ^ 2) • v) := by
  let γ := fun r : ℝ => x + (t * r ^ 2) • v
  let g := fun r => (2 * t * r) * fderiv ℝ f (γ r) v
  have hg : Continuous g := by
    have h := hf.continuous_fderiv (by simp)
    unfold g γ
    fun_prop
  have hd (r : ℝ) : HasDerivAt (f ∘ γ) (g r) r := by
    have hγ : HasDerivAt γ ((2 * t * r) • v) r := by
      have hr : HasDerivAt (fun s : ℝ => t * s ^ 2) (2 * t * r) r := by
        convert ((hasDerivAt_id' r).pow 2).const_mul t using 1
        norm_num
        ring
      exact (hr.smul_const v).const_add x
    simpa only [g, map_smul, smul_eq_mul] using
      ((hf.differentiable (by simp) (γ r)).hasFDerivAt.comp_hasDerivAt r hγ)
  have he : (∫ r in Ioc (0 : ℝ) 1, g r) = f (x + t • v) - f x := by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) (hg.intervalIntegrable _ _)]
    simp [γ]
  have : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := by
    exact ⟨by simp [Real.volume_Ioc]⟩
  rw [← he]
  apply le_trans ((Even.convexOn_pow (𝕜 := ℝ) even_two).map_integral_le
    (by fun_prop) isClosed_univ (Eventually.of_forall fun _ => mem_univ _)
    hg.integrableOn_Ioc (hg.pow 2).integrableOn_Ioc)
  refine integral_mono (hg.pow 2).integrableOn_Ioc (Continuous.integrableOn_Ioc (by fun_prop)) ?_
  intro r
  dsimp only [g, γ, Function.comp_apply]
  rw [mul_pow, mul_assoc _ (R ^ 2)]
  exact mul_le_mul_of_nonneg_left (hgrad _) (sq_nonneg _)

private theorem ray_average (hf : ContDiff ℝ ∞ f) (hq : Continuous q) (hc : HasCompactSupport q)
    (hgrad : ∀ v ∈ tsupport p.density, ∀ y, (fderiv ℝ f y v) ^ 2 ≤ R ^ 2 * q y) (x : X) (t : ℝ) :
    (p.average t f x - f x) ^ 2 ≤
      ∫ r in Ioc (0 : ℝ) 1, ((2 * t * r) ^ 2 * R ^ 2) * p.average (t * r ^ 2) q x := by
  let k := fun r : ℝ => (2 * t * r) ^ 2 * R ^ 2
  let F := fun (v : X) (r : ℝ) => (p.density v * k r) * q (x + (t * r ^ 2) • v)
  obtain ⟨A, hA⟩ := (hc.isCompact_range hq).isBounded.exists_norm_le
  have hk : Continuous k := by unfold k; fun_prop
  have hi : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Ioc 0 1))) := by
    have h := (p.smooth.continuous.integrable_of_hasCompactSupport (μ := volume) p.compact)
    refine (h.mul_prod hk.integrableOn_Ioc).mul_bdd (c := A)
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    exact Eventually.of_forall fun _ => hA _ (mem_range_self _)
  apply (p.average_square hf.continuous x t (f x)).trans
  calc
    _ ≤ ∫ v, ∫ r in Ioc (0 : ℝ) 1, F v r := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun v =>
        mul_nonneg (p.nonneg v) (sq_nonneg _)) hi.integral_prod_left ?_
      refine Eventually.of_forall fun v => ?_
      change p.density v * (f (x + t • v) - f x) ^ 2 ≤ ∫ r in Ioc (0 : ℝ) 1, F v r
      simp only [F, mul_assoc, integral_const_mul]
      by_cases hv : v ∈ tsupport p.density
      · exact mul_le_mul_of_nonneg_left (ray_error hf hq x v (hgrad v hv) t) (p.nonneg v)
      · simp [image_eq_zero_of_notMem_tsupport hv]
    _ = _ := by
      rw [integral_integral_swap hi]
      apply integral_congr_ae
      refine Eventually.of_forall fun r => ?_
      change (∫ v, F v r) = k r * p.average (t * r ^ 2) q x
      simp only [F, mul_comm (p.density _) (k _), mul_assoc, integral_const_mul, average]

private theorem ray_integrable (μ : Measure X) [IsFiniteMeasure μ] (R t : ℝ)
    (hq : Continuous q) (hc : HasCompactSupport q) :
    Integrable (fun z : X × ℝ => ((2 * t * z.2) ^ 2 * R ^ 2) * p.average (t * z.2 ^ 2) q z.1)
      (μ.prod (volume.restrict (Ioc 0 1))) := by
  let k := fun r : ℝ => (2 * t * r) ^ 2 * R ^ 2
  have hk : Continuous k := by unfold k; fun_prop
  obtain ⟨A, hA⟩ := (hc.isCompact_range hq).isBounded.exists_norm_le
  have hm : StronglyMeasurable (fun z : X × ℝ => p.average (t * z.2 ^ 2) q z.1) := by
    have h : Continuous (fun z : (X × ℝ) × X =>
        p.density z.2 * q (z.1.1 + (t * z.1.2 ^ 2) • z.2)) := by
      have := p.smooth.continuous
      fun_prop
    exact h.stronglyMeasurable.integral_prod_right'
  refine (hk.integrableOn_Ioc.integrable.comp_snd μ).mul_bdd (c := A) hm.aestronglyMeasurable ?_
  refine Eventually.of_forall fun z => ?_
  apply (norm_integral_le_integral_norm _).trans
  have hi := p.smooth.continuous.integrable_of_hasCompactSupport (μ := volume) p.compact
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (hi.mul_const A) (Eventually.of_forall fun v => ?_)).trans_eq ?_
  · dsimp only
    rw [norm_mul, Real.norm_of_nonneg (p.nonneg v)]
    exact mul_le_mul_of_nonneg_left (hA _ (mem_range_self _)) (p.nonneg v)
  · rw [integral_mul_const, p.mass, one_mul]

private theorem integrated_error (ht : t ∈ Ioc (0 : ℝ) 1) (hR : tsupport p.density ⊆ ball 0 R)
    (hM : ∀ v, p.density v ≤ M) (hM₀ : 0 ≤ M)
    (hg : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ y, μ.real (ball y (s * R)) ≤ B * s ^ 2)
    (hin : ∀ᵐ x ∂μ, ∀ v ∈ ball p.center p.radius, ∀ s ∈ Ioc (0 : ℝ) 1, x + s • v ∈ Ω)
    (hf : ContDiff ℝ ∞ f) (hq : Continuous q) (hc : HasCompactSupport q) (hn : ∀ y, 0 ≤ q y)
    (hgrad : ∀ v ∈ tsupport p.density, ∀ y, (fderiv ℝ f y v) ^ 2 ≤ R ^ 2 * q y) :
    (∫ x, (p.average t f x - f x) ^ 2 ∂μ) ≤ 4 * t * R ^ 2 * B * M * ∫ y in Ω, q y := by
  let F := fun (x : X) (r : ℝ) => ((2 * t * r) ^ 2 * R ^ 2) * p.average (t * r ^ 2) q x
  have hi : Integrable (Function.uncurry F) (μ.prod (volume.restrict (Ioc 0 1))) :=
    p.ray_integrable μ R t hq hc
  apply le_trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    hi.integral_prod_left (Eventually.of_forall fun x => p.ray_average hf hq hc hgrad x t))
  change (∫ x, ∫ r in Ioc (0 : ℝ) 1, F x r ∂volume ∂μ) ≤ _
  rw [integral_integral_swap hi]
  let C := 4 * t * R ^ 2 * B * M * ∫ y in Ω, q y
  refine le_trans (integral_mono_ae hi.integral_prod_right (integrable_const C) ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hs : t * r ^ 2 ∈ Ioc (0 : ℝ) 1 := ⟨mul_pos ht.1 (pow_pos hr.1 _),
      (mul_le_of_le_one_left (sq_nonneg _) ht.2).trans (pow_le_one₀ hr.1.le hr.2)⟩
    have h := (p.shift_bound hs.1 hR hM hM₀ (hg _ hs)
      (hin.mono fun _ hx v hv => hx v hv _ hs)
      (hq.integrable_of_hasCompactSupport hc).integrableOn hn).2
    change (∫ x, ((2 * t * r) ^ 2 * R ^ 2) * p.average (t * r ^ 2) q x ∂μ) ≤ C
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
    have ht' := ht.1
    have hr' := hr.1
    unfold C
    field_simp
    ring
  · simp [Real.volume_real_Ioc, C]

private theorem energy_estimate (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    let Q := fun y => ∑ i, (partialDeriv i f y) ^ 2
    Continuous Q ∧ HasCompactSupport Q ∧
      ∀ v : X, ∀ y, (fderiv ℝ f y v) ^ 2 ≤ ‖v‖ ^ 2 * Q y := by
  refine ⟨continuous_finsetSum _ fun i _ => ?_, ?_, fun v y => ?_⟩
  · exact (((hf.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2)
  · apply HasCompactSupport.intro hc.isCompact
    intro y hy
    simp [partialDeriv, fderiv_of_notMem_tsupport ℝ hy]
  · have hv : ∑ i, v i • EuclideanSpace.single i (1 : ℝ) = v := by
      simpa using (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.sum_repr v
    have he : fderiv ℝ f y v = ∑ i, v i * partialDeriv i f y := by
      conv_lhs => rw [← hv, map_sum]
      simp [map_smul, partialDeriv]
    rw [he, EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- Let `μ` be a finite measure in three dimensions satisfying `μ(B(y,r)) ≤ B r²` for a
nonnegative constant `B`, all centers and all positive radii. Assume that for `μ`-almost
every point the displacements by directions in the profile ball at every scale in `(0,1]` lie
in `Ω`. For each smooth compactly
supported function, the squared `L²(μ)` error of averaging at a scale `t ∈ (0,1]` is at most
`C t` times the squared gradient integral on `Ω`. The squared `L²(μ)` norm of the average is
at most `C / t` times the squared function integral on `Ω`. The constant is uniform in the
function and scale. -/
public theorem patch_estimates (hB : 0 ≤ B) (hg : ∀ y, ∀ r > 0, μ.real (ball y r) ≤ B * r ^ 2)
    (hin : ∀ᵐ x ∂μ, ∀ v ∈ ball p.center p.radius, ∀ s ∈ Ioc (0 : ℝ) 1, x + s • v ∈ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ f : X → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ x, (p.average t f x - f x) ^ 2 ∂μ) ≤
        C * t * (∫ y in Ω, ∑ i, (partialDeriv i f y) ^ 2) ∧
      (∫ x, (p.average t f x) ^ 2 ∂μ) ≤ C / t * ∫ y in Ω, f y ^ 2 := by
  obtain ⟨R, hR, hs⟩ := p.compact.isCompact.isBounded.subset_ball_lt 0 0
  obtain ⟨M, hm⟩ := p.smooth.continuous.bddAbove_range_of_hasCompactSupport p.compact
  have hM (v) : p.density v ≤ M := hm (mem_range_self _)
  have hM₀ := (p.nonneg 0).trans (hM 0)
  let L := B * R ^ 2
  have hL : 0 ≤ L := by unfold L; positivity
  have hg' (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) (y : X) :
      μ.real (ball y (s * R)) ≤ L * s ^ 2 := by
    exact (hg y _ (mul_pos hs.1 hR)).trans_eq (by unfold L; ring)
  refine ⟨max (4 * R ^ 2 * L * M) (L * M), by positivity, fun t ht f hf hc => ?_⟩
  obtain ⟨hq, hqc, hd⟩ := energy_estimate hf hc
  have hn (y : X) : 0 ≤ ∑ i, (partialDeriv i f y) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · have h := p.integrated_error ht hs hM hM₀ hg' hin hf hq hqc hn fun v hv y =>
      (hd v y).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp (hs hv)).le _) (hn y))
    rw [show 4 * t * R ^ 2 * L * M = 4 * R ^ 2 * L * M * t by ring] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.1.le) (integral_nonneg hn))
  · exact (p.average_square_bound ht.1 hs hM hM₀ (hg' t ht)
      (hin.mono fun _ hx v hv => hx v hv t ht) hf.continuous hc).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right _ _) ht.1.le)
        (integral_nonneg fun _ => sq_nonneg _))

end Profile

end Domains.Biology.CancerGenomics.DarcyPermeabilityLimit
