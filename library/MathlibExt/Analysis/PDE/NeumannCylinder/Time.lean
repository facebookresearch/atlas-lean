/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.NeumannCylinder.Neumann
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import MathlibExt.Probability.Distributions.GaussianL2Limit

/-!
# Slices and energy identities on the tissue cylinder

Separated tests give simultaneous identities on almost every slice. The time traces are encoded
by one-dimensional primitives, so the time chain rule can be applied before integrating in space.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open MathlibExt.Analysis.PDE.NeumannCylinder
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (partialDeriv)

namespace MathlibExt.Analysis.PDE.NeumannCylinder
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "SpaceTime" => EuclideanSpace ℝ (Fin 3) × ℝ
noncomputable section

variable {Ω : Set Space} {s T : ℝ} {y g L : SpaceTime → ℝ} {D : Fin 3 → SpaceTime → ℝ}

private theorem ae_closed_family {X A ι : Type} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace A] {μ : Measure A} (v : A → X) (F : ι → X → ℝ)
    (hc : ∀ i, Continuous (F i)) (h : ∀ i, ∀ᵐ x ∂μ, F i (v x) = 0) :
    ∀ᵐ x ∂μ, ∀ i, F i (v x) = 0 := by
  let U (i : ι) := {x | F i x ≠ 0}
  have hu (i) : IsOpen (U i) := isOpen_ne_fun (hc i) continuous_const
  obtain ⟨s, hs, he⟩ := TopologicalSpace.isOpen_iUnion_countable U hu
  have : Countable s := hs.to_subtype
  filter_upwards [ae_all_iff.mpr (fun i : s => h i.1)] with x hx
  intro i
  by_contra hn
  have hu' : v x ∈ ⋃ j ∈ s, U j := he.symm ▸ mem_iUnion.mpr ⟨i, hn⟩
  obtain ⟨j, hj, hne⟩ := mem_iUnion₂.mp hu'
  exact hne (hx ⟨j, hj⟩)

private theorem ae_test_zero {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    {U : Set X} (ho : IsOpen U) {f : X → ℝ} (hf : Integrable f (μ.restrict U))
    (h : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x in U, f x * φ x ∂μ) = 0) : ∀ᵐ x ∂μ.restrict U, f x = 0 := by
  apply (ae_restrict_iff' ho.measurableSet).mpr
  apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero (IntegrableOn.locallyIntegrableOn hf)
  intro φ hc hp hs
  rw [← h φ hc hp hs, setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport φ from fun h => hx (hs h)), mul_zero])]
  simp only [smul_eq_mul, mul_comm]

private theorem slice_two {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {f : X × Y → ℝ}
    (hf : MemLp f 2 (μ.prod ν)) : ∀ᵐ b ∂ν, MemLp (fun a => f (a, b)) 2 μ := by
  filter_upwards [hf.aestronglyMeasurable.prodMk_right, hf.integrable_sq.prod_left_ae]
    with b hb hi
  exact (memLp_two_iff_integrable_sq hb).mpr hi

private theorem simultaneous {X Y ι κ : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SecondCountableTopology (Lp ℝ 2 μ)] [Fintype κ]
    (u : κ → X × Y → ℝ) (v : ι → κ → X → ℝ)
    (hu : ∀ᵐ b ∂ν, ∀ j, MemLp (fun a => u j (a, b)) 2 μ)
    (hv : ∀ i j, MemLp (v i j) 2 μ)
    (h : ∀ i, ∀ᵐ b ∂ν, (∑ j, ∫ a, u j (a, b) * v i j a ∂μ) = 0) :
    ∀ᵐ b ∂ν, ∀ i, (∑ j, ∫ a, u j (a, b) * v i j a ∂μ) = 0 := by
  classical
  let H := Lp ℝ 2 μ
  let V (b : Y) (j : κ) : H := if h : MemLp (fun a => u j (a, b)) 2 μ then
    h.toLp (fun a => u j (a, b)) else 0
  let F (i : ι) (z : κ → H) := ∑ j, ⟪z j, (hv i j).toLp (v i j)⟫
  have hc (i) : Continuous (F i) := by unfold F; fun_prop
  have he (b) (hb : ∀ j, MemLp (fun a => u j (a, b)) 2 μ) (i) :
      F i (V b) = ∑ j, ∫ a, u j (a, b) * v i j a ∂μ := by
    apply Finset.sum_congr rfl
    intro j _
    rw [L2.inner_def]
    apply integral_congr_ae
    have hV : V b j =ᵐ[μ] (fun a => u j (a, b)) := by
      simp only [V, dite_eq_left (hb j)]
      exact (hb j).coeFn_toLp
    filter_upwards [hV, (hv i j).coeFn_toLp] with x hx hx'
    simp only [RCLike.inner_apply', starRingEnd_apply, star_trivial, hx, hx']
  have hall (i) : ∀ᵐ b ∂ν, F i (V b) = 0 := by
    filter_upwards [hu, h i] with b hb hi
    exact (he b hb i).trans hi
  filter_upwards [hu, ae_closed_family V F hc hall] with b hb h0 i
  exact (he b hb i).symm.trans (h0 i)

private theorem separate {U : Set Space} {J : Set ℝ} {φ : Space → ℝ} {ψ : ℝ → ℝ}
    (hφ : IsTestFunctionOn U φ) (hc : ContDiff ℝ ∞ ψ) (hp : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ J) :
    let η := fun z : SpaceTime => φ z.1 * ψ z.2
    IsSpaceTimeTestFunction (U ×ˢ J) η ∧
    (∀ z, fderiv ℝ η z (0, 1) = φ z.1 * deriv ψ z.2) ∧
    ∀ i z, fderiv ℝ η z (EuclideanSpace.single i 1, 0) = partialDeriv i φ z.1 * ψ z.2 := by
  let η := fun z : SpaceTime => φ z.1 * ψ z.2
  have hsub : tsupport η ⊆ tsupport φ ×ˢ tsupport ψ := by
    refine closure_minimal ?_ ((isClosed_tsupport _).prod (isClosed_tsupport _))
    intro z hz
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul (show φ z.1 * ψ z.2 ≠ 0 from hz)),
      subset_tsupport _ (right_ne_zero_of_mul (show φ z.1 * ψ z.2 ≠ 0 from hz))⟩
  have hη : IsSpaceTimeTestFunction (U ×ˢ J) η :=
    ⟨(hφ.1.comp contDiff_fst).mul (hc.comp contDiff_snd),
      (hφ.2.1.isCompact.prod hp.isCompact).of_isClosed_subset (isClosed_tsupport _) hsub,
      hsub.trans (prod_mono hφ.2.2 hs)⟩
  have hd (z : SpaceTime) (v : SpaceTime) :
      fderiv ℝ η z v = φ z.1 * (deriv ψ z.2 * v.2) + ψ z.2 * fderiv ℝ φ z.1 v.1 := by
    have hf := (hφ.1.differentiable (by simp) z.1).hasFDerivAt.comp z hasFDerivAt_fst
    have hg := (hc.differentiable (by simp) z.2).hasDerivAt.comp_hasFDerivAt z
      (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
    change fderiv ℝ ((φ ∘ Prod.fst) * (ψ ∘ Prod.snd)) z v = _
    rw [(hf.mul hg).fderiv]
    rfl
  exact ⟨hη, fun z => by change fderiv ℝ η z _ = _; simp [hd],
    fun i z => by change fderiv ℝ η z _ = _; simp [hd, partialDeriv, mul_comm]⟩

private theorem slice_orthogonal {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [BorelSpace Y]
    {μ : Measure X} [SFinite μ] {ν : Measure Y} [SFinite ν] {U : Set Y} (ho : IsOpen U)
    {f : X × Y → ℝ} (hf : Integrable f (μ.prod (ν.restrict U)))
    (h : ∀ ψ : Y → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      (∫ z, f z * ψ z.2 ∂μ.prod (ν.restrict U)) = 0) :
    ∀ᵐ b ∂ν.restrict U, (∫ a, f (a, b) ∂μ) = 0 := by
  apply ae_test_zero ho hf.integral_prod_right
  intro ψ hc hp hs
  obtain ⟨C, hC⟩ := hp.exists_bound_of_continuous hc.continuous
  have hi : Integrable (fun z => f z * ψ z.2) (μ.prod (ν.restrict U)) :=
    hf.mul_bdd (hc.continuous.aestronglyMeasurable.comp_snd) (.of_forall fun _ => hC _)
  rw [← h ψ hc hp hs, integral_prod_symm _ hi]
  simp_rw [integral_mul_const]

private theorem weak_slices (hy : HasWeakSpatialPartials Ω T y D) (i : Fin 3) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), IsWeakPartialDerivOn Ω i (fun x => y (x, t))
      (fun x => D i (x, t)) := by
  let μ : Measure Space := volume.restrict Ω
  let ν : Measure ℝ := volume.restrict (Ioo 0 T)
  have hvol : μ.prod ν = volume.restrict (cylinder Ω T) := Measure.prod_restrict _ _
  have hy' : MemLp y 2 (μ.prod ν) := hvol.symm ▸ hy.1
  have hd' : MemLp (D i) 2 (μ.prod ν) := hvol.symm ▸ hy.2.1 i
  let I := {φ : Space → ℝ // IsTestFunctionOn Ω φ}
  let u : Fin 2 → SpaceTime → ℝ := ![y, D i]
  let v : I → Fin 2 → Space → ℝ := fun φ => ![partialDeriv i φ.val, φ.val]
  have hu : ∀ᵐ t ∂ν, ∀ j, MemLp (fun x => u j (x, t)) 2 μ := by
    filter_upwards [slice_two hy', slice_two hd'] with t ht ht' j
    fin_cases j
    · exact ht
    · exact ht'
  have hv (φ : I) (j) : MemLp (v φ j) 2 μ := by
    fin_cases j
    · exact ((φ.property.1.continuous_fderiv (by simp)).clm_apply continuous_const
        ).memLp_of_hasCompactSupport (φ.property.2.1.isCompact.of_isClosed_subset
          (isClosed_tsupport _) (tsupport_fderiv_apply_subset ℝ _))
    · exact φ.property.1.continuous.memLp_of_hasCompactSupport φ.property.2.1
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  have hsingle (φ : I) : ∀ᵐ t ∂ν, (∑ j, ∫ x, u j (x, t) * v φ j x ∂μ) = 0 := by
    let A := fun z : SpaceTime => y z * partialDeriv i φ.val z.1
    let B := fun z : SpaceTime => D i z * φ.val z.1
    have hA : Integrable A (μ.prod ν) := hy'.integrable_mul ((hv φ 0).comp_fst ν)
    have hB : Integrable B (μ.prod ν) := hd'.integrable_mul ((hv φ 1).comp_fst ν)
    have hz : ∀ᵐ t ∂ν, (∫ x, (A + B) (x, t) ∂μ) = 0 := by
      apply slice_orthogonal isOpen_Ioo (hA.add hB)
      intro ψ hc hp hs
      obtain ⟨hη, -, hspace⟩ := separate φ.property hc hp hs
      have he := hy.2.2 _ hη i
      obtain ⟨C, hC⟩ := hp.exists_bound_of_continuous hc.continuous
      have hψ : AEStronglyMeasurable (fun z : SpaceTime => ψ z.2) (μ.prod ν) :=
        hc.continuous.aestronglyMeasurable.comp_snd
      have hψ' : ∀ᵐ z ∂μ.prod ν, ‖ψ z.2‖ ≤ C := .of_forall fun z => hC _
      simp_rw [Pi.add_apply, add_mul]
      rw [integral_add (hA.mul_bdd hψ hψ') (hB.mul_bdd hψ hψ')]
      simp only [A, B, mul_assoc, hvol]
      simp_rw [hspace] at he
      exact add_eq_zero_iff_eq_neg.mpr he
    filter_upwards [hz, hA.prod_left_ae, hB.prod_left_ae] with t ht ha hb
    rw [Fin.sum_univ_two]
    simp only [Pi.add_apply] at ht
    rw [integral_add ha hb] at ht
    exact ht
  filter_upwards [simultaneous u v hu hv hsingle] with t ht φ hφ
  have hh := ht ⟨φ, hφ⟩
  rw [Fin.sum_univ_two] at hh
  exact add_eq_zero_iff_eq_neg.mp hh

/-- A field with weak spatial partials on the tissue cylinder has `H¹` spatial slices almost
 everywhere in time, with the specified partials. -/
public theorem spatial_slices (hy : HasWeakSpatialPartials Ω T y D) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), MemLp (fun x => y (x, t)) 2 (volume.restrict Ω) ∧
      ∀ i, MemLp (fun x => D i (x, t)) 2 (volume.restrict Ω) ∧
        IsWeakPartialDerivOn Ω i (fun x => y (x, t)) (fun x => D i (x, t)) := by
  have hs {f : SpaceTime → ℝ} (h : MemLp f 2 (volume.restrict (cylinder Ω T))) :
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), MemLp (fun x => f (x, t)) 2 (volume.restrict Ω) :=
    slice_two (by rw [Measure.prod_restrict]; exact h)
  exact (hs hy.1).and (ae_all_iff.mpr fun i => (hs (hy.2.1 i)).and (weak_slices hy i))

private theorem smooth_green (hL : MemLp L 2 (volume.restrict (cylinder Ω T)))
    (hD : ∀ i, MemLp (D i) 2 (volume.restrict (cylinder Ω T)))
    (hpair : ∀ φ : Space → ℝ, IsTestFunctionOn univ φ → ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ →
      HasCompactSupport ψ → tsupport ψ ⊆ Ioo 0 T →
      (∫ z in cylinder Ω T, L z * (φ z.1 * ψ z.2)) +
        (∑ i, ∫ z in cylinder Ω T, D i z * (partialDeriv i φ z.1 * ψ z.2)) = 0) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ φ : Space → ℝ, IsTestFunctionOn univ φ →
      (∫ x in Ω, L (x, t) * φ x) + (∑ i, ∫ x in Ω, D i (x, t) * partialDeriv i φ x) = 0 := by
  let μ : Measure Space := volume.restrict Ω
  let ν : Measure ℝ := volume.restrict (Ioo 0 T)
  have hvol : μ.prod ν = volume.restrict (cylinder Ω T) := Measure.prod_restrict _ _
  let I := {φ : Space → ℝ // IsTestFunctionOn univ φ}
  let u : Option (Fin 3) → SpaceTime → ℝ := fun j => j.elim L D
  let v : I → Option (Fin 3) → Space → ℝ :=
    fun φ j => j.elim φ.val (fun i => partialDeriv i φ.val)
  have hu' (j) : MemLp (u j) 2 (μ.prod ν) := by
    rw [hvol]
    cases j with
    | none => exact hL
    | some i => exact hD i
  have hu : ∀ᵐ t ∂ν, ∀ j, MemLp (fun x => u j (x, t)) 2 μ :=
    ae_all_iff.mpr fun j => slice_two (hu' j)
  have hv (φ : I) (j) : MemLp (v φ j) 2 μ := by
    cases j with
    | none => exact φ.property.1.continuous.memLp_of_hasCompactSupport φ.property.2.1
    | some i =>
      exact ((φ.property.1.continuous_fderiv (by simp)).clm_apply continuous_const
        ).memLp_of_hasCompactSupport (φ.property.2.1.isCompact.of_isClosed_subset
          (isClosed_tsupport _) (tsupport_fderiv_apply_subset ℝ _))
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  have hsingle (φ : I) : ∀ᵐ t ∂ν, (∑ j, ∫ x, u j (x, t) * v φ j x ∂μ) = 0 := by
    let F := fun j (z : SpaceTime) => u j z * v φ j z.1
    have hF j : Integrable (F j) (μ.prod ν) := (hu' j).integrable_mul ((hv φ j).comp_fst ν)
    have hz : ∀ᵐ t ∂ν, (∫ x, ∑ j, F j (x, t) ∂μ) = 0 := by
      apply slice_orthogonal isOpen_Ioo (integrable_finsetSum _ fun j _ => hF j)
      intro ψ hc hp hs
      have he := hpair φ.val φ.property ψ hc hp hs
      obtain ⟨C, hC⟩ := hp.exists_bound_of_continuous hc.continuous
      have hm : AEStronglyMeasurable (fun z : SpaceTime => ψ z.2) (μ.prod ν) :=
        hc.continuous.aestronglyMeasurable.comp_snd
      have hmul j : Integrable (fun z => F j z * ψ z.2) (μ.prod ν) :=
        (hF j).mul_bdd hm (.of_forall fun z => hC _)
      simp_rw [Fintype.sum_option, add_mul]
      rw [integral_add (hmul none) (by
        simp_rw [Finset.sum_mul]
        exact integrable_finsetSum _ fun i _ => hmul (some i))]
      simp_rw [Finset.sum_mul]
      rw [integral_finsetSum _ (fun i _ => hmul (some i))]
      simp only [F, u, v, Option.elim_none, Option.elim_some, mul_assoc, hvol]
      exact he
    filter_upwards [hz, ae_all_iff.mpr (fun j => (hF j).prod_left_ae)] with t ht hi
    rw [integral_finsetSum _ (fun j _ => hi j)] at ht
    exact ht
  filter_upwards [simultaneous u v hu hv hsingle] with t ht φ hφ
  have hh := ht ⟨φ, hφ⟩
  rw [Fintype.sum_option] at hh
  exact hh

private theorem green_slices (hΩ : IsSmoothBoundedDomain Ω)
    (hL₂ : MemLp L 2 (volume.restrict (cylinder Ω T)))
    (hD₂ : ∀ i, MemLp (D i) 2 (volume.restrict (cylinder Ω T)))
    (hpair : ∀ φ : Space → ℝ, IsTestFunctionOn univ φ → ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ →
      HasCompactSupport ψ → tsupport ψ ⊆ Ioo 0 T →
      (∫ z in cylinder Ω T, L z * (φ z.1 * ψ z.2)) +
        (∑ i, ∫ z in cylinder Ω T, D i z * (partialDeriv i φ z.1 * ψ z.2)) = 0) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ (v : Space → ℝ) (d : Fin 3 → Space → ℝ),
      MemLp v 2 (volume.restrict Ω) →
      (∀ i, MemLp (d i) 2 (volume.restrict Ω) ∧ IsWeakPartialDerivOn Ω i v (d i)) →
      (∫ x in Ω, L (x, t) * v x) + (∑ i, ∫ x in Ω, D i (x, t) * d i x) = 0 := by
  have hL : ∀ᵐ t ∂volume.restrict (Ioo 0 T), MemLp (fun x => L (x, t)) 2 (volume.restrict Ω) :=
    slice_two (by rw [Measure.prod_restrict]; exact hL₂)
  have hs : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ i, MemLp (fun x => D i (x, t)) 2
      (volume.restrict Ω) := ae_all_iff.mpr fun i =>
    slice_two (by rw [Measure.prod_restrict]; exact hD₂ i)
  filter_upwards [smooth_green hL₂ hD₂ hpair, hs, hL] with t ht hD hLt
  intro v d hv hd
  obtain ⟨u, hu, hu₀, hu'⟩ := spatial_density hΩ hv hd
  have hval := ProbabilityTheory.tendsto_integral_mul_of_tendsto_eLpNorm (fun _ => hLt)
    (fun n => (hu n).1.continuous.memLp_of_hasCompactSupport (hu n).2.1) hLt hv
    (by simp) hu₀
  have hgrad := tendsto_finsetSum Finset.univ fun i _ =>
    ProbabilityTheory.tendsto_integral_mul_of_tendsto_eLpNorm (fun _ => hD i)
      (fun n => (((hu n).1.continuous_fderiv (by simp)).clm_apply continuous_const
        ).memLp_of_hasCompactSupport ((hu n).2.1.isCompact.of_isClosed_subset
          (isClosed_tsupport _) (tsupport_fderiv_apply_subset ℝ _))) (hD i) (hd i).1
      (by simp) (hu' i)
  exact tendsto_nhds_unique (hval.add hgrad)
    (tendsto_const_nhds.congr' (.of_forall fun n => (ht (u n) (hu n)).symm))

/-- On a smooth bounded tissue domain the cylinder Neumann identity holds almost everywhere
in time against every square integrable spatial function with square integrable weak partials. -/
public theorem neumann_slices (hΩ : IsSmoothBoundedDomain Ω)
    (hy : HasNeumannLaplacian Ω T y D L) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ (v : Space → ℝ) (d : Fin 3 → Space → ℝ),
      MemLp v 2 (volume.restrict Ω) →
      (∀ i, MemLp (d i) 2 (volume.restrict Ω) ∧ IsWeakPartialDerivOn Ω i v (d i)) →
      (∫ x in Ω, L (x, t) * v x) + (∑ i, ∫ x in Ω, D i (x, t) * d i x) = 0 := by
  apply green_slices hΩ hy.2.1 hy.1.2.1
  intro φ hφ ψ hc hp hs
  obtain ⟨hη, -, hspace⟩ := separate hφ hc hp hs
  have he := hy.2.2 _ ⟨hη.1, hη.2.1, subset_univ _⟩
  have hi (i : Fin 3) : IntegrableOn
      (fun z => D i z * fderiv ℝ (fun z : SpaceTime => φ z.1 * ψ z.2) z
        (EuclideanSpace.single i 1, 0)) (cylinder Ω T) := by
    have hm : MemLp (fun z => fderiv ℝ (fun z : SpaceTime => φ z.1 * ψ z.2) z
        (EuclideanSpace.single i 1, 0)) 2 (volume.restrict (cylinder Ω T)) :=
      ((hη.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
          (hη.2.1.isCompact.of_isClosed_subset (isClosed_tsupport _)
            (tsupport_fderiv_apply_subset ℝ _))
    exact (hy.1.2.1 i).integrable_mul hm
  rw [integral_finsetSum _ (fun i _ => hi i)] at he
  simp_rw [hspace] at he
  exact add_eq_zero_iff_eq_neg.mpr he

/-- A square integrable spatial pairing over a smooth bounded tissue cylinder which vanishes
on all products of compactly supported smooth spatial tests and smooth tests supported inside
the time interval vanishes on every field with square integrable weak spatial partials. -/
public theorem separated_pairing (hΩ : IsSmoothBoundedDomain Ω)
    (hL : MemLp L 2 (volume.restrict (cylinder Ω T)))
    (hD : ∀ i, MemLp (D i) 2 (volume.restrict (cylinder Ω T)))
    (hpair : ∀ φ : Space → ℝ, IsTestFunctionOn univ φ → ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ →
      HasCompactSupport ψ → tsupport ψ ⊆ Ioo 0 T →
      (∫ z in cylinder Ω T, L z * (φ z.1 * ψ z.2)) +
        (∑ i, ∫ z in cylinder Ω T, D i z * (partialDeriv i φ z.1 * ψ z.2)) = 0)
    {d : Fin 3 → SpaceTime → ℝ} (hy : HasWeakSpatialPartials Ω T y d) :
    (∫ z in cylinder Ω T, L z * y z) + (∑ i, ∫ z in cylinder Ω T, D i z * d i z) = 0 := by
  have hh := green_slices hΩ hL hD hpair
  have h0 : Integrable (fun z => L z * y z) ((volume.restrict Ω).prod
      (volume.restrict (Ioo 0 T))) := by
    rw [Measure.prod_restrict]; exact hL.integrable_mul hy.1
  have hi (i) : Integrable (fun z => D i z * d i z) ((volume.restrict Ω).prod
      (volume.restrict (Ioo 0 T))) := by
    rw [Measure.prod_restrict]; exact (hD i).integrable_mul (hy.2.1 i)
  have he : volume.restrict (cylinder Ω T) =
      (volume.restrict Ω).prod (volume.restrict (Ioo 0 T)) := (Measure.prod_restrict _ _).symm
  rw [he, integral_prod_symm _ h0]
  simp_rw [integral_prod_symm _ (hi _)]
  rw [← integral_finsetSum _ (fun i _ => (hi i).integral_prod_right),
    ← integral_add h0.integral_prod_right (integrable_finsetSum _
      (fun i _ => (hi i).integral_prod_right))]
  refine (integral_congr_ae ?_).trans (integral_zero _ _)
  filter_upwards [hh, spatial_slices hy] with t ht hw
  exact ht _ _ hw.1 hw.2

private theorem time_slices (hΩ : Bornology.IsBounded Ω) {J : Set ℝ}
    (hy : MemLp y 2 (volume.restrict (cylinder Ω T)))
    (hg : MemLp g 2 (volume.restrict (cylinder Ω T)))
    (hw : ∀ ψ : SpaceTime → ℝ, IsSpaceTimeTestFunction (univ ×ˢ J) ψ →
      (∫ z in cylinder Ω T, y z * fderiv ℝ ψ z (0, 1)) + ∫ z in cylinder Ω T, g z * ψ z = 0) :
    ∀ᵐ x ∂volume.restrict Ω, ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ J →
      (∫ t in Ioo 0 T, y (x, t) * deriv η t) + ∫ t in Ioo 0 T, g (x, t) * η t = 0 := by
  let μ : Measure Space := volume.restrict Ω
  let ν : Measure ℝ := volume.restrict (Ioo 0 T)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  have hvol : μ.prod ν = volume.restrict (cylinder Ω T) := Measure.prod_restrict _ _
  have hy' : MemLp y 2 (μ.prod ν) := hvol.symm ▸ hy
  have hg' : MemLp g 2 (μ.prod ν) := hvol.symm ▸ hg
  let I := {η : ℝ → ℝ // ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ J}
  let u : Fin 2 → ℝ × Space → ℝ := ![y ∘ Prod.swap, g ∘ Prod.swap]
  let v : I → Fin 2 → ℝ → ℝ := fun η => ![deriv η.val, η.val]
  have hu : ∀ᵐ x ∂μ, ∀ j, MemLp (fun t => u j (t, x)) 2 ν := by
    filter_upwards [slice_two (hy'.comp_measurePreserving Measure.measurePreserving_swap),
      slice_two (hg'.comp_measurePreserving Measure.measurePreserving_swap)] with x hyx hgx j
    fin_cases j
    · exact hyx
    · exact hgx
  have hv (η : I) (j) : MemLp (v η j) 2 ν := by
    fin_cases j
    · exact (η.property.1.continuous_deriv (by simp)).memLp_of_hasCompactSupport
        η.property.2.1.deriv
    · exact η.property.1.continuous.memLp_of_hasCompactSupport η.property.2.1
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  have hsingle (η : I) : ∀ᵐ x ∂μ, (∑ j, ∫ t, u j (t, x) * v η j t ∂ν) = 0 := by
    let A := fun z : SpaceTime => y z * deriv η.val z.2
    let B := fun z : SpaceTime => g z * η.val z.2
    have hA : Integrable A (μ.prod ν) := hy'.integrable_mul ((hv η 0).comp_snd μ)
    have hB : Integrable B (μ.prod ν) := hg'.integrable_mul ((hv η 1).comp_snd μ)
    have hz : ∀ᵐ x ∂μ, (∫ t, (A + B) (x, t) ∂ν) = 0 := by
      have hswap : Integrable (fun z : ℝ × Space => (A + B) z.swap) (ν.prod (μ.restrict univ)) :=
        by rw [Measure.restrict_univ]; exact (hA.add hB).swap
      rw [← Measure.restrict_univ (μ := μ)]
      apply slice_orthogonal isOpen_univ hswap
      intro φ hc hp hs
      obtain ⟨hη, ht, -⟩ := separate (φ := φ) ⟨hc, hp, hs⟩ η.property.1 η.property.2.1
        η.property.2.2
      have he := hw _ hη
      obtain ⟨C, hC⟩ := hp.exists_bound_of_continuous hc.continuous
      have hm : AEStronglyMeasurable (fun z : SpaceTime => φ z.1) (μ.prod ν) :=
        hc.continuous.aestronglyMeasurable.comp_fst
      have hφ : ∀ᵐ z ∂μ.prod ν, ‖φ z.1‖ ≤ C := .of_forall fun _ => hC _
      rw [Measure.restrict_univ]
      refine (integral_prod_swap (μ := μ) (ν := ν)
        (fun z : SpaceTime => (A + B) z * φ z.1)).trans ?_
      simp_rw [Pi.add_apply, add_mul]
      rw [integral_add (hA.mul_bdd hm hφ) (hB.mul_bdd hm hφ)]
      simp_rw [ht] at he
      simpa only [A, B, hvol, mul_assoc, mul_left_comm, mul_comm] using he
    filter_upwards [hz, hA.prod_right_ae, hB.prod_right_ae] with x hx ha hb
    rw [Fin.sum_univ_two]
    simp only [Pi.add_apply] at hx
    rw [integral_add ha hb] at hx
    exact hx
  filter_upwards [simultaneous u v hu hv hsingle] with x hx η hc hp hs
  have he := hx ⟨η, hc, hp, hs⟩
  rw [Fin.sum_univ_two] at he
  exact he

private theorem primitive_test (hT : 0 < T) {b : ℝ} {J : Set ℝ}
    (hj : b = T ∧ J = Iio T ∨ b = 0 ∧ J = Ioi 0) {φ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ φ) (hp : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioo 0 T) :
    ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ J ∧
      η b = 0 ∧ ∀ t ∈ Ioo 0 T, deriv η t = φ t := by
  let B : ContDiffBump (0 : ℝ) := ⟨T, T + 1, hT, by linarith⟩
  let P := fun t => ∫ r in b..t, φ r
  have hd (t) : HasDerivAt P (φ t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.continuous.intervalIntegrable _ _)
      (hc.continuous.stronglyMeasurableAtFilter _ _) hc.continuous.continuousAt
  have hP : ContDiff ℝ ∞ P := by
    rw [contDiff_infty_iff_deriv]
    exact ⟨fun t => (hd t).differentiableAt, (show deriv P = φ from funext fun t =>
      (hd t).deriv).symm ▸ hc⟩
  refine ⟨fun t => B t * P t, B.contDiff.mul hP, B.hasCompactSupport.mul_right, ?_,
    by simp [P], ?_⟩
  · let K := insert (T / 2) (tsupport φ)
    have hK : IsCompact K := hp.isCompact.insert _
    have hn : K.Nonempty := ⟨_, mem_insert _ _⟩
    have hk : K ⊆ Ioo 0 T := insert_subset (show T / 2 ∈ Ioo 0 T from
      ⟨half_pos hT, half_lt_self hT⟩) hs
    have hz {t} (h : ∀ r ∈ uIcc b t, r ∉ K) : B t * P t = 0 := by
      have he : P t = ∫ _ in b..t, (0 : ℝ) := intervalIntegral.integral_congr
        fun r hr => image_eq_zero_of_notMem_tsupport (fun he => h r hr (mem_insert_of_mem _ he))
      simp [he]
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨r, hr, hm⟩ := hK.exists_isMaxOn hn continuousOn_id
      apply (closure_minimal _ isClosed_Iic).trans (Iic_subset_Iio.mpr (hk hr).2)
      intro t ht
      by_contra h
      have hrt : r < t := not_le.mp h
      apply ht
      apply hz
      intro z hz' hKz
      exact (lt_of_lt_of_le (lt_min (hk hr).2 hrt) hz'.1).not_ge (hm hKz)
    · obtain ⟨r, hr, hm⟩ := hK.exists_isMinOn hn continuousOn_id
      apply (closure_minimal _ isClosed_Ici).trans (Ici_subset_Ioi.mpr (hk hr).1)
      intro t ht
      by_contra h
      have htr : t < r := not_le.mp h
      apply ht
      apply hz
      intro z hz' hKz
      exact (lt_of_le_of_lt hz'.2 (max_lt (hk hr).1 htr)).not_ge (hm hKz)
  · intro t ht
    have he : (fun t => B t * P t) =ᶠ[𝓝 t] P := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with z hz
      rw [B.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg hz.1.le]
        exact hz.2.le), one_mul]
    exact he.deriv_eq.trans (hd t).deriv

/-- For a smooth compact spatial test `φ` and a smooth time test `ψ` compactly supported in
`(0,T)` with `T > 0`, the product of `φ` and the primitive of `ψ` from zero agrees on the
open time interval, together with its time and spatial partials, with a space-time test
supported strictly after zero. -/
public theorem primitive_product_test (hT : 0 < T) {φ : Space → ℝ} (hφ : IsTestFunctionOn univ φ)
    {ψ : ℝ → ℝ} (hc : ContDiff ℝ ∞ ψ) (hp : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ioo 0 T) :
    ∃ η : SpaceTime → ℝ, IsSpaceTimeTestFunction (univ ×ˢ Ioi 0) η ∧
      ∀ z : SpaceTime, z.2 ∈ Ioo 0 T → η z = (∫ t in Ioo 0 z.2, φ z.1 * ψ t) ∧
      fderiv ℝ η z (0, 1) = φ z.1 * ψ z.2 ∧ ∀ i,
        fderiv ℝ η z (EuclideanSpace.single i 1, 0) =
          ∫ t in Ioo 0 z.2, partialDeriv i φ z.1 * ψ t := by
  obtain ⟨f, hf, hfc, hfs, hf0, hd⟩ := primitive_test hT (.inr ⟨rfl, rfl⟩) hc hp hs
  obtain ⟨ht, ht', hx⟩ := separate hφ hf hfc hfs
  refine ⟨_, ht, ?_⟩
  intro z hz
  have hF : (∫ t in Ioo 0 z.2, ψ t) = f z.2 := by
    have h := (hf.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffOn
      (s := uIcc 0 z.2) |>.absolutelyContinuousOnInterval.integral_deriv_eq_sub
    rw [intervalIntegral.integral_of_le hz.1.le, ← restrict_Ioo_eq_restrict_Ioc, hf0,
      sub_zero] at h
    refine (setIntegral_congr_fun measurableSet_Ioo ?_).trans h
    intro t ht
    exact (hd t ⟨ht.1, ht.2.trans hz.2⟩).symm
  refine ⟨?_, (ht' z).trans (by rw [hd z.2 hz]), fun i => (hx i z).trans ?_⟩ <;>
    rw [integral_const_mul, hF]

private theorem primitive_unique (hT : 0 < T) {a b : ℝ} {J : Set ℝ}
    (hj : a = 0 ∧ b = T ∧ J = Iio T ∨ a = T ∧ b = 0 ∧ J = Ioi 0) {u f : ℝ → ℝ}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T))) (hf : MemLp f 2 (volume.restrict (Ioo 0 T)))
    (hw : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ J →
      (∫ t in Ioo 0 T, u t * deriv η t) + ∫ t in Ioo 0 T, f t * η t = 0) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), u t = ∫ r in a..t, f r := by
  let P := fun t => ∫ r in a..t, f r
  have ha : a ∈ uIcc 0 T := by rcases hj with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  have hfi : IntervalIntegrable f volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr (hf.integrable (by norm_num))
  have hP : AbsolutelyContinuousOnInterval P 0 T :=
    hfi.absolutelyContinuousOnInterval_intervalIntegral ha
  have hpc : ContinuousOn P (Icc 0 T) := by
    simpa only [uIcc_of_le hT.le] using hP.continuousOn
  have hi : IntegrableOn P (Ioo 0 T) :=
    (hpc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  suffices hz : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (u - P) t = 0 by
    exact hz.mono fun _ ht => sub_eq_zero.mp ht
  apply ae_test_zero isOpen_Ioo ((hu.integrable (by norm_num)).sub hi)
  intro φ hc hp hs
  obtain ⟨η, hc', hp', hs', hb, hder⟩ := primitive_test hT (b := b) (J := J)
    (hj.imp And.right And.right) hc hp hs
  have hw' := hw η hc' hp' hs'
  have hη : AbsolutelyContinuousOnInterval η 0 T :=
    (hc'.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffOn.absolutelyContinuousOnInterval
  have hprod := hP.integral_mul_deriv_eq_deriv_mul hη
  have hedge : P T * η T - P 0 * η 0 = 0 := by
    rcases hj with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> simp [P, hb]
  have hd : (∫ x in (0 : ℝ)..T, deriv P x * η x) = ∫ x in (0 : ℝ)..T, f x * η x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hfi.ae_hasDerivAt_integral] with x hx hmem
    rw [show deriv P x = f x from (hx (uIoc_subset_uIcc hmem) a ha).deriv]
  rw [hedge, hd, intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
    ← restrict_Ioo_eq_restrict_Ioc] at hprod
  have hψ : MemLp (deriv η) ⊤ (volume.restrict (Ioo 0 T)) :=
    (hc'.continuous_deriv (by simp)).memLp_of_hasCompactSupport hp'.deriv
  have h1 : IntegrableOn (fun t => u t * deriv η t) (Ioo 0 T) :=
    (hu.integrable (by norm_num)).mul_of_top_left hψ
  have h2 : IntegrableOn (fun t => P t * deriv η t) (Ioo 0 T) :=
    Integrable.mul_of_top_left hi hψ
  rw [setIntegral_congr_fun measurableSet_Ioo (show EqOn (fun t => (u - P) t * φ t)
    (fun t => u t * deriv η t - P t * deriv η t) (Ioo 0 T) from fun t ht => by
      simp only [Pi.sub_apply, hder t ht, sub_mul]), integral_sub h1 h2]
  linarith

private theorem trace_primitive (hΩ : Bornology.IsBounded Ω) (hT : 0 < T) {a b : ℝ} {J : Set ℝ}
    (hj : a = 0 ∧ b = T ∧ J = Iio T ∨ a = T ∧ b = 0 ∧ J = Ioi 0)
    (hy : MemLp y 2 (volume.restrict (cylinder Ω T)))
    (hg : MemLp g 2 (volume.restrict (cylinder Ω T)))
    (hw : ∀ ψ : SpaceTime → ℝ, IsSpaceTimeTestFunction (univ ×ˢ J) ψ →
      (∫ z in cylinder Ω T, y z * fderiv ℝ ψ z (0, 1)) + ∫ z in cylinder Ω T, g z * ψ z = 0) :
    ∀ᵐ x ∂volume.restrict Ω, ∀ᵐ t ∂volume.restrict (Ioo 0 T), y (x, t) = ∫ r in a..t, g (x, r) := by
  have hs {v : SpaceTime → ℝ} (hv : MemLp v 2 (volume.restrict (cylinder Ω T))) :
      ∀ᵐ x ∂volume.restrict Ω, MemLp (fun t => v (x, t)) 2 (volume.restrict (Ioo 0 T)) := by
    have h : MemLp v 2 ((volume.restrict Ω).prod (volume.restrict (Ioo 0 T))) := by
      rw [Measure.prod_restrict]; exact hv
    exact slice_two (h.comp_measurePreserving Measure.measurePreserving_swap)
  filter_upwards [hs hy, hs hg, time_slices hΩ hy hg hw] with x hv hf h
  exact primitive_unique hT hj hv hf h

/-- On a bounded tissue domain with `T > 0`, a field with weak time derivative `g` and zero
initial value is the primitive from zero, for almost every spatial point and almost every time. -/
public theorem initial_primitive (hΩ : Bornology.IsBounded Ω) (hT : 0 < T)
    (hy : HasWeakTimeDerivInitial Ω T y g 0) :
    ∀ᵐ x ∂volume.restrict Ω, ∀ᵐ t ∂volume.restrict (Ioo 0 T), y (x, t) = ∫ r in 0..t, g (x, r) :=
  trace_primitive hΩ hT (.inl ⟨rfl, rfl, rfl⟩) hy.1 hy.2.1 (by
    intro ψ hψ; simpa using hy.2.2.2 ψ hψ)

/-- On a bounded tissue domain with `T > 0`, a field with weak time derivative `g` and zero
terminal value is the primitive from `T`, for almost every spatial point and almost every time. -/
public theorem terminal_primitive (hΩ : Bornology.IsBounded Ω) (hT : 0 < T)
    (hy : HasWeakTimeDerivTerminal Ω T y g 0) :
    ∀ᵐ x ∂volume.restrict Ω, ∀ᵐ t ∂volume.restrict (Ioo 0 T), y (x, t) = ∫ r in T..t, g (x, r) :=
  trace_primitive hΩ hT (.inr ⟨rfl, rfl, rfl⟩) hy.1 hy.2.1 (by
    intro ψ hψ; simpa using hy.2.2.2 ψ hψ)

private theorem scalar_truncation {f : ℝ → ℝ} {a k : ℝ} (hk : 0 ≤ k) (ht : 0 < s)
    (hf : IntervalIntegrable f volume 0 s) :
    let u := fun t => ∫ r in (0 : ℝ)..t, f r
    let w := fun t => max (a * u t - k) 0
    (∫ t in Ioo 0 s, a * f t * w t) = w s ^ 2 / 2 := by
  intro u w
  have hu : AbsolutelyContinuousOnInterval u 0 s :=
    hf.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hk' : AbsolutelyContinuousOnInterval (fun _ => k) 0 s :=
    contDiffOn_const.absolutelyContinuousOnInterval
  have hw : AbsolutelyContinuousOnInterval w 0 s :=
    (LipschitzWith.id.max_const 0).comp_absolutelyContinuousOnInterval ((hu.const_mul a).sub hk')
  have he : (∫ t in (0 : ℝ)..s, a * f t * w t) =
      ∫ t in (0 : ℝ)..s, deriv (fun r => w r * w r) t / 2 := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hf.ae_hasDerivAt_integral, hw.ae_differentiableAt] with t h ht' ht''
    have hmem := uIoc_subset_uIcc ht''
    have hd := (ht' hmem).hasDerivAt
    rw [(hd.fun_mul hd).deriv]
    by_cases hpos : 0 < a * u t - k
    · have hf' : HasDerivAt (fun r => a * u r - k) (a * f t) t :=
        ((h hmem 0 (by simp)).const_mul a).sub_const k
      have hwe : w =ᶠ[𝓝 t] fun r => a * u r - k := by
        filter_upwards [hf'.continuousAt.eventually (lt_mem_nhds hpos)] with r hr
        exact max_eq_left (le_of_lt hr)
      rw [hwe.deriv_eq, hf'.deriv]
      ring
    · rw [show w t = 0 from max_eq_right (not_lt.mp hpos)]
      ring
  have hw₀ : w 0 = 0 := by simp [w, u, hk]
  rw [intervalIntegral.integral_of_le ht.le, ← restrict_Ioo_eq_restrict_Ioc,
    intervalIntegral.integral_div, (hw.fun_mul hw).integral_deriv_eq_sub, hw₀] at he
  simpa only [mul_zero, sub_zero, sq] using he

private theorem slice_integral {A W : SpaceTime → ℝ}
    (ha : Integrable A (volume.restrict (cylinder Ω T)))
    (hw : AEStronglyMeasurable W (volume.restrict (cylinder Ω T)))
    (he : ∀ᵐ x ∂volume.restrict Ω, ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      W (x, t) = ∫ r in Ioo 0 t, A (x, r)) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), (∫ x in Ω, W (x, t)) = ∫ z in cylinder Ω t, A z := by
  let μ : Measure Space := volume.restrict Ω
  let ν : Measure ℝ := volume.restrict (Ioo 0 T)
  have hv : μ.prod ν = volume.restrict (cylinder Ω T) := Measure.prod_restrict _ _
  rw [← hv] at ha hw
  let B := ha.aestronglyMeasurable.mk A
  let F := hw.mk W
  let H := fun z : SpaceTime => ∫ r, (Ioo 0 z.2).indicator (fun v => B (z.1, v)) r ∂ν
  have hB : Measurable B := ha.aestronglyMeasurable.measurable_mk
  have hF : Measurable F := hw.measurable_mk
  have hH : Measurable H := by
    let f := fun z : SpaceTime × ℝ =>
      (Ioo 0 z.1.2).indicator (fun v => B (z.1.1, v)) z.2
    have hm : Measurable f := by
      have hs : MeasurableSet {z : SpaceTime × ℝ | 0 < z.2 ∧ z.2 < z.1.2} :=
        (measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_fst.snd)
      exact (hB.comp (measurable_fst.fst.prodMk measurable_snd)).indicator hs
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have heq (x : Space) (t : ℝ) (ht : t ≤ T) (hx : ∀ᵐ r ∂ν, A (x, r) = B (x, r)) :
      H (x, t) = ∫ r in Ioo 0 t, A (x, r) := by
    unfold H ν
    rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_self_of_subset_left (Ioo_subset_Ioo_right ht)]
    exact integral_congr_ae ((ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right ht) le_rfl))
      (hx.mono fun _ h => h.symm))
  have hA := Measure.ae_ae_of_ae_prod ha.aestronglyMeasurable.ae_eq_mk
  have h : F =ᵐ[μ.prod ν] H := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hF hH)).mpr
    filter_upwards [hA, Measure.ae_ae_of_ae_prod hw.ae_eq_mk, he] with x hx hx' he'
    filter_upwards [hx', he', ae_restrict_mem measurableSet_Ioo] with t ht ht' ht''
    exact ht.symm.trans (ht'.trans (heq x t ht''.2.le hx).symm)
  have hswap : ∀ᵐ z ∂ν.prod μ, W z.swap = H z.swap :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae (hw.ae_eq_mk.trans h)
  filter_upwards [Measure.ae_ae_of_ae_prod hswap, ae_restrict_mem measurableSet_Ioo] with t ht ht'
  have hi : Integrable A (μ.prod (volume.restrict (Ioo 0 t))) := by
    rw [hv] at ha
    rw [Measure.prod_restrict]
    exact ha.mono_measure (Measure.restrict_mono (prod_mono Subset.rfl
      (Ioo_subset_Ioo_right ht'.2.le)) le_rfl)
  rw [← show μ.prod (volume.restrict (Ioo 0 t)) = volume.restrict (cylinder Ω t) from
    Measure.prod_restrict _ _, integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [ht, hA] with x hx hx'
  exact hx.trans (heq x t ht'.2.le hx')

private theorem truncation_time (hΩ : Bornology.IsBounded Ω) (hT : 0 < T)
    (ht : HasWeakTimeDerivInitial Ω T y g 0) {a k : ℝ} (hk : 0 ≤ k) :
    let w := fun z => max (a * y z - k) 0
    let A := fun z => a * g z * w z
    (∀ t ∈ Ioc 0 T, 0 ≤ ∫ z in cylinder Ω t, A z) ∧
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      lpNorm (fun x => w (x, t)) 2 (volume.restrict Ω) ^ 2 / 2 = ∫ z in cylinder Ω t, A z := by
  intro w A
  let μ : Measure Space := volume.restrict Ω
  let ν : Measure ℝ := volume.restrict (Ioo 0 T)
  have hv : μ.prod ν = volume.restrict (cylinder Ω T) := Measure.prod_restrict _ _
  have hw : MemLp w 2 (volume.restrict (cylinder Ω T)) := by
    have hc := ht.1.const_mul a
    apply hc.mono ((hc.aestronglyMeasurable.sub aestronglyMeasurable_const).sup
      aestronglyMeasurable_const)
    filter_upwards with z
    change ‖w z‖ ≤ ‖a * y z‖
    rw [Real.norm_of_nonneg (show 0 ≤ w z from le_max_right _ _), Real.norm_eq_abs]
    exact max_le ((sub_le_self _ hk).trans (le_abs_self _)) (abs_nonneg _)
  have hA : Integrable A (volume.restrict (cylinder Ω T)) := (ht.2.1.const_mul a).integrable_mul hw
  have hg : MemLp g 2 (μ.prod ν) := hv.symm ▸ ht.2.1
  have hx : ∀ᵐ x ∂μ, ∀ t ∈ Ioc 0 T, (∫ r in Ioo 0 t, A (x, r)) =
      max (a * (∫ r in (0 : ℝ)..t, g (x, r)) - k) 0 ^ 2 / 2 := by
    filter_upwards [initial_primitive hΩ hT ht, slice_two
      (hg.comp_measurePreserving Measure.measurePreserving_swap)] with x hx hgi t ht'
    have hr : volume.restrict (Ioo 0 t) ≤ ν :=
      Measure.restrict_mono (Ioo_subset_Ioo_right ht'.2) le_rfl
    have hi : IntervalIntegrable (fun r => g (x, r)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht'.1.le).mpr
        ((hgi.mono_measure hr).integrable (by norm_num))
    refine (integral_congr_ae ?_).trans (scalar_truncation (a := a) hk ht'.1 hi)
    filter_upwards [ae_mono hr hx] with r he
    simp only [A, w, he]
  constructor
  · intro t ht'
    have hi : Integrable A (μ.prod (volume.restrict (Ioo 0 t))) := by
      rw [Measure.prod_restrict]
      exact hA.mono_measure (Measure.restrict_mono
        (prod_mono Subset.rfl (Ioo_subset_Ioo_right ht'.2)) le_rfl)
    rw [← show μ.prod (volume.restrict (Ioo 0 t)) = volume.restrict (cylinder Ω t) from
      Measure.prod_restrict _ _, integral_prod _ hi]
    apply integral_nonneg_of_ae
    filter_upwards [hx] with x h
    rw [h t ht']
    positivity
  · have hW : AEStronglyMeasurable (fun z => w z ^ 2 / 2) (volume.restrict (cylinder Ω T)) := by
      simp only [div_eq_mul_inv]
      exact (hw.aestronglyMeasurable.pow 2).mul aestronglyMeasurable_const
    have hh := slice_integral hA hW (by
      filter_upwards [hx, initial_primitive hΩ hT ht] with x hi he
      filter_upwards [he, ae_restrict_mem measurableSet_Ioo] with t hyt hmem
      rw [hi t ⟨hmem.1, hmem.2.le⟩]
      simp only [w, hyt])
    rw [← hv] at hw
    filter_upwards [hh, slice_two hw] with t h h₂
    rw [← h, integral_div, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      h₂.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, ← one_div,
      ← Real.sqrt_eq_rpow]
    rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

private theorem truncation_space (hΩ : IsSmoothBoundedDomain Ω)
    (hy : HasNeumannLaplacian Ω T y D L) (a k : ℝ) :
    let w := fun z => max (a * y z - k) 0
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      let v := fun x => w (x, t)
      MemLp v 2 (volume.restrict Ω) ∧ ∃ d : Fin 3 → Space → ℝ,
        (∀ i, MemLp (d i) 2 (volume.restrict Ω) ∧ IsWeakPartialDerivOn Ω i v (d i)) ∧
        (∫ x in Ω, -a * L (x, t) * v x) = ∑ i, lpNorm (d i) 2 (volume.restrict Ω) ^ 2 := by
  intro w
  filter_upwards [spatial_slices hy.1, neumann_slices hΩ hy] with t ht hgreen
  let f := fun x => a * y (x, t)
  let F := fun i x => a * D i (x, t)
  have hF (i) : MemLp (F i) 2 (volume.restrict Ω) ∧ IsWeakPartialDerivOn Ω i f (F i) := by
    refine ⟨(ht.2 i).1.const_mul a, ?_⟩
    intro φ hφ
    simp only [f, F, mul_assoc, integral_const_mul, (ht.2 i).2 φ hφ, mul_neg]
  obtain ⟨hv, hd⟩ := spatial_truncate hΩ (ht.1.const_mul a) hF k
  let d := fun i => {x | k < f x}.indicator (F i)
  let v := fun x => w (x, t)
  refine ⟨hv, d, hd, ?_⟩
  have he := hgreen v d hv hd
  have hsq (i) : lpNorm (d i) 2 (volume.restrict Ω) ^ 2 = a * ∫ x in Ω, D i (x, t) * d i x := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      (show MemLp (d i) 2 (volume.restrict Ω) from (hd i).1).aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, ← one_div,
      ← Real.sqrt_eq_rpow]
    rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _), ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    by_cases h : k < f x <;> simp [d, F, h, sq, mul_assoc]
  simp_rw [hsq, ← Finset.mul_sum, mul_assoc, integral_const_mul]
  linarith [congrArg (fun c => a * c) he]

private theorem energy_inputs (hΩ : IsSmoothBoundedDomain Ω) (hs : 0 < s) (hsT : s ≤ T)
    {β : ℝ} (hβ : 0 < β) {f : SpaceTime → ℝ} (ht : HasWeakTimeDerivInitial Ω T y g 0)
    (hy : HasNeumannLaplacian Ω T y D L)
    (he : ∀ᵐ z ∂volume.restrict (cylinder Ω s), β * g z - L z = f z)
    {a : ℝ} (ha : a = 1 ∨ a = -1) {k : ℝ} (hk : 0 ≤ k) :
    let w := fun z => max (a * y z - k) 0
    let I := ∫ z in cylinder Ω s, ‖f z * w z‖
    let G := fun t => ∫ x in Ω, -a * L (x, t) * w (x, t)
    IntegrableOn G (Ioo 0 s) ∧ (∫ t in Ioo 0 s, G t) ≤ I ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 s), β / 2 * lpNorm (fun x => w (x, t)) 2
        (volume.restrict Ω) ^ 2 ≤ I := by
  intro w I G
  let A := fun z => a * g z * w z
  let B := fun z => -a * L z * w z
  let ν (t) := volume.restrict (cylinder Ω t)
  have hsub {t r : ℝ} (hle : t ≤ r) : ν t ≤ ν r :=
    Measure.restrict_mono (prod_mono Subset.rfl (Ioo_subset_Ioo_right hle)) le_rfl
  have hw : MemLp w 2 (ν T) := by
    have hc := ht.1.const_mul a
    apply hc.mono ((hc.aestronglyMeasurable.sub aestronglyMeasurable_const).sup
      aestronglyMeasurable_const)
    filter_upwards with z
    change ‖w z‖ ≤ ‖a * y z‖
    rw [Real.norm_of_nonneg (show 0 ≤ w z from le_max_right _ _), Real.norm_eq_abs]
    exact max_le ((sub_le_self _ hk).trans (le_abs_self _)) (abs_nonneg _)
  have hA : Integrable A (ν T) := (ht.2.1.const_mul a).integrable_mul hw
  have hB : Integrable B (ν T) := (hy.2.1.const_mul (-a)).integrable_mul hw
  have htime := truncation_time hΩ.isBounded (hs.trans_le hsT) ht (a := a) hk
  have hspace := truncation_space hΩ hy a k
  have hbn : ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ G t := by
    filter_upwards [hspace] with t h
    obtain ⟨d, -, hd⟩ := h.2
    exact (Finset.sum_nonneg (fun _ _ => sq_nonneg _)).trans_eq hd.symm
  have hp {t} (h : t ≤ T) : Integrable B ((volume.restrict Ω).prod (volume.restrict (Ioo 0 t))) :=
    by rw [Measure.prod_restrict]; exact hB.mono_measure (hsub h)
  have hb {t} (h : t ≤ T) : (∫ z, B z ∂ν t) = ∫ r in Ioo 0 t, G r := by
    have hh := integral_prod_symm _ (hp h)
    rw [Measure.prod_restrict] at hh
    exact hh
  have heq : I = ∫ z, ‖β * A z + B z‖ ∂ν s := by
    apply integral_congr_ae
    filter_upwards [he] with z hz
    rw [← hz, show β * A z + B z = a * ((β * g z - L z) * w z) by unfold A B; ring,
      norm_mul a, show ‖a‖ = 1 by rcases ha with rfl | rfl <;> simp, one_mul]
  have hle {t} (h : t ≤ s) : β * (∫ z, A z ∂ν t) + (∫ z, B z ∂ν t) ≤ I := by
    have h' := hsub (h.trans hsT)
    rw [← integral_const_mul, ← integral_add ((hA.mono_measure h').const_mul β)
      (hB.mono_measure h'), heq]
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    exact integral_mono_measure (hsub h) (.of_forall fun _ => norm_nonneg _)
      ((((hA.const_mul β).add hB).norm).mono_measure (hsub hsT))
  refine ⟨(hp hsT).integral_prod_right, ?_, ?_⟩
  · rw [← hb hsT]
    exact (le_add_of_nonneg_left (mul_nonneg hβ.le (htime.1 s ⟨hs, hsT⟩))).trans (hle le_rfl)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hsT) le_rfl) htime.2] with t ht' hh
    have h' := ht'.2.le.trans hsT
    have hn : 0 ≤ ∫ z, B z ∂ν t := by
      rw [hb h']
      exact integral_nonneg_of_ae (ae_mono
        (Measure.restrict_mono (Ioo_subset_Ioo_right h') le_rfl) hbn)
    change lpNorm (fun x => w (x, t)) 2 (volume.restrict Ω) ^ 2 / 2 = ∫ z, A z ∂ν t at hh
    rw [div_mul_eq_mul_div, mul_div_assoc, hh]
    exact (le_add_of_nonneg_right hn).trans (hle ht'.2.le)

/-- The positive-part energy bounds hold on every initial subinterval of a cylinder over a
smooth bounded tissue domain, for any positive time coefficient `β`. -/
public theorem truncation_energy (hΩ : IsSmoothBoundedDomain Ω) {β : ℝ} (hβ : 0 < β) (T : ℝ) :
    TruncationEnergy Ω β T := by
  intro s hs hsT y g L f D ht hy he a ha k hk
  obtain ⟨hi, hb, hl⟩ := energy_inputs hΩ hs hsT hβ ht hy he ha hk
  refine ⟨_, hi, hb, ?_⟩
  have hw := ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hsT) le_rfl)
    (truncation_space hΩ hy a k)
  filter_upwards [hl, hw] with t h₁ h₂
  exact ⟨h₂.1, h₁, h₂.2⟩

end
end MathlibExt.Analysis.PDE.NeumannCylinder
