/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.TwoScaleSelectionLimit.Model
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Continuous tests of the canonical past

An integrable random variable is centered on every event of the natural filtration if its
integrals against continuous tests of finitely many past evaluations vanish. Approximate
closed sets in each finite projection, then use the cylinder π-system.
-/

open MeasureTheory Set Filter Topology
open scoped NNReal
open WantedExt.Biology.TwoScaleSelectionFlemingViotWanted

noncomputable section

namespace Domains.Biology.PopulationGenetics.TwoScaleSelection

/-- Natural filtration of the coordinate process on continuous state paths. -/
@[expose] public def history : Filtration ℝ≥0 (borel CPath) :=
  Filtration.natural (fun t (p : CPath) => p t)
    (fun t => (ContinuousMap.measurable_eval t).stronglyMeasurable)

/-- The coordinate process is strongly adapted to its natural filtration, by
`Filtration.stronglyAdapted_natural`. -/
public lemma history_adapted : StronglyAdapted history (fun t (p : CPath) => p t) :=
  Filtration.stronglyAdapted_natural _

variable {μ : Measure CPath} {Z : CPath → ℝ}

private lemma extend_zero {m : MeasurableSpace CPath} {S : Set (Set CPath)}
    (hm : m ≤ borel CPath) (hg : m = MeasurableSpace.generateFrom S) (hpi : IsPiSystem S)
    (hu : univ ∈ S) (hz : Integrable Z μ) (h : ∀ A ∈ S, (∫ p in A, Z p ∂μ) = 0)
    (A : Set CPath) (ha : MeasurableSet[m] A) : (∫ p in A, Z p ∂μ) = 0 := by
  have hzero : (∫ p, Z p ∂μ) = 0 := by simpa using h _ hu
  refine MeasurableSpace.induction_on_inter (m := m) (C := fun B _ => (∫ p in B, Z p ∂μ) = 0)
    hg hpi (by simp) h ?_ ?_ A ha
  · intro B hB ih
    rw [setIntegral_compl (hm _ hB) hz, ih, hzero, sub_zero]
  · intro B hB hmeas ih
    rw [integral_iUnion (fun i => hm _ (hmeas i)) hB hz.integrableOn]
    simp only [ih, tsum_zero]

private lemma closed_zero {D : Type} [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D]
    [HasOuterApproxClosed D] {V : CPath → D} (hv : Measurable V) (hz : Integrable Z μ)
    (h : ∀ f : C(D, ℝ), (∫ p, f (V p) * Z p ∂μ) = 0)
    {A : Set D} (ha : IsClosed A) : (∫ p in V ⁻¹' A, Z p ∂μ) = 0 := by
  let g : ℕ → C(D, ℝ) := fun j => ⟨fun d => ha.apprSeq j d,
    NNReal.continuous_coe.comp (ha.apprSeq j).continuous⟩
  let f := fun j p => g j (V p) * Z p
  have hb (j) (p) : ‖f j p‖ ≤ ‖Z p‖ := by
    have hle : ‖g j (V p)‖ ≤ 1 := by
      change ‖(ha.apprSeq j (V p) : ℝ)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
      exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one ha j (V p)
    rw [show f j p = g j (V p) * Z p from rfl, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hle
  have ht (p) : Tendsto (fun j => f j p) atTop (𝓝 ((V ⁻¹' A).indicator Z p)) := by
    have hl := tendsto_pi_nhds.mp (HasOuterApproxClosed.tendsto_apprSeq ha) (V p)
    have hlim := (NNReal.continuous_coe.continuousAt.tendsto.comp hl).mul_const (Z p)
    by_cases hp : V p ∈ A <;>
      simpa [f, g, Function.comp_def, hp, Set.indicator] using hlim
  have hm (j) : AEStronglyMeasurable (f j) μ :=
    ((g j).continuous.measurable.comp hv).aestronglyMeasurable.mul hz.aestronglyMeasurable
  have hlim := tendsto_integral_of_dominated_convergence _ hm hz.norm
    (fun j => Eventually.of_forall (hb j)) (Eventually.of_forall ht)
  rw [integral_indicator (hv ha.measurableSet)] at hlim
  exact tendsto_nhds_unique hlim
    (tendsto_const_nhds.congr' (Eventually.of_forall fun j => (h (g j)).symm))

private lemma projection_zero {D : Type} [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D]
    [HasOuterApproxClosed D] {V : CPath → D} (hv : Measurable V) (hz : Integrable Z μ)
    (h : ∀ f : C(D, ℝ), (∫ p, f (V p) * Z p ∂μ) = 0)
    {A : Set D} (ha : MeasurableSet A) : (∫ p in V ⁻¹' A, Z p ∂μ) = 0 := by
  have hg : MeasurableSpace.comap V (inferInstance : MeasurableSpace D) =
      MeasurableSpace.generateFrom {B | ∃ C ∈ {C : Set D | IsClosed C}, V ⁻¹' C = B} := by
    rw [show (inferInstance : MeasurableSpace D) = borel D from BorelSpace.measurable_eq,
      borel_eq_generateFrom_isClosed, MeasurableSpace.comap_generateFrom]
    rfl
  refine extend_zero (measurable_iff_comap_le.mp hv) hg (isPiSystem_isClosed.comap V)
    ⟨univ, isClosed_univ, preimage_univ⟩ hz ?_ _ ⟨A, ha, rfl⟩
  rintro _ ⟨C, hc, rfl⟩
  exact closed_zero hv hz h hc

/-- For a path measure `μ` and time `s`, an integrable `Z` testing to zero against every
continuous function of a finite family of evaluations up to `s` has zero integral over
each event of the natural filtration at `s`. -/
public theorem setIntegral_history_zero {s : ℝ≥0} (hz : Integrable Z μ)
    (h : ∀ (ι : Type) [Fintype ι] (τ : ι → ℝ≥0), (∀ i, τ i ≤ s) →
      ∀ f : C(ι → State, ℝ), (∫ p, f (fun i => p (τ i)) * Z p ∂μ) = 0)
    (A : Set CPath) (ha : MeasurableSet[history s] A) : (∫ p in A, Z p ∂μ) = 0 := by
  let V := fun p : CPath => fun j : Iic s => p j.val
  let S := {B | ∃ C ∈ measurableCylinders (fun _ : Iic s => State), V ⁻¹' C = B}
  have hg : history s = MeasurableSpace.generateFrom S := by
    rw [history, Filtration.natural_eq_comap, ← generateFrom_measurableCylinders,
      MeasurableSpace.comap_generateFrom]
    rfl
  have hp : IsPiSystem S := (isPiSystem_measurableCylinders (α := fun _ : Iic s => State)).comap V
  have hu : univ ∈ S := ⟨univ, univ_mem_measurableCylinders _, preimage_univ⟩
  refine extend_zero (history.le s) hg hp hu hz ?_ A ha
  rintro _ ⟨C, hc, rfl⟩
  obtain ⟨J, U, hU, rfl⟩ := (mem_measurableCylinders C).mp hc
  let τ := fun i : J => i.val.val
  exact projection_zero (V := fun p i => p (τ i))
    (Measurable.of_eval fun i => ContinuousMap.measurable_eval (τ i)) hz
    (h J τ (fun i => i.val.property)) hU

end Domains.Biology.PopulationGenetics.TwoScaleSelection
