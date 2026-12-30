/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Algebra.Order.Module.PositiveLinearMap
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Topology.Order.Compact

@[expose] public section

section
open MeasureTheory
open scoped BoundedContinuousFunction CompactlySupported ENNReal

namespace MathlibExt.MeasureTheory.OptimalTransport.KantorovichWanted

/-!
# Kantorovich duality on compact metric spaces

Strong Kantorovich duality on products of nonempty compact
metric Borel probability spaces with continuous cost.

## References

* Cédric Villani, *Optimal Transport: Old and New*, Grundlehren der mathematischen
  Wissenschaften 338, Springer, 2009, Chapter 1, Definition 1.1 (couplings), and Chapter 5
  (Kantorovich duality).
* The characterization `isCoupling_iff_map` was moved from
  `MathlibExt.MeasureTheory.OptimalTransport.Existence`.
-/

/-- **Coupling of two probability measures.** Let $\mu$ and $\nu$ be probability measures on
measurable spaces $X$ and $Y$. A probability measure $\pi$ on $X \times Y$ is a coupling of
$\mu$ and $\nu$ when its marginals are $\mu$ and $\nu$, that is, when the pushforward of $\pi$
under the projection $X \times Y \to X$ is $\mu$ and the pushforward of $\pi$ under the
projection $X \times Y \to Y$ is $\nu$. -/
def IsCoupling {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (π : ProbabilityMeasure (X × Y)) : Prop :=
  (μ : Measure X) = (π : Measure (X × Y)).map Prod.fst ∧
    (ν : Measure Y) = (π : Measure (X × Y)).map Prod.snd

/-- A joint probability measure is a coupling exactly
when its two projected probability measures are the prescribed marginals. -/
theorem isCoupling_iff_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (π : ProbabilityMeasure (X × Y)) :
    IsCoupling μ ν π ↔ π.map Prod.fst = μ ∧ π.map Prod.snd = ν := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨Subtype.ext h1.symm, Subtype.ext h2.symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(congrArg Subtype.val h1).symm, (congrArg Subtype.val h2).symm⟩

/-- **Values of the transport cost over couplings.** Let $\mu$ and $\nu$ be probability measures
on measurable spaces $X$ and $Y$, and let $c : X \times Y \to \mathbb{R}$. The primal values of
$c$ for $\mu$ and $\nu$ form the set of real numbers $\int c \, d\pi$, where $\pi$ ranges over
the couplings of $\mu$ and $\nu$.

Here $\int c \, d\pi$ is the Bochner integral, which is $0$ when $c$ is not $\pi$-integrable. -/
def primalValues {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (c : X × Y → ℝ) : Set ℝ :=
  {r : ℝ | ∃ π : ProbabilityMeasure (X × Y),
    IsCoupling μ ν π ∧ r = ∫ p, c p ∂(π : Measure (X × Y))}

/-- **Dual feasible pair of potentials.** Let $X$ and $Y$ be topological spaces and let
$c : X \times Y \to \mathbb{R}$. A pair of functions $\varphi : X \to \mathbb{R}$ and
$\psi : Y \to \mathbb{R}$ is dual feasible for the cost $c$ when $\varphi$ and $\psi$ are
continuous and $\varphi(x) + \psi(y) \le c(x, y)$ for all $x \in X$ and $y \in Y$. -/
def DualFeasible {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (c : X × Y → ℝ) (φ : X → ℝ) (ψ : Y → ℝ) : Prop :=
  Continuous φ ∧ Continuous ψ ∧ ∀ x y, φ x + ψ y ≤ c (x, y)

/-- A continuous real function on a compact space is integrable w.r.t. any finite measure. -/
private lemma integrable_continuous_compact
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    (f : X → ℝ) (hf : Continuous f) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable f μ := by
  rw [← integrableOn_univ]
  exact ContinuousOn.integrableOn_compact isCompact_univ hf.continuousOn

/-- The product of `μ` and `ν` is a coupling of `μ` and `ν`. -/
private lemma isCoupling_prod
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    IsCoupling μ ν (μ.prod ν) :=
  (isCoupling_iff_map μ ν _).mpr
    ⟨ProbabilityMeasure.map_fst_prod μ ν, ProbabilityMeasure.map_snd_prod μ ν⟩

/-- Weak duality: any dual-feasible value is below any primal (coupling) value. -/
private lemma dual_le_primal_of_isCoupling
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (c : X × Y → ℝ) (hc : Continuous c) (φ : X → ℝ) (ψ : Y → ℝ)
    (hφ : Continuous φ) (hψ : Continuous ψ)
    (hle : ∀ x y, φ x + ψ y ≤ c (x, y))
    (π : ProbabilityMeasure (X × Y)) (hπ : IsCoupling μ ν π) :
    (∫ x, φ x ∂(μ : Measure X)) + ∫ y, ψ y ∂(ν : Measure Y)
      ≤ ∫ p, c p ∂(π : Measure (X × Y)) := by
  obtain ⟨hμ, hν⟩ := hπ
  have hφπ : Integrable (fun p : X × Y => φ p.1) (π : Measure (X × Y)) :=
    integrable_continuous_compact _ (hφ.comp continuous_fst) _
  have hψπ : Integrable (fun p : X × Y => ψ p.2) (π : Measure (X × Y)) :=
    integrable_continuous_compact _ (hψ.comp continuous_snd) _
  have hcπ : Integrable c (π : Measure (X × Y)) :=
    integrable_continuous_compact _ hc _
  have eφ : (∫ x, φ x ∂(μ : Measure X))
      = ∫ p : X × Y, φ p.1 ∂(π : Measure (X × Y)) := by
    rw [hμ, integral_map measurable_fst.aemeasurable hφ.aestronglyMeasurable]
  have eψ : (∫ y, ψ y ∂(ν : Measure Y))
      = ∫ p : X × Y, ψ p.2 ∂(π : Measure (X × Y)) := by
    rw [hν, integral_map measurable_snd.aemeasurable hψ.aestronglyMeasurable]
  rw [eφ, eψ, ← integral_add hφπ hψπ]
  exact integral_mono_ae (hφπ.add hψπ) hcπ
    (Filter.Eventually.of_forall fun p => hle p.1 p.2)

/-- The primal problem is feasible: the product coupling always exists. -/
private lemma primalValues_nonempty
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (c : X × Y → ℝ) :
    (primalValues μ ν c).Nonempty :=
  ⟨∫ p, c p ∂((μ.prod ν) : Measure (X × Y)),
    μ.prod ν, isCoupling_prod μ ν, rfl⟩

/-- The dual problem is feasible: halved-minimum constants always work. -/
private lemma dualValues_nonempty
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y] [Nonempty X] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (c : X × Y → ℝ) (hc : Continuous c) :
    {r : ℝ | ∃ φ : X → ℝ, ∃ ψ : Y → ℝ,
      DualFeasible c φ ψ ∧
      r = (∫ x, φ x ∂(μ : Measure X)) + ∫ y, ψ y ∂(ν : Measure Y)}.Nonempty := by
  obtain ⟨p₀, -, hp₀⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
  have hmin : ∀ x : X, ∀ y : Y, c p₀ ≤ c (x, y) :=
    fun x y => isMinOn_iff.mp hp₀ (x, y) (Set.mem_univ _)
  refine ⟨c p₀, (fun _ => c p₀ / 2), (fun _ => c p₀ / 2),
    ⟨continuous_const, continuous_const, fun x y => ?_⟩, ?_⟩
  · have h := hmin x y
    change c p₀ / 2 + c p₀ / 2 ≤ c (x, y)
    linarith
  · have h1 : (∫ _ : X, c p₀ / 2 ∂(μ : Measure X)) = c p₀ / 2 := by simp
    have h2 : (∫ _ : Y, c p₀ / 2 ∂(ν : Measure Y)) = c p₀ / 2 := by simp
    rw [h1, h2]
    ring

/-- A continuous real function on a nonempty compact space as a bounded continuous function. -/
private noncomputable def mkBCF
    {W : Type*} [TopologicalSpace W] [CompactSpace W] [Nonempty W]
    (f : W → ℝ) (hf : Continuous f) : W →ᵇ ℝ where
  toContinuousMap := ⟨f, hf⟩
  map_bounded' := by
    obtain ⟨z₁, -, hz₁⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.continuousOn
    obtain ⟨z₀, -, hz₀⟩ :=
      isCompact_univ.exists_isMinOn Set.univ_nonempty hf.continuousOn
    refine ⟨|f z₁| + |f z₀|, fun x y => ?_⟩
    rw [dist_eq_norm, Real.norm_eq_abs]
    have hx1 : f x ≤ f z₁ := isMaxOn_iff.mp hz₁ x (Set.mem_univ _)
    have hx0 : f z₀ ≤ f x := isMinOn_iff.mp hz₀ x (Set.mem_univ _)
    have hy1 : f y ≤ f z₁ := isMaxOn_iff.mp hz₁ y (Set.mem_univ _)
    have hy0 : f z₀ ≤ f y := isMinOn_iff.mp hz₀ y (Set.mem_univ _)
    have g1 : f z₁ ≤ |f z₁| := le_abs_self _
    have g2 : -(f z₀) ≤ |f z₀| := neg_le_abs _
    rw [abs_le]
    constructor <;> linarith

/-- A bounded continuous function on a nonempty compact space attains its maximum. -/
private theorem exists_max_attain
    {W : Type*} [TopologicalSpace W] [CompactSpace W] [Nonempty W]
    (f : W →ᵇ ℝ) : ∃ z₀, ∀ z, f z ≤ f z₀ := by
  obtain ⟨z₀, -, hz₀⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty f.continuous.continuousOn
  exact ⟨z₀, fun z => isMaxOn_iff.mp hz₀ z (Set.mem_univ _)⟩

/-- Sum of a pair of bounded continuous functions as a function on the product. -/
private noncomputable def phiPlusPsi
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [Nonempty X] [Nonempty Y]
    (d : (X →ᵇ ℝ) × (Y →ᵇ ℝ)) : (X × Y) →ᵇ ℝ :=
  mkBCF (fun z => d.1 z.1 + d.2 z.2)
    ((d.1.continuous.comp continuous_fst).add (d.2.continuous.comp continuous_snd))

private theorem phiPlusPsi_apply
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [Nonempty X] [Nonempty Y]
    (d : (X →ᵇ ℝ) × (Y →ᵇ ℝ)) (z : X × Y) :
    phiPlusPsi d z = d.1 z.1 + d.2 z.2 := rfl

/-- The sum map as a linear map into bounded continuous functions on the product. -/
private noncomputable def PhiLM
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [Nonempty X] [Nonempty Y] :
    ((X →ᵇ ℝ) × (Y →ᵇ ℝ)) →ₗ[ℝ] ((X × Y) →ᵇ ℝ) where
  toFun := phiPlusPsi
  map_add' d e := by
    apply BoundedContinuousFunction.ext
    intro z
    have h1 : (d + e).1 z.1 = d.1 z.1 + e.1 z.1 := rfl
    have h2 : (d + e).2 z.2 = d.2 z.2 + e.2 z.2 := rfl
    simp only [phiPlusPsi_apply, add_apply, h1, h2]
    ring
  map_smul' c d := by
    apply BoundedContinuousFunction.ext
    intro z
    have h1 : (c • d).1 z.1 = c • d.1 z.1 := rfl
    have h2 : (c • d).2 z.2 = c • d.2 z.2 := rfl
    simp only [phiPlusPsi_apply, smul_apply, h1, h2, smul_add,
      RingHom.id_apply]

/-- The dual objective as a linear map on pairs of bounded continuous functions. -/
private noncomputable def dualValLM
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] [CompactSpace X] [CompactSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    [OpensMeasurableSpace X] [OpensMeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ((X →ᵇ ℝ) × (Y →ᵇ ℝ)) →ₗ[ℝ] ℝ where
  toFun d := (∫ x, d.1 x ∂μ) + ∫ y, d.2 y ∂ν
  map_add' d e := by
    have hφ1 : Integrable (fun x => d.1 x) μ :=
      integrable_continuous_compact _ d.1.continuous _
    have hφ2 : Integrable (fun x => e.1 x) μ :=
      integrable_continuous_compact _ e.1.continuous _
    have hψ1 : Integrable (fun y => d.2 y) ν :=
      integrable_continuous_compact _ d.2.continuous _
    have hψ2 : Integrable (fun y => e.2 y) ν :=
      integrable_continuous_compact _ e.2.continuous _
    have e1 : (fun x => (d + e).1 x) = (fun x => d.1 x + e.1 x) := rfl
    have e2 : (fun y => (d + e).2 y) = (fun y => d.2 y + e.2 y) := rfl
    change (∫ x, (d + e).1 x ∂μ) + ∫ y, (d + e).2 y ∂ν = _
    rw [e1, e2, integral_add hφ1 hφ2, integral_add hψ1 hψ2]
    ring
  map_smul' c d := by
    have e1 : (fun x => (c • d).1 x) = (fun x => c • d.1 x) := rfl
    have e2 : (fun y => (c • d).2 y) = (fun y => c • d.2 y) := rfl
    change (∫ x, (c • d).1 x ∂μ) + ∫ y, (c • d).2 y ∂ν = _
    simp only [e1, e2, integral_smul, smul_add, RingHom.id_apply]

private theorem PhiLM_apply
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [Nonempty X] [Nonempty Y]
    (d : (X →ᵇ ℝ) × (Y →ᵇ ℝ)) (z : X × Y) :
    (PhiLM d) z = d.1 z.1 + d.2 z.2 := rfl

/-- Dual values are bounded above (by any primal value). -/
private theorem dual_bddAbove
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (c : X × Y → ℝ) (hc : Continuous c) :
    BddAbove {r : ℝ | ∃ φ : X → ℝ, ∃ ψ : Y → ℝ,
      DualFeasible c φ ψ ∧
      r = (∫ x, φ x ∂(μ : Measure X)) + ∫ y, ψ y ∂(ν : Measure Y)} := by
  refine ⟨∫ p, c p ∂((μ.prod ν) : Measure (X × Y)), ?_⟩
  rintro r ⟨φ, ψ, hfeas, rfl⟩
  obtain ⟨hφ, hψ, hle⟩ := hfeas
  exact dual_le_primal_of_isCoupling μ ν c hc φ ψ hφ hψ hle _ (isCoupling_prod μ ν)

/-- Primal values are bounded below (by the minimum of `c`). -/
private theorem primal_bddBelow
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y] [Nonempty X] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (c : X × Y → ℝ) (hc : Continuous c) :
    BddBelow (primalValues μ ν c) := by
  obtain ⟨p₀, -, hp₀⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
  refine ⟨c p₀, ?_⟩
  rintro q ⟨π, hπ, rfl⟩
  have hmin : ∀ z, c p₀ ≤ c z := fun z => isMinOn_iff.mp hp₀ z (Set.mem_univ _)
  have h1 : Integrable c (π : Measure (X × Y)) :=
    integrable_continuous_compact _ hc _
  have h2 : Integrable (fun _ : X × Y => c p₀) (π : Measure (X × Y)) :=
    integrable_const _
  have hle := integral_mono_ae h2 h1 (Filter.Eventually.of_forall hmin)
  simpa using hle

/-- Key estimate: shifting a pair down by an upper bound on the violation stays
below the dual supremum. -/
private theorem key_le
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y] [Nonempty X] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (c : X × Y → ℝ) (hc : Continuous c)
    (d : (X →ᵇ ℝ) × (Y →ᵇ ℝ)) (m : ℝ) (hm : ∀ z, (PhiLM d) z - c z ≤ m) :
    (dualValLM (μ : Measure X) (ν : Measure Y) d) - m ≤ sSup {r : ℝ | ∃ φ : X → ℝ,
      ∃ ψ : Y → ℝ, DualFeasible c φ ψ ∧
      r = (∫ x, φ x ∂(μ : Measure X)) + ∫ y, ψ y ∂(ν : Measure Y)} := by
  have hbdd := dual_bddAbove μ ν c hc
  have hmem : (dualValLM (μ : Measure X) (ν : Measure Y) d) - m ∈ {r : ℝ | ∃ φ : X → ℝ,
      ∃ ψ : Y → ℝ, DualFeasible c φ ψ ∧
      r = (∫ x, φ x ∂(μ : Measure X)) + ∫ y, ψ y ∂(ν : Measure Y)} := by
    refine ⟨⇑(d.1 - BoundedContinuousFunction.const X m), ⇑d.2,
      ⟨(d.1 - BoundedContinuousFunction.const X m).continuous, d.2.continuous, ?_⟩, ?_⟩
    · intro x y
      have h := hm (x, y)
      rw [PhiLM_apply] at h
      have hc1 : (d.1 - BoundedContinuousFunction.const X m) x = d.1 x - m := rfl
      rw [hc1]
      linarith
    · have hint1 : Integrable (fun x => d.1 x) (μ : Measure X) :=
        integrable_continuous_compact _ d.1.continuous _
      have hcm : Integrable (fun _ : X => m) (μ : Measure X) := integrable_const _
      have eφ : (∫ x, (d.1 - BoundedContinuousFunction.const X m) x ∂(μ : Measure X))
          = (∫ x, d.1 x ∂(μ : Measure X)) - m := by
        have e : (fun x => (d.1 - BoundedContinuousFunction.const X m) x)
            = (fun x => d.1 x - m) := rfl
        rw [e, integral_sub hint1 hcm]
        congr 1
        simp
      have hval : (dualValLM (μ : Measure X) (ν : Measure Y) d)
          = (∫ x, d.1 x ∂(μ : Measure X)) + ∫ y, d.2 y ∂(ν : Measure Y) := rfl
      rw [hval, eφ]
      ring
  exact le_csSup hbdd hmem

/-- Strictly negative bounded continuous functions form an open set. -/
private theorem isOpen_negBCF
    {W : Type*} [TopologicalSpace W] [CompactSpace W] [Nonempty W] :
    IsOpen {w : W →ᵇ ℝ | ∀ z, w z < 0} := by
  rw [Metric.isOpen_iff]
  intro w hw
  obtain ⟨z₀, hz₀⟩ := exists_max_attain w
  have hneg : w z₀ < 0 := hw z₀
  refine ⟨-(w z₀), by linarith, fun w' hw' => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hw'
  intro z
  have h3 : w' z - w z ≤ ‖w' - w‖ := by
    have hnorm := (w' - w).norm_coe_le_norm z
    rw [sub_apply, Real.norm_eq_abs] at hnorm
    exact le_trans (le_abs_self _) hnorm
  have h4 : w z ≤ w z₀ := hz₀ z
  linarith

/-- Strictly negative bounded continuous functions form a convex set. -/
private theorem convex_negBCF
    {W : Type*} [TopologicalSpace W] :
    Convex ℝ {w : W →ᵇ ℝ | ∀ z, w z < 0} := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab z
  exact convex_Iio (𝕜 := ℝ) (0 : ℝ) (hw₁ z) (hw₂ z) ha hb hab

/-- The affine map whose sublevel set (at `0`) is the separating set. -/
private noncomputable def sepMap
    {W : Type*} [TopologicalSpace W] (cb : W →ᵇ ℝ) (t : ℝ) :
    ((W →ᵇ ℝ) × ℝ) → (W →ᵇ ℝ) := fun p => p.1 - cb - (p.2 - t) • 1

private theorem sepMap_apply
    {W : Type*} [TopologicalSpace W] (cb : W →ᵇ ℝ) (t : ℝ)
    (p : (W →ᵇ ℝ) × ℝ) (z : W) :
    sepMap cb t p z = p.1 z - cb z - (p.2 - t) := by
  change (p.1 - cb - (p.2 - t) • 1) z = _
  rw [sub_apply, sub_apply,
    smul_apply]
  congr 1
  have h1 : (1 : (W →ᵇ ℝ)) z = 1 := rfl
  rw [h1, smul_eq_mul, mul_one]

private theorem sepMap_continuous
    {W : Type*} [TopologicalSpace W] (cb : W →ᵇ ℝ) (t : ℝ) :
    Continuous (sepMap cb t) := by
  have h1 : Continuous (fun p : (W →ᵇ ℝ) × ℝ => p.1 - cb) :=
    continuous_fst.sub continuous_const
  have h2 : Continuous (fun p : (W →ᵇ ℝ) × ℝ => (p.2 - t) • (1 : (W →ᵇ ℝ))) :=
    (continuous_snd.sub continuous_const).smul continuous_const
  have h3 := h1.sub h2
  exact h3

/-- The separating open convex set: pairs strictly below the cost-shifted threshold. -/
private noncomputable def sepSet
    {W : Type*} [TopologicalSpace W] (cb : W →ᵇ ℝ) (t : ℝ) :
    Set ((W →ᵇ ℝ) × ℝ) := sepMap cb t ⁻¹' {w | ∀ z, w z < 0}

private theorem sepSet_mem
    {W : Type*} [TopologicalSpace W] (cb : W →ᵇ ℝ) (t : ℝ)
    (p : (W →ᵇ ℝ) × ℝ) :
    p ∈ sepSet cb t ↔ ∀ z, p.1 z - cb z - (p.2 - t) < 0 := by
  constructor
  · intro h z
    have h2 := h z
    rwa [sepMap_apply] at h2
  · intro h z
    show (sepMap cb t p) z < 0
    rw [sepMap_apply]
    exact h z

private theorem isOpen_sepSet
    {W : Type*} [TopologicalSpace W] [CompactSpace W] [Nonempty W]
    (cb : W →ᵇ ℝ) (t : ℝ) : IsOpen (sepSet cb t) :=
  isOpen_negBCF.preimage (sepMap_continuous cb t)

private theorem sepMap_affine
    {W : Type*} [TopologicalSpace W] (cb : W →ᵇ ℝ) (t : ℝ)
    (p q : (W →ᵇ ℝ) × ℝ) (a b : ℝ) (hab : a + b = 1) :
    sepMap cb t (a • p + b • q) = a • sepMap cb t p + b • sepMap cb t q := by
  apply BoundedContinuousFunction.ext
  intro z
  have e1 : ((a • p + b • q).1) z = a • p.1 z + b • q.1 z := rfl
  have e2 : (a • p + b • q).2 = a • p.2 + b • q.2 := rfl
  rw [sepMap_apply, e1, e2, add_apply,
    smul_apply, smul_apply,
    sepMap_apply, sepMap_apply]
  simp only [smul_eq_mul]
  linear_combination (cb z - t) * hab

private theorem convex_sepSet
    {W : Type*} [TopologicalSpace W] (cb : W →ᵇ ℝ) (t : ℝ) :
    Convex ℝ (sepSet cb t) := by
  intro p hp q hq a b ha hb hab
  have hp' : sepMap cb t p ∈ {w : W →ᵇ ℝ | ∀ z, w z < 0} := hp
  have hq' : sepMap cb t q ∈ {w : W →ᵇ ℝ | ∀ z, w z < 0} := hq
  have haff := sepMap_affine cb t p q a b hab
  change sepMap cb t (a • p + b • q) ∈ {w : W →ᵇ ℝ | ∀ z, w z < 0}
  rw [haff]
  exact convex_negBCF hp' hq' ha hb hab

private theorem nonempty_sepSet
    {W : Type*} [TopologicalSpace W] (cb : W →ᵇ ℝ) (t : ℝ) :
    (sepSet cb t).Nonempty := by
  refine ⟨(cb - 1, t + 1), ?_⟩
  rw [sepSet_mem]
  intro z
  have e : (cb - 1) z = cb z - 1 := rfl
  rw [e]
  linarith

/-- The graph of the dual objective over the sum map, as a submodule. -/
private noncomputable def graphSub
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] [CompactSpace X] [CompactSpace Y]
    [Nonempty X] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    [OpensMeasurableSpace X] [OpensMeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Submodule ℝ (((X × Y) →ᵇ ℝ) × ℝ) :=
  LinearMap.range (LinearMap.prod PhiLM (dualValLM μ ν))

/-- The graph is disjoint from the separating set. -/
private theorem disjoint_graph_sepSet
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y] [Nonempty X] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (c : X × Y → ℝ) (hc : Continuous c)
    (Dstar ε : ℝ) (hε : 0 < ε)
    (hD : ∀ (d : (X →ᵇ ℝ) × (Y →ᵇ ℝ)) (m : ℝ),
      (∀ z, (PhiLM d) z - c z ≤ m) →
      (dualValLM (μ : Measure X) (ν : Measure Y) d) - m ≤ Dstar) :
    Disjoint (sepSet (mkBCF c hc) (Dstar + ε))
      (↑(graphSub (μ : Measure X) (ν : Measure Y))) := by
  rw [Set.disjoint_left]
  rintro _ hp ⟨d, rfl⟩
  rw [sepSet_mem] at hp
  have hkey := hD d (dualValLM (μ : Measure X) (ν : Measure Y) d - (Dstar + ε))
    (fun z => (sub_neg.mp (hp z)).le)
  rw [sub_sub_cancel] at hkey
  exact (lt_add_of_pos_right Dstar hε).not_ge hkey

/-- Let $W$ be a nonempty compact topological space, $c$ a bounded continuous real function
on $W$, and $t$ real. Suppose $F$ is a continuous real linear functional on pairs $(w,r)$ of
such functions and real numbers, with $F(w,r)<0$ whenever $w(z)-c(z)<r-t$ for all $z$.
Then there is a positive linear functional $P$ on bounded continuous real functions on $W$
with $P(c)\le t$ and $P(w)=r$ whenever $F(w,r)=0$. -/
private theorem normalize_separator {W : Type*} [top : TopologicalSpace W]
    [compact : CompactSpace W] [ne : Nonempty W] (c : W →ᵇ ℝ) (t : ℝ)
    (F : ((W →ᵇ ℝ) × ℝ) →L[ℝ] ℝ) (hF : ∀ p ∈ sepSet c t, F p < 0) :
    ∃ P : (W →ᵇ ℝ) →ₗ[ℝ] ℝ, (∀ w, (∀ z, 0 ≤ w z) → 0 ≤ P w) ∧
      (∀ w r, F (w, r) = 0 → P w = r) ∧ P c ≤ t := by
  -- A sufficiently high point on the vertical axis lies in the separating set.
  have hα : 0 < -F (0, 1) := by
    obtain ⟨z₀, hz₀⟩ := exists_max_attain (-c)
    obtain ⟨r, hr⟩ := exists_gt (max 0 (t + (-c) z₀))
    obtain ⟨hr₀, hr'⟩ := max_lt_iff.mp hr
    have hmem : (0, r) ∈ sepSet c t := by
      rw [sepSet_mem]
      intro z
      change (0 : ℝ) - c z - (r - t) < 0
      have hz : -c z ≤ (-c) z₀ := hz₀ z
      linarith
    have h := hF _ hmem
    rw [show ((0 : W →ᵇ ℝ), r) = r • ((0 : W →ᵇ ℝ), (1 : ℝ)) by simp,
      F.map_smul, smul_eq_mul] at h
    exact neg_pos.mpr (neg_of_mul_neg_right h hr₀.le)
  let P := (-F (0, 1))⁻¹ • F.toLinearMap.comp (LinearMap.inl ℝ _ _)
  have hsplit (w : W →ᵇ ℝ) (r : ℝ) : F (w, r) = -F (0, 1) * (P w - r) := by
    change F (w, r) = -F (0, 1) * ((-F (0, 1))⁻¹ * F (w, 0) - r)
    rw [mul_sub, mul_inv_cancel_left₀ hα.ne', neg_mul, sub_neg_eq_add, mul_comm _ r,
      ← smul_eq_mul, ← F.map_smul, ← map_add]
    simp
  refine ⟨P, ?_, fun w r h => ?_, ?_⟩
  · intro w hw
    change 0 ≤ (-F (0, 1))⁻¹ * F (w, 0)
    refine mul_nonneg (inv_pos.mpr hα).le (le_of_not_gt fun hneg => ?_)
    -- Moving down along a nonnegative function stays in the set and cannot reach the kernel.
    obtain ⟨p, hp⟩ := nonempty_sepSet c t
    let s := F p / F (w, 0)
    have hs : 0 ≤ s := div_nonneg_of_nonpos (hF p hp).le hneg.le
    have hmem : p - s • (w, (0 : ℝ)) ∈ sepSet c t := by
      rw [sepSet_mem] at hp ⊢
      intro z
      change p.1 z - s * w z - c z - (p.2 - s * 0 - t) < 0
      linarith [hp z, mul_nonneg hs (hw z)]
    have h := hF _ hmem
    rw [map_sub, F.map_smul, smul_eq_mul, show s * F (w, 0) = F p from
      div_mul_cancel₀ _ hneg.ne, sub_self] at h
    exact lt_irrefl _ h
  · rw [hsplit] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hα.ne')
  · apply le_of_forall_gt_imp_ge_of_dense
    intro r hr
    have h := hF (c, r) ((sepSet_mem _ _ _).mpr fun z => by
      change c z - c z - (r - t) < 0
      linarith)
    rw [hsplit] at h
    exact (sub_neg.mp (neg_of_mul_neg_right h hα.le)).le

/-- Separation produces a positive linear functional dominating the dual objective. -/
private theorem exists_posFunctional
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y] [Nonempty X] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (c : X × Y → ℝ) (hc : Continuous c)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Pim : ((X × Y) →ᵇ ℝ) →ₗ[ℝ] ℝ,
      (∀ w, (∀ z, 0 ≤ w z) → 0 ≤ Pim w) ∧
      (∀ d, Pim (PhiLM d) = dualValLM (μ : Measure X) (ν : Measure Y) d) ∧
      Pim (mkBCF c hc) ≤ sSup {r : ℝ | ∃ φ : X → ℝ, ∃ ψ : Y → ℝ,
        DualFeasible c φ ψ ∧
        r = (∫ x, φ x ∂(μ : Measure X)) + ∫ y, ψ y ∂(ν : Measure Y)} + ε ∧
      Pim 1 = 1 := by
  set Dstar : ℝ := sSup {r : ℝ | ∃ φ : X → ℝ, ∃ ψ : Y → ℝ,
      DualFeasible c φ ψ ∧
      r = (∫ x, φ x ∂(μ : Measure X)) + ∫ y, ψ y ∂(ν : Measure Y)}
  have hD : ∀ (d : (X →ᵇ ℝ) × (Y →ᵇ ℝ)) (m : ℝ),
      (∀ z, (PhiLM d) z - c z ≤ m) →
      (dualValLM (μ : Measure X) (ν : Measure Y) d) - m ≤ Dstar :=
    fun d m hm => key_le μ ν c hc d m hm
  have hdisj := disjoint_graph_sepSet μ ν c hc Dstar ε hε hD
  have hUopen : IsOpen (sepSet (mkBCF c hc) (Dstar + ε)) := isOpen_sepSet _ _
  have hUconv : Convex ℝ (sepSet (mkBCF c hc) (Dstar + ε)) := convex_sepSet _ _
  have hMconv := Submodule.convex (graphSub (μ : Measure X) (ν : Measure Y))
  obtain ⟨F, γ, hUs, hMt⟩ := geometric_hahn_banach_open hUconv hUopen hMconv hdisj
  have hF0 : ∀ m : ((X × Y) →ᵇ ℝ) × ℝ,
      m ∈ (graphSub (μ : Measure X) (ν : Measure Y)) → F m = 0 := by
    intro m hm
    by_contra hne
    have hmem : ((γ - 1) / F m) • m ∈ (graphSub (μ : Measure X) (ν : Measure Y)) :=
      Submodule.smul_mem _ _ hm
    have hle := hMt _ hmem
    have hFm : F (((γ - 1) / F m) • m) = γ - 1 := by
      rw [F.map_smul, smul_eq_mul, div_mul_cancel₀ _ hne]
    linarith
  have hγ : γ ≤ 0 := by
    simpa using hMt 0 (Submodule.zero_mem _)
  obtain ⟨P, hpos, hker, hcost⟩ := normalize_separator (mkBCF c hc) (Dstar + ε) F
    (fun p hp => (hUs p hp).trans_le hγ)
  have hPhi (d : (X →ᵇ ℝ) × (Y →ᵇ ℝ)) :
      P (PhiLM d) = dualValLM (μ : Measure X) (ν : Measure Y) d :=
    hker _ _ (hF0 _ ⟨d, rfl⟩)
  refine ⟨P, hpos, hPhi, hcost, ?_⟩
  have h1 : (1 : (X × Y) →ᵇ ℝ) = PhiLM (1, 0) := by
    apply BoundedContinuousFunction.ext
    intro z
    simp [PhiLM_apply]
  rw [h1, hPhi]
  simp [dualValLM]

/-- Pullback of a compactly supported function along `Prod.fst`. -/
private noncomputable def fstCC
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y]
    (f : C_c(X, ℝ)) : C_c(X × Y, ℝ) :=
  CompactlySupportedContinuousMap.continuousMapEquiv
    ⟨fun z => f z.1, f.toBoundedContinuousFunction.continuous.comp continuous_fst⟩

/-- Pullback of a compactly supported function along `Prod.snd`. -/
private noncomputable def sndCC
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y]
    (g : C_c(Y, ℝ)) : C_c(X × Y, ℝ) :=
  CompactlySupportedContinuousMap.continuousMapEquiv
    ⟨fun z => g z.2, g.toBoundedContinuousFunction.continuous.comp continuous_snd⟩

/-- Let `W` and `Z` be compact metric Borel spaces, `Λ` a positive linear functional on
`C_c(W, ℝ)`, `m` a finite measure on `Z`, and `q : W → Z` continuous. If `Q` sends each
`f : C_c(Z, ℝ)` to a function with `Q f = f ∘ q` and `Λ (Q f) = ∫ f ∂m` for all `f`, then `m`
is the pushforward of the Riesz measure of `Λ` under `q`. -/
private lemma eq_map_rieszMeasure_of_integral
    {W Z : Type*} [MetricSpace W] [MetricSpace Z] [CompactSpace W] [CompactSpace Z]
    [MeasurableSpace W] [MeasurableSpace Z] [BorelSpace W] [BorelSpace Z]
    (Λ : C_c(W, ℝ) →ₚ[ℝ] ℝ) (m : Measure Z) [IsFiniteMeasure m]
    (q : W → Z) (hq : Continuous q) (Q : C_c(Z, ℝ) → C_c(W, ℝ))
    (hQ : ∀ f w, Q f w = f (q w)) (h : ∀ f, Λ (Q f) = ∫ z, f z ∂m) :
    m = (RealRMK.rieszMeasure Λ).map q := by
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
  have hfmeas : AEStronglyMeasurable (⇑f) ((RealRMK.rieszMeasure Λ).map q) :=
    f.continuous.aestronglyMeasurable
  rw [integral_map hq.measurable.aemeasurable hfmeas, ← h f,
    ← RealRMK.integral_rieszMeasure Λ (Q f)]
  simp only [hQ]

/-- A positive functional on the product gives a coupling via Riesz representation. -/
private theorem coupling_of_posFunctional
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y] [Nonempty X] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (c : X × Y → ℝ) (hc : Continuous c)
    (Dstar ε : ℝ)
    (Pim : ((X × Y) →ᵇ ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ w, (∀ z, 0 ≤ w z) → 0 ≤ Pim w)
    (hPhi : ∀ d, Pim (PhiLM d) = dualValLM (μ : Measure X) (ν : Measure Y) d)
    (hcost : Pim (mkBCF c hc) ≤ Dstar + ε)
    (hone : Pim 1 = 1) :
    ∃ π : ProbabilityMeasure (X × Y), IsCoupling μ ν π ∧
      (∫ p, c p ∂(π : Measure (X × Y))) ≤ Dstar + ε := by
  let inclusion : C_c(X × Y, ℝ) →ₗ[ℝ] ((X × Y) →ᵇ ℝ) :=
    { toFun := fun g => g.toBoundedContinuousFunction
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let ΛR := PositiveLinearMap.mk₀ (Pim.comp inclusion) fun g hg =>
    hpos _ (CompactlySupportedContinuousMap.le_def.mp hg)
  have hΛR : ∀ g : C_c(X × Y, ℝ), ΛR g = Pim (g.toBoundedContinuousFunction) :=
    fun g => rfl
  set πM : Measure (X × Y) := RealRMK.rieszMeasure ΛR with hπM
  set one_cc : C_c(X × Y, ℝ) :=
    CompactlySupportedContinuousMap.continuousMapEquiv 1 with honecc
  have eBCFone : one_cc.toBoundedContinuousFunction = 1 := by
    apply BoundedContinuousFunction.ext
    intro z
    rfl
  have hmass : πM Set.univ = 1 := by
    have e1 : (∫ _, (1:ℝ) ∂πM) = (πM Set.univ).toReal := by
      rw [integral_const, smul_eq_mul, mul_one, measureReal_def]
    have e2 : (∫ _, (1:ℝ) ∂πM) = ΛR one_cc := by
      have hriesz := RealRMK.integral_rieszMeasure ΛR one_cc
      have e : (fun x : X × Y => one_cc x) = (fun _ => (1:ℝ)) :=
        funext fun z => rfl
      rw [← e]
      exact hriesz
    have h1 : (πM Set.univ).toReal = 1 := by
      rw [← e1, e2, hΛR, eBCFone]
      exact hone
    have hne : πM Set.univ ≠ ∞ := measure_ne_top πM _
    have h := ENNReal.ofReal_toReal hne
    rw [h1, ENNReal.ofReal_one] at h
    exact h.symm
  refine ⟨⟨πM, ⟨hmass⟩⟩, ?_, ?_⟩
  · constructor
    · refine eq_map_rieszMeasure_of_integral ΛR (μ : Measure X) Prod.fst continuous_fst
        fstCC (fun f z => rfl) fun f => ?_
      have eBCF : (fstCC (Y := Y) f).toBoundedContinuousFunction
          = PhiLM (f.toBoundedContinuousFunction, 0) := by
        apply BoundedContinuousFunction.ext
        intro z
        change f z.1 = (PhiLM (f.toBoundedContinuousFunction, 0)) z
        simp [PhiLM_apply]
      rw [hΛR, eBCF, hPhi]
      simp [dualValLM]
    · refine eq_map_rieszMeasure_of_integral ΛR (ν : Measure Y) Prod.snd continuous_snd
        sndCC (fun g z => rfl) fun g => ?_
      have eBCF : (sndCC (X := X) g).toBoundedContinuousFunction
          = PhiLM (0, g.toBoundedContinuousFunction) := by
        apply BoundedContinuousFunction.ext
        intro z
        change g z.2 = (PhiLM (0, g.toBoundedContinuousFunction)) z
        simp [PhiLM_apply]
      rw [hΛR, eBCF, hPhi]
      simp [dualValLM]
  · change (∫ z, c z ∂πM) ≤ Dstar + ε
    set costCC : C_c(X × Y, ℝ) :=
      CompactlySupportedContinuousMap.continuousMapEquiv ⟨c, hc⟩ with hcostCC
    have hriesz : (∫ z, c z ∂πM) = ΛR costCC :=
      RealRMK.integral_rieszMeasure ΛR costCC
    have eBCF : costCC.toBoundedContinuousFunction = mkBCF c hc := by
      apply BoundedContinuousFunction.ext
      intro z
      rfl
    rw [hriesz, hΛR, eBCF]
    exact hcost

/--
**Kantorovich duality on compact metric spaces.** Let $X$ and $Y$ be nonempty compact metric
spaces, each carrying its Borel $\sigma$-algebra, let $\mu$ and $\nu$ be probability measures on
$X$ and $Y$, and let $c : X \times Y \to \mathbb{R}$ be continuous. Then the infimum of
$\int c \, d\pi$ over all couplings $\pi$ of $\mu$ and $\nu$ equals the supremum of
$\int \varphi \, d\mu + \int \psi \, d\nu$ over all pairs of continuous functions
$\varphi : X \to \mathbb{R}$ and $\psi : Y \to \mathbb{R}$ such that
$\varphi(x) + \psi(y) \le c(x, y)$ for all $x \in X$ and $y \in Y$.

Proves `Wanted` entry `kantorovich_duality_compact`.

Source: L. V. Kantorovich, On the Translocation of Masses (1942); English transl. J. Math. Sci. 133
(2006), 1381-1382, DOI 10.1007/S10958-006-0049-2; modern ref C. Villani, Topics in Optimal
Transportation (2003).
-/
theorem kantorovich_duality_compact
    {X Y : Type*}
    [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y]
    [Nonempty X] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (c : X × Y → ℝ) (hc : Continuous c) :
    sInf (primalValues μ ν c) =
    sSup {r : ℝ | ∃ φ : X → ℝ, ∃ ψ : Y → ℝ,
      DualFeasible c φ ψ ∧
      r = (∫ x, φ x ∂(μ : Measure X)) + ∫ y, ψ y ∂(ν : Measure Y)} := by
  have hP : (primalValues μ ν c).Nonempty := primalValues_nonempty μ ν c
  have hD : {r : ℝ | ∃ φ : X → ℝ, ∃ ψ : Y → ℝ,
      DualFeasible c φ ψ ∧
      r = (∫ x, φ x ∂(μ : Measure X)) + ∫ y, ψ y ∂(ν : Measure Y)}.Nonempty :=
    dualValues_nonempty μ ν c hc
  apply le_antisymm
  · have hε : ∀ ε : ℝ, 0 < ε → sInf (primalValues μ ν c) ≤ sSup {r : ℝ |
        ∃ φ : X → ℝ, ∃ ψ : Y → ℝ,
        DualFeasible c φ ψ ∧
        r = (∫ x, φ x ∂(μ : Measure X)) + ∫ y, ψ y ∂(ν : Measure Y)} + ε := by
      intro ε hε
      obtain ⟨Pim, hpos, hPhi, hcost, hone⟩ := exists_posFunctional μ ν c hc ε hε
      obtain ⟨π, hcoup, hle⟩ :=
        coupling_of_posFunctional μ ν c hc _ ε Pim hpos hPhi hcost hone
      have hmem : (∫ p, c p ∂(π : Measure (X × Y))) ∈ primalValues μ ν c :=
        ⟨π, hcoup, rfl⟩
      have hbdd := primal_bddBelow μ ν c hc
      exact le_trans (csInf_le hbdd hmem) hle
    apply le_of_forall_gt_imp_ge_of_dense
    intro b hb
    have h := hε (b - sSup {r : ℝ | ∃ φ : X → ℝ, ∃ ψ : Y → ℝ,
      DualFeasible c φ ψ ∧
      r = (∫ x, φ x ∂(μ : Measure X)) + ∫ y, ψ y ∂(ν : Measure Y)}) (by linarith)
    linarith
  · apply csSup_le hD
    rintro r ⟨φ, ψ, hfeas, rfl⟩
    apply le_csInf hP
    rintro q ⟨π, hπ, rfl⟩
    obtain ⟨hφ, hψ, hle⟩ := hfeas
    exact dual_le_primal_of_isCoupling μ ν c hc φ ψ hφ hψ hle π hπ

end MathlibExt.MeasureTheory.OptimalTransport.KantorovichWanted
end
