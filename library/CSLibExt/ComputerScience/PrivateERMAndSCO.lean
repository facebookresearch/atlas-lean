/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Privacy.Basic
public import CSLibExt.MachineLearning.GeneralizationBounds.FiniteClass
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Tactic.Module
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-!
# Private empirical risk minimization and stochastic convex optimization

The performance measures and well-posedness of the private convex optimization setup:
attained empirical and population minima, integrability and continuity of the risks,
unique Euclidean projection, and the replacement sensitivity of gradient sums.

Sources: R. Bassily, A. Smith and A. Thakurta, "Differentially Private Empirical Risk
Minimization: Efficient Algorithms and Tight Error Bounds", FOCS (2014), arXiv:1405.7085;
R. Bassily, V. Feldman, K. Talwar and A. Thakurta, "Private Stochastic Convex Optimization
with Optimal Rates", NeurIPS (2019), arXiv:1908.09970.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open Cslib.Crypto.Privacy CSLibExt.MachineLearning.GeneralizationBounds
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace CSLibExt.MachineLearning.PrivateConvexOptimization

/-- Expected excess empirical risk for a fixed sample `S`:
`E_{w∼A(S)}[F̂_S(w)] − inf_{v∈W} F̂_S(v)`, where `F̂_S` is the average loss over the `n` examples
of `S` and the expectation is over the mechanism's randomness.
Source: Bassily, Smith and Thakurta, FOCS (2014), arXiv:1405.7085. -/
noncomputable def excessEmpiricalRisk {d n : ℕ} [NeZero n] {Z : Type*}
    [MeasurableSpace Z] {W : Set (EuclideanSpace ℝ (Fin d))}
    (loss : EuclideanSpace ℝ (Fin d) → Z → ℝ) (A : Kernel (Fin n → Z) W)
    [IsMarkovKernel A] (S : Fin n → Z) : ℝ :=
  (∫ w, empiricalRisk loss S (w : EuclideanSpace ℝ (Fin d)) ∂A S) -
    ⨅ w : W, empiricalRisk loss S (w : EuclideanSpace ℝ (Fin d))

/-- Expected excess population risk: `E_{S∼νⁿ} E_{w∼A(S)}[F(w)] − inf_{v∈W} F(v)`, where
`F(v) = E_{z∼ν}[ℓ(v, z)]`, averaging over independent training examples and the mechanism's
randomness. Source: Bassily, Feldman, Talwar and Thakurta, NeurIPS (2019),
arXiv:1908.09970. -/
noncomputable def excessPopulationRisk {d n : ℕ} {Z : Type*} [MeasurableSpace Z]
    {W : Set (EuclideanSpace ℝ (Fin d))} (loss : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (ν : Measure Z) [IsProbabilityMeasure ν] (A : Kernel (Fin n → Z) W)
    [IsMarkovKernel A] : ℝ :=
  (∫ S, (∫ w, risk loss ν (w : EuclideanSpace ℝ (Fin d)) ∂A S)
    ∂Measure.pi (fun _ : Fin n ↦ ν)) -
    ⨅ w : W, risk loss ν (w : EuclideanSpace ℝ (Fin d))

/-- A real function continuous on a compact set `K` of Euclidean space is integrable, as a
function on the subtype `K`, against every finite measure on `K`. -/
private lemma integrable_subtype_of_continuousOn {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f K)
    (μ : Measure K) [IsFiniteMeasure μ] : Integrable (fun w : K ↦ f w) μ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact hf.domRestrict.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- **Private ERM and DP-SCO setup.** Let `W` be a nonempty closed convex set in `d`-dimensional
Euclidean space with `dist u v ≤ D` for all `u, v ∈ W`, and let every loss `w ↦ loss w z` be
convex and `L`-Lipschitz on `W`. For a dataset `S` of `n ≥ 1` points, the empirical risk is the
mean `F̂_S(w) = (1/n) ∑ᵢ loss w (S i)`; for a probability measure `ν` on the data points, the
population risk is `F(w) = ∫ loss w z dν(z)`. Population finiteness is expressed by integrability
at one feasible point and measurable losses at every feasible point; Lipschitzness propagates
integrability. Then `W` is compact, both risks are continuous on `W`, the empirical and population
minima over `W` are attained, and every point of the space has a unique nearest point in `W`
(Euclidean projection is unique).

A private optimization mechanism is a Markov kernel `A` from datasets to `W` that is
`(ε, δ)`-differentially private, with `ε ≥ 0` and `δ ∈ [0, ∞]`: for every two datasets `S, S'`
that are equal or differ in one entry (replacement neighbours) and every measurable set `O` of
outputs, `P(A(S) ∈ O) ≤ exp ε · P(A(S') ∈ O) + δ`. Its expected excess empirical risk on a fixed
dataset `S` is `E_{w∼A(S)}[F̂_S(w)] − min_{v∈W} F̂_S(v)`, and its expected excess population risk
is `E_{S∼νⁿ} E_{w∼A(S)}[F(w)] − min_{v∈W} F(v)`, using both sources of randomness. The
randomized expectations of both risks are integrable, and each minimum is the value of the risk
at an attained minimizer.

For derivative-based algorithms, a fixed rule `g w z`, independent of the remaining dataset,
must give gradients or subgradients with norm at most `L` at every feasible `w`. The norm bound
is explicit also in the gradient case: Lipschitzness on a constrained set alone does not bound an
ambient gradient. At every feasible `w`, the sums `∑ᵢ g w (S i)` over two replacement neighbours
differ in norm by at most `2 * L`. This is a sensitivity bound at one fixed parameter, not by
itself a privacy guarantee for an optimizer.

Compactness, continuity, attained minima, the unique projection, the integrability claims and the
`2 * L` bound are derived here; the Markov-kernel encoding, equal datasets counting as
neighbours, and the explicit gradient-norm bound are this formalization's conventions.

Sources: R. Bassily, A. Smith and A. Thakurta, "Differentially Private Empirical Risk
Minimization: Efficient Algorithms and Tight Error Bounds", FOCS (2014) (not read; unverified);
arXiv:1405.7085v2, Section 1, the problem formulation paragraph (a closed convex set and convex
`L`-Lipschitz losses; there the empirical loss is the sum `∑ᵢ ℓ(θ; dᵢ)`, not the mean, so its
excess empirical risk is `n` times the one above), equation (1) (expected excess empirical risk
over the algorithm's coins) and the differential privacy paragraph (neighbours differ in one
entry); R. Bassily, V. Feldman, K. Talwar and A. Thakurta, "Private Stochastic Convex
Optimization with Optimal Rates", NeurIPS (2019) (not read; unverified); arXiv:1908.09970v1,
Section 2, the notation paragraph (a convex compact parameter set), the definitions of the
empirical loss as the mean `(1/n) ∑ᵢ ℓ(w, zᵢ)` and of the population loss, the stochastic
convex optimization paragraph (expected excess population loss over `S ∼ Dⁿ` and the
algorithm's randomness) and the differential privacy paragraph (datasets differing in exactly one
data point). -/
public theorem private_erm_and_sco_setup {d n : ℕ} [NeZero n] {Z : Type*}
    [MeasurableSpace Z] (W : Set (EuclideanSpace ℝ (Fin d))) (D L : ℝ≥0)
    (loss : EuclideanSpace ℝ (Fin d) → Z → ℝ) (ν : Measure Z) [IsProbabilityMeasure ν]
    (hW : W.Nonempty) (hclosed : IsClosed W) (hconvex : Convex ℝ W)
    (hdiam : ∀ u ∈ W, ∀ v ∈ W, dist u v ≤ D)
    (hloss : ∀ z, ConvexOn ℝ W (fun w ↦ loss w z))
    (hlip : ∀ z, LipschitzOnWith L (fun w ↦ loss w z) W)
    (hmeas : ∀ w ∈ W, Measurable (loss w))
    (hfinite : ∃ w ∈ W, Integrable (loss w) ν)
    (A : Kernel (Fin n → Z) W) [IsMarkovKernel A] (ε : ℝ) (δ : ℝ≥0∞)
    (hε : 0 ≤ ε)
    (hprivate : DifferentiallyPrivate hammingAdj (fun S ↦ A S) ε δ) :
    IsCompact W ∧
    (∀ w ∈ W, Integrable (loss w) ν) ∧
    (∀ S : Fin n → Z, ContinuousOn (empiricalRisk loss S) W) ∧
    ContinuousOn (risk loss ν) W ∧
    (∃ empiricalMin : (Fin n → Z) → W, ∃ populationMin : W,
      (∀ S, IsMinOn (empiricalRisk loss S) W
        (empiricalMin S : EuclideanSpace ℝ (Fin d))) ∧
      IsMinOn (risk loss ν) W (populationMin : EuclideanSpace ℝ (Fin d)) ∧
      (∀ S, Integrable (fun w : W ↦
        empiricalRisk loss S (w : EuclideanSpace ℝ (Fin d))) (A S)) ∧
      (∀ S, Integrable (fun w : W ↦
        risk loss ν (w : EuclideanSpace ℝ (Fin d))) (A S)) ∧
      Integrable (fun S ↦ ∫ w : W, risk loss ν (w : EuclideanSpace ℝ (Fin d)) ∂A S)
        (Measure.pi (fun _ : Fin n ↦ ν)) ∧
      (∀ S, excessEmpiricalRisk loss A S =
        (∫ w : W, empiricalRisk loss S (w : EuclideanSpace ℝ (Fin d)) ∂A S) -
          empiricalRisk loss S (empiricalMin S : EuclideanSpace ℝ (Fin d))) ∧
      excessPopulationRisk loss ν A =
        (∫ S, (∫ w : W, risk loss ν (w : EuclideanSpace ℝ (Fin d)) ∂A S)
          ∂Measure.pi (fun _ : Fin n ↦ ν)) -
          risk loss ν (populationMin : EuclideanSpace ℝ (Fin d))) ∧
    (∀ u : EuclideanSpace ℝ (Fin d), ∃! p : W,
      ∀ v : W, dist u (p : EuclideanSpace ℝ (Fin d)) ≤
        dist u (v : EuclideanSpace ℝ (Fin d))) ∧
    (∀ g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d),
      (∀ w ∈ W, ∀ z, ‖g w z‖ ≤ L) →
      ((∀ w ∈ W, ∀ z, HasGradientAt (fun v ↦ loss v z) (g w z) w) ∨
        (∀ w ∈ W, ∀ z, ∀ v ∈ W, loss w z + ⟪g w z, v - w⟫ ≤ loss v z)) →
      ∀ w ∈ W, ∀ S S' : Fin n → Z, hammingAdj S S' →
        ‖(∑ i, g w (S i)) - ∑ i, g w (S' i)‖ ≤ 2 * (L : ℝ))
    := by
  let : Nonempty W := hW.to_subtype
  have hWc : IsCompact W :=
    Metric.isCompact_of_isClosed_isBounded hclosed
      (Metric.isBounded_iff.mpr ⟨(D : ℝ), fun x hx y hy => hdiam x hx y hy⟩)
  obtain ⟨w₀, hw₀mem, hw₀int⟩ := hfinite
  have hLipNorm : ∀ w ∈ W, ∀ z, ‖loss w z - loss w₀ z‖ ≤ (L : ℝ) * D := by
    intro w hw z
    have h1 := (hlip z).dist_le_mul w hw w₀ hw₀mem
    have h2 : dist w w₀ ≤ (D : ℝ) := hdiam w hw w₀ hw₀mem
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hInt : ∀ w ∈ W, Integrable (loss w) ν := by
    intro w hw
    have hdiff_meas : Measurable (fun z => loss w z - loss w₀ z) :=
      (hmeas w hw).sub (hmeas w₀ hw₀mem)
    have hdiff_int : Integrable (fun z => loss w z - loss w₀ z) ν :=
      Integrable.of_bound hdiff_meas.aestronglyMeasurable ((L : ℝ) * D)
        (Filter.Eventually.of_forall (fun z => hLipNorm w hw z))
    have hsum := hdiff_int.add hw₀int
    have hfun : (fun z => loss w z - loss w₀ z) + loss w₀ = loss w := by
      funext z
      exact sub_add_cancel _ _
    rw [hfun] at hsum
    exact hsum
  have hContEmp : ∀ S : Fin n → Z, ContinuousOn (empiricalRisk loss S) W := by
    intro S
    unfold empiricalRisk
    exact ContinuousOn.const_mul
      (continuousOn_finsetSum Finset.univ (fun i _ => (hlip (S i)).continuousOn)) _
  have hRiskLip : LipschitzOnWith L (risk loss ν) W := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro w hw w' hw'
    have hsub : Integrable (fun z => loss w z - loss w' z) ν :=
      (hInt w hw).sub (hInt w' hw')
    have hEq : risk loss ν w - risk loss ν w' = ∫ z, (loss w z - loss w' z) ∂ν := by
      unfold risk
      rw [← integral_sub (hInt w hw) (hInt w' hw')]
    rw [Real.dist_eq, hEq]
    calc |∫ z, (loss w z - loss w' z) ∂ν|
        = ‖∫ z, (loss w z - loss w' z) ∂ν‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ z, ‖loss w z - loss w' z‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Z, (L : ℝ) * dist w w' ∂ν := by
          refine integral_mono hsub.norm (integrable_const _) ?_
          intro z
          change ‖loss w z - loss w' z‖ ≤ (L : ℝ) * dist w w'
          rw [Real.norm_eq_abs, ← Real.dist_eq]
          exact (hlip z).dist_le_mul w hw w' hw'
      _ = (L : ℝ) * dist w w' := by rw [integral_const, probReal_univ, one_smul]
  have hContRisk : ContinuousOn (risk loss ν) W := hRiskLip.continuousOn
  obtain ⟨empMin, hempMin⟩ : ∃ empMin : (Fin n → Z) → W,
      ∀ S, IsMinOn (empiricalRisk loss S) W (empMin S : EuclideanSpace ℝ (Fin d)) := by
    have heach : ∀ S : Fin n → Z, ∃ p : W,
        IsMinOn (empiricalRisk loss S) W (p : EuclideanSpace ℝ (Fin d)) := by
      intro S
      obtain ⟨x, hxmem, hxmin⟩ := hWc.exists_isMinOn hW (hContEmp S)
      exact ⟨⟨x, hxmem⟩, hxmin⟩
    choose empMin hempMin using heach
    exact ⟨empMin, hempMin⟩
  obtain ⟨popMin, hpopMin⟩ : ∃ popMin : W,
      IsMinOn (risk loss ν) W (popMin : EuclideanSpace ℝ (Fin d)) := by
    obtain ⟨x, hxmem, hxmin⟩ := hWc.exists_isMinOn hW hContRisk
    exact ⟨⟨x, hxmem⟩, hxmin⟩
  have hIntEmp : ∀ S, Integrable
      (fun w : W ↦ empiricalRisk loss S (w : EuclideanSpace ℝ (Fin d))) (A S) :=
    fun S => integrable_subtype_of_continuousOn hWc (hContEmp S) (A S)
  have hIntPop : ∀ S, Integrable
      (fun w : W ↦ risk loss ν (w : EuclideanSpace ℝ (Fin d))) (A S) :=
    fun S => integrable_subtype_of_continuousOn hWc hContRisk (A S)
  have hIntPi : Integrable
      (fun S ↦ ∫ w : W, risk loss ν (w : EuclideanSpace ℝ (Fin d)) ∂A S)
      (Measure.pi (fun _ : Fin n ↦ ν)) := by
    have hcomp := integrable_subtype_of_continuousOn hWc hContRisk
      (A ∘ₘ Measure.pi (fun _ : Fin n ↦ ν))
    rw [Measure.comp_eq_comp_const_apply] at hcomp
    simpa only [Kernel.const_apply] using hcomp.integral_comp
  have hExcessEmp : ∀ S, excessEmpiricalRisk loss A S =
      (∫ w : W, empiricalRisk loss S (w : EuclideanSpace ℝ (Fin d)) ∂A S) -
        empiricalRisk loss S (empMin S : EuclideanSpace ℝ (Fin d)) := by
    intro S
    have hmin : (⨅ w : W, empiricalRisk loss S (w : EuclideanSpace ℝ (Fin d))) =
        empiricalRisk loss S (empMin S : EuclideanSpace ℝ (Fin d)) :=
      (hempMin S).iInf_eq (empMin S).2
    unfold excessEmpiricalRisk
    rw [hmin]
  have hExcessPop : excessPopulationRisk loss ν A =
      (∫ S, (∫ w : W, risk loss ν (w : EuclideanSpace ℝ (Fin d)) ∂A S)
        ∂Measure.pi (fun _ : Fin n ↦ ν)) -
        risk loss ν (popMin : EuclideanSpace ℝ (Fin d)) := by
    have hmin : (⨅ w : W, risk loss ν (w : EuclideanSpace ℝ (Fin d))) =
        risk loss ν (popMin : EuclideanSpace ℝ (Fin d)) :=
      hpopMin.iInf_eq popMin.2
    unfold excessPopulationRisk
    rw [hmin]
  have hProj : ∀ u : EuclideanSpace ℝ (Fin d), ∃! p : W,
      ∀ v : W, dist u (p : EuclideanSpace ℝ (Fin d)) ≤
        dist u (v : EuclideanSpace ℝ (Fin d)) := by
    intro u
    have hcont : ContinuousOn (fun w => dist u w) W :=
      (continuous_const.dist continuous_id).continuousOn
    obtain ⟨x, hxmem, hxmin⟩ := hWc.exists_isMinOn hW hcont
    rw [isMinOn_iff] at hxmin
    refine ⟨⟨x, hxmem⟩, fun v => hxmin _ v.2, ?_⟩
    intro p hp
    have hEq_of_min : ∀ q : W, (∀ v : W, dist u (q : EuclideanSpace ℝ (Fin d)) ≤
        dist u (v : EuclideanSpace ℝ (Fin d))) →
        ‖u - (q : EuclideanSpace ℝ (Fin d))‖ =
          ⨅ w : W, ‖u - (w : EuclideanSpace ℝ (Fin d))‖ := by
      intro q hq
      have hmin : IsMinOn (fun w => ‖u - w‖) W (q : EuclideanSpace ℝ (Fin d)) := by
        rw [isMinOn_iff]
        intro v hv
        have hqv := hq ⟨v, hv⟩
        rw [dist_eq_norm, dist_eq_norm] at hqv
        exact hqv
      exact (hmin.iInf_eq q.2).symm
    have hEqp : ‖u - (p : EuclideanSpace ℝ (Fin d))‖ =
        ⨅ w : W, ‖u - (w : EuclideanSpace ℝ (Fin d))‖ := hEq_of_min p hp
    have hEqx : ‖u - x‖ = ⨅ w : W, ‖u - (w : EuclideanSpace ℝ (Fin d))‖ :=
      hEq_of_min ⟨x, hxmem⟩ (fun v => hxmin _ v.2)
    have hinep := (norm_eq_iInf_iff_real_inner_le_zero hconvex p.2).mp hEqp
    have hinex := (norm_eq_iInf_iff_real_inner_le_zero hconvex hxmem).mp hEqx
    have h1 : ⟪u - (p : EuclideanSpace ℝ (Fin d)), x - (p : EuclideanSpace ℝ (Fin d))⟫ ≤ 0 :=
      hinep x hxmem
    have h2 : ⟪u - x, (p : EuclideanSpace ℝ (Fin d)) - x⟫ ≤ 0 :=
      hinex (p : EuclideanSpace ℝ (Fin d)) p.2
    have hdecomp : ⟪u - x, (p : EuclideanSpace ℝ (Fin d)) - x⟫ =
        ‖(p : EuclideanSpace ℝ (Fin d)) - x‖ ^ 2 -
          ⟪u - (p : EuclideanSpace ℝ (Fin d)), x - (p : EuclideanSpace ℝ (Fin d))⟫ := by
      have hsplit : u - x = (u - (p : EuclideanSpace ℝ (Fin d))) +
          ((p : EuclideanSpace ℝ (Fin d)) - x) := by
        module
      have hneg : (p : EuclideanSpace ℝ (Fin d)) - x =
          -(x - (p : EuclideanSpace ℝ (Fin d))) := (neg_sub _ _).symm
      have e1 : ⟪u - (p : EuclideanSpace ℝ (Fin d)), (p : EuclideanSpace ℝ (Fin d)) - x⟫ =
          -⟪u - (p : EuclideanSpace ℝ (Fin d)), x - (p : EuclideanSpace ℝ (Fin d))⟫ := by
        rw [hneg, inner_neg_right]
      rw [hsplit, inner_add_left, e1, real_inner_self_eq_norm_sq]
      ring
    have hsq_nonpos : ‖(p : EuclideanSpace ℝ (Fin d)) - x‖ ^ 2 ≤ 0 := by
      have hsum := add_le_add h2 h1
      rw [hdecomp] at hsum
      linarith
    have hnorm0 : ‖(p : EuclideanSpace ℝ (Fin d)) - x‖ = 0 := by
      by_contra hne
      have hpos : (0 : ℝ) < ‖(p : EuclideanSpace ℝ (Fin d)) - x‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      rw [pow_two] at hsq_nonpos
      linarith [mul_pos hpos hpos]
    have hval : (p : EuclideanSpace ℝ (Fin d)) = x :=
      sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    exact Subtype.ext hval
  have hSens : ∀ g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d),
      (∀ w ∈ W, ∀ z, ‖g w z‖ ≤ L) →
      ((∀ w ∈ W, ∀ z, HasGradientAt (fun v ↦ loss v z) (g w z) w) ∨
        (∀ w ∈ W, ∀ z, ∀ v ∈ W, loss w z + ⟪g w z, v - w⟫ ≤ loss v z)) →
      ∀ w ∈ W, ∀ S S' : Fin n → Z, hammingAdj S S' →
        ‖(∑ i, g w (S i)) - ∑ i, g w (S' i)‖ ≤ 2 * (L : ℝ) := by
    intro g hg _ w hw S S' hadj
    rcases hadj with rfl | ⟨i₀, hi₀⟩
    · simp only [sub_self, norm_zero]
      positivity
    · have hterm : ∀ j, j ≠ i₀ → g w (S j) - g w (S' j) = 0 := by
        intro j hj
        rw [hi₀ j hj, sub_self]
      have hsum : (∑ i, g w (S i)) - ∑ i, g w (S' i) =
          g w (S i₀) - g w (S' i₀) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ i₀)
          (fun j _ hj => hterm j hj)
      rw [hsum]
      calc ‖g w (S i₀) - g w (S' i₀)‖ ≤ ‖g w (S i₀)‖ + ‖g w (S' i₀)‖ :=
            norm_sub_le _ _
        _ ≤ (L : ℝ) + L := add_le_add (hg w hw (S i₀)) (hg w hw (S' i₀))
        _ = 2 * (L : ℝ) := by ring
  refine ⟨hWc, hInt, hContEmp, hContRisk, ⟨empMin, popMin, ⟨hempMin, hpopMin, hIntEmp,
    hIntPop, hIntPi, hExcessEmp, hExcessPop⟩⟩, hProj, hSens⟩

end CSLibExt.MachineLearning.PrivateConvexOptimization
