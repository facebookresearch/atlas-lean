/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import MathlibExt.MeasureTheory.Measure.PiWithDensity

/-!
# No locally asymptotically unbiased or regular estimators of a nondifferentiable functional

Observe `Y₁, …, Yₙ` i.i.d. from `P θ`, a model on `ℝᵏ` that is differentiable in quadratic mean
at `θ₀` with score `s`, and let `κ : ℝᵏ → ℝ` have one-sided directional derivatives `κdot h` at
`θ₀` in every direction `h`. An estimator sequence `Tₙ` has limit laws `L h` when, for every `h`,
`√n (Tₙ - κ (θ₀ + h / √n))` converges weakly to `L h` under the local parameter `θ₀ + h / √n`.
If `κdot` is not linear, no estimator sequence has limit laws with mean `0`, none has limit laws
that do not depend on `h`, and, for `α ∈ (0, 1)`, none has limit laws that put mass `α` on
`(-∞, 0]` together with a limit law under `θ₀` whose distribution function has a positive
derivative at `0`.

## Main definitions

* `iidSample 𝒴 P θ₀ h n`: the law of an i.i.d. sample of size `n` from `P (θ₀ + h / √n)`.
* `HasLimitLaw 𝒴 P θ₀ κ T h L`: under `iidSample 𝒴 P θ₀ h n`, `√n (T n - κ (θ₀ + h / √n))`
  converges weakly to `L`.

## Main results

* `no_unbiased_or_regular_estimator_of_nondifferentiable_of_dqm`: the impossibility theorem for a
  model that is differentiable in quadratic mean at `θ₀`, whatever its Fisher information.
* `no_unbiased_or_regular_estimator_of_nondifferentiable`: Theorem 2 of Hirano and Porter, under
  their hypotheses, which include a nonsingular Fisher information.

## Implementation notes

The paper's proof of Theorem 2 (Appendix, pp. 1787–1788) uses the nonsingular Fisher information
to pass to the Gaussian shift experiment, in which it represents the limit laws. The proof here
does not pass through that experiment and its randomized estimators, which is why it needs no
condition on the Fisher information.

* Local asymptotic normality: the log likelihood ratio of the sample at `θ₀ + h / √n` against `θ₀`
  is `h ⬝ᵥ Δₙ - E[(h ⬝ᵥ s)²] / 2 + o_P(1)`, with `Δₙ = n^{-1/2} ∑ s(Yᵢ)`. The paper's proof
  (Appendix, p. 1787) takes this step from A. W. van der Vaart, *Asymptotic Statistics* (1998),
  Theorem 7.2; here it is proved from differentiability in quadratic mean. The law of large
  numbers and the central limit theorem it needs come from Mathlib's, for an i.i.d. sequence,
  restricted to the first `n` coordinates.
* The limit experiment: by Prokhorov's theorem the joint laws of `(√n (Tₙ - κ θ₀), Δₙ)` under
  `θ₀` converge along a subsequence to a law `J` whose projections `w ⬝ᵥ Δ` are centered
  Gaussian. A change of measure with the likelihood ratio of the sample, truncated so that the
  singular part of the alternative does no harm, shows that `L h`, shifted by `κdot h`, is the
  first marginal of the tilt `exp (h ⬝ᵥ Δ - E[(h ⬝ᵥ s)²] / 2) • J`.
* In the limit each of the three properties makes `κdot` linear. Differentiate the tilt along
  `t • v` at `t = 0⁺`, and use `κdot (t • v) = t * κdot v` for `t > 0`: for the mean, for the
  bounded test function `arctan` (regular case), and for the distribution function at `0`
  (quantile case, whose limit law at `θ₀` has no atom at `0`).

## References

* [K. Hirano and J. R. Porter, *Impossibility results for nondifferentiable functionals*
  (Theorem 2, p. 1778, and its proof in the Appendix, pp. 1787–1788)][hirano2012impossibility]
-/

open MeasureTheory Filter Topology
open scoped Matrix ENNReal

namespace WantedExt.Economics.NondifferentiableFunctionalImpossibility

/-- The law of an i.i.d. sample of size `n` at the local parameter `θ₀ + h / √n`: the product
measure on `Fin n → 𝒴` of `n` copies of `P (θ₀ + (√n)⁻¹ • h)`, as a probability measure.

Source: [K. Hirano and J. R. Porter, *Impossibility results for nondifferentiable functionals*
(§3.1, model (1) and the local parameters θ₀ + h/√n, p. 1774)][hirano2012impossibility]. -/
@[expose] public noncomputable def iidSample (𝒴 : Type*) [MeasurableSpace 𝒴] {k : ℕ}
    (P : EuclideanSpace ℝ (Fin k) → ProbabilityMeasure 𝒴)
    (θ₀ h : EuclideanSpace ℝ (Fin k)) (n : ℕ) :
    ProbabilityMeasure (Fin n → 𝒴) :=
  ⟨Measure.pi (fun _ : Fin n => (P (θ₀ + (Real.sqrt (n : ℝ))⁻¹ • h) : Measure 𝒴)),
    inferInstance⟩

/-- The estimator sequence `T` has limit law `L` at the local parameter `h`: under
`iidSample 𝒴 P θ₀ h n`, the law of `√n (T n - κ (θ₀ + (√n)⁻¹ • h))` converges to `L` as
`n → ∞` in `ProbabilityMeasure ℝ`, that is, weakly.

Source: [K. Hirano and J. R. Porter, *Impossibility results for nondifferentiable functionals*
(§3.1, display (2), p. 1775)][hirano2012impossibility]. -/
@[expose] public def HasLimitLaw (𝒴 : Type*) [MeasurableSpace 𝒴] {k : ℕ}
    (P : EuclideanSpace ℝ (Fin k) → ProbabilityMeasure 𝒴)
    (θ₀ : EuclideanSpace ℝ (Fin k)) (κ : EuclideanSpace ℝ (Fin k) → ℝ)
    (T : ∀ n, (Fin n → 𝒴) → ℝ) (h : EuclideanSpace ℝ (Fin k))
    (L : ProbabilityMeasure ℝ) : Prop :=
  Tendsto (fun n => (iidSample 𝒴 P θ₀ h n).map
    (fun ω => Real.sqrt (n : ℝ) * (T n ω - κ (θ₀ + (Real.sqrt (n : ℝ))⁻¹ • h))))
    atTop (𝓝 L)

section Proof

open ProbabilityTheory
open scoped NNReal BoundedContinuousFunction

section Sample

private theorem integral_pi_sum {𝒴 : Type*} [MeasurableSpace 𝒴] (μ : Measure 𝒴)
    [IsProbabilityMeasure μ] {f : 𝒴 → ℝ} (hf : Integrable f μ) (n : ℕ) :
    ∫ x, ∑ i, f (x i) ∂(Measure.pi fun _ : Fin n => μ) = n * ∫ y, f y ∂μ := by
  rw [integral_finsetSum _ fun i _ => integrable_comp_eval (μ := fun _ : Fin n => μ) (i := i) hf]
  simp [integral_comp_eval (μ := fun _ : Fin n => μ) hf.aestronglyMeasurable]

private theorem variance_pi_sum {𝒴 : Type*} [MeasurableSpace 𝒴] (μ : Measure 𝒴)
    [IsProbabilityMeasure μ] {f : 𝒴 → ℝ} (hf : MemLp f 2 μ) (n : ℕ) :
    Var[fun x : Fin n → 𝒴 => ∑ i, f (x i); Measure.pi fun _ => μ] = n * Var[f; μ] := by
  have h := variance_sum_pi (μ := fun _ : Fin n => μ) (X := fun _ => f) fun _ => hf
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [← h]
  congr 1
  funext x
  simp

private theorem memLp_pi_sum {𝒴 : Type*} [MeasurableSpace 𝒴] (μ : Measure 𝒴)
    [IsProbabilityMeasure μ] {f : 𝒴 → ℝ} (hf : MemLp f 2 μ) (n : ℕ) :
    MemLp (fun x : Fin n → 𝒴 => ∑ i, f (x i)) 2 (Measure.pi fun _ => μ) := by
  have := memLp_finsetSum' (s := Finset.univ) (fun i _ =>
    hf.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => μ) i))
  convert this using 1
  funext x
  simp [Function.comp_def]

/-- Chebyshev's inequality for an i.i.d. sum. -/
private theorem meas_abs_sum_sub_ge_le {𝒴 : Type*} [MeasurableSpace 𝒴] (μ : Measure 𝒴)
    [IsProbabilityMeasure μ] {f : 𝒴 → ℝ} (hf : MemLp f 2 μ) (n : ℕ) {c : ℝ} (hc : 0 < c) :
    (Measure.pi fun _ : Fin n => μ) {x | c ≤ |∑ i, f (x i) - n * ∫ y, f y ∂μ|} ≤
      ENNReal.ofReal (n * Var[f; μ] / c ^ 2) := by
  have h := meas_ge_le_variance_div_sq (memLp_pi_sum μ hf n) hc
  rwa [integral_pi_sum μ (hf.integrable one_le_two) n, variance_pi_sum μ hf n] at h

/-- Union bound over the coordinates of an i.i.d. sample. -/
private theorem meas_exists_mem_le {𝒴 : Type*} [MeasurableSpace 𝒴] (μ : Measure 𝒴)
    [IsProbabilityMeasure μ] {A : Set 𝒴} (hA : MeasurableSet A) (n : ℕ) :
    (Measure.pi fun _ : Fin n => μ) {x | ∃ i, x i ∈ A} ≤ n * μ A := by
  have : {x : Fin n → 𝒴 | ∃ i, x i ∈ A} = ⋃ i, (fun x : Fin n → 𝒴 => x i) ⁻¹' A := by
    ext; simp
  rw [this]
  refine (measure_iUnion_fintype_le _ _).trans ?_
  simp [(measurePreserving_eval (fun _ : Fin n => μ) _).measure_preimage hA.nullMeasurableSet]

/-- Markov's inequality for an i.i.d. sum of nonnegative terms. -/
private theorem meas_sum_ge_le {𝒴 : Type*} [MeasurableSpace 𝒴] (μ : Measure 𝒴)
    [IsProbabilityMeasure μ] {g : 𝒴 → ℝ} (hg : Integrable g μ) (hg0 : ∀ y, 0 ≤ g y) (n : ℕ)
    {c : ℝ} (hc : 0 < c) :
    (Measure.pi fun _ : Fin n => μ) {x | c ≤ ∑ i, g (x i)} ≤
      ENNReal.ofReal (n * (∫ y, g y ∂μ) / c) := by
  have hint : Integrable (fun x : Fin n → 𝒴 => ∑ i, g (x i)) (Measure.pi fun _ => μ) :=
    integrable_finsetSum _ fun i _ => integrable_comp_eval (μ := fun _ : Fin n => μ) hg
  have h := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun x =>
    Finset.sum_nonneg fun i _ => hg0 (x i)) hint c
  rw [integral_pi_sum μ hg n] at h
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ hc, mul_comm]
  exact h

/-- The first `n` coordinates of an i.i.d. sequence form an i.i.d. sample of size `n`. -/
private theorem infinitePi_map_fin {𝒴 : Type*} [MeasurableSpace 𝒴] (μ : Measure 𝒴)
    [IsProbabilityMeasure μ] (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ => μ).map (fun ω (i : Fin n) => ω i) =
      Measure.pi fun _ : Fin n => μ := by
  have h := (iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ y => y)
    (fun _ => measurable_id)).precomp (g := (Fin.val : Fin n → ℕ)) Fin.val_injective
  rw [h.map_fun_eq_pi_map fun _ => (measurable_pi_apply _).aemeasurable]
  congr 1
  funext i
  exact Measure.infinitePi_map_eval _ _

private theorem identDistrib_infinitePi {𝒴 : Type*} [MeasurableSpace 𝒴] (μ : Measure 𝒴)
    [IsProbabilityMeasure μ] {g : 𝒴 → ℝ} (hgm : Measurable g) (i : ℕ) :
    IdentDistrib (fun ω : ℕ → 𝒴 => g (ω i)) (fun ω => g (ω 0))
      (Measure.infinitePi fun _ => μ) (Measure.infinitePi fun _ => μ) := by
  refine ⟨(hgm.comp (measurable_pi_apply i)).aemeasurable,
    (hgm.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
  change Measure.map (g ∘ fun ω : ℕ → 𝒴 => ω i) _ = Measure.map (g ∘ fun ω : ℕ → 𝒴 => ω 0) _
  rw [← Measure.map_map hgm (measurable_pi_apply i), ← Measure.map_map hgm (measurable_pi_apply 0),
    Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]

private theorem integral_infinitePi_comp {𝒴 : Type*} [MeasurableSpace 𝒴] (μ : Measure 𝒴)
    [IsProbabilityMeasure μ] {g : 𝒴 → ℝ} (hgm : Measurable g) :
    ∫ ω, g (ω 0) ∂(Measure.infinitePi fun _ => μ) = ∫ y, g y ∂μ := by
  rw [← integral_map (measurable_pi_apply 0).aemeasurable hgm.aestronglyMeasurable,
    Measure.infinitePi_map_eval]

/-- The weak law of large numbers for an i.i.d. sample, from Mathlib's strong law. -/
private theorem wlln {𝒴 : Type*} [MeasurableSpace 𝒴] (μ : Measure 𝒴) [IsProbabilityMeasure μ]
    {g : 𝒴 → ℝ} (hgm : Measurable g) (hg : Integrable g μ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => μ)
      {x | ε ≤ |(n : ℝ)⁻¹ * ∑ i, g (x i) - ∫ y, g y ∂μ|}) atTop (𝓝 0) := by
  have hslln := strong_law_ae (fun i (ω : ℕ → 𝒴) => g (ω i))
    (((measurePreserving_eval_infinitePi (fun _ => μ) 0).integrable_comp
      hgm.aestronglyMeasurable).2 hg)
    (fun i j hij => (iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ => g)
      (fun _ => hgm)).indepFun hij) (identDistrib_infinitePi μ hgm)
  refine (tendstoInMeasure_iff_dist.1 (tendstoInMeasure_of_tendsto_ae (fun n =>
    (by fun_prop : Measurable _).aestronglyMeasurable) hslln) ε hε).congr fun n => ?_
  rw [← infinitePi_map_fin μ n, Measure.map_apply (by fun_prop) (by measurability)]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Real.dist_eq, smul_eq_mul,
    integral_infinitePi_comp μ hgm, Fin.sum_univ_eq_sum_range (fun i => g (ω i))]

/-- The centered Gaussian law with variance `v`, as a probability measure. -/
private noncomputable def gaussPM (v : ℝ≥0) : ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 v, inferInstance⟩

/-- The central limit theorem for an i.i.d. sample, from Mathlib's. -/
private theorem tendsto_pi_sum_gaussian {𝒴 : Type*} [MeasurableSpace 𝒴] (μ : Measure 𝒴)
    [IsProbabilityMeasure μ] (Pn : ∀ n : ℕ, ProbabilityMeasure (Fin n → 𝒴))
    (hPn : ∀ n, (Pn n : Measure (Fin n → 𝒴)) = Measure.pi fun _ => μ)
    {f : 𝒴 → ℝ} (hf : Measurable f) (hf2 : Integrable (fun y => f y ^ 2) μ)
    (h0 : ∫ y, f y ∂μ = 0) :
    Tendsto (fun n => (Pn n).map (fun x => (√(n : ℝ))⁻¹ * ∑ i, f (x i))) atTop
      (𝓝 (gaussPM (∫ y, f y ^ 2 ∂μ).toNNReal)) := by
  set P := Measure.infinitePi fun _ : ℕ => μ
  have hmean : ∫ ω, f (ω 0) ∂P = 0 := (integral_infinitePi_comp μ hf).trans h0
  have hvar : Var[fun ω : ℕ → 𝒴 => f (ω 0); P] = ∫ y, f y ^ 2 ∂μ := by
    rw [variance_of_integral_eq_zero (X := fun ω : ℕ → 𝒴 => f (ω 0))
      (hf.comp (measurable_pi_apply 0)).aemeasurable hmean]
    exact integral_infinitePi_comp μ (hf.pow_const 2)
  have hclt := (tendstoInDistribution_inv_sqrt_mul_sum_sub (P := P) (Y := id)
    (X := fun i ω => f (ω i)) (by rw [hvar]; exact HasLaw.id)
    (((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hf2).comp_measurePreserving
      (measurePreserving_eval_infinitePi _ 0))
    (iIndepFun_infinitePi (X := fun _ => f) fun _ => hf) (identDistrib_infinitePi μ hf)).tendsto
  rw [show (⟨(gaussianReal 0 (∫ y, f y ^ 2 ∂μ).toNNReal).map id, inferInstance⟩ :
    ProbabilityMeasure ℝ) = gaussPM (∫ y, f y ^ 2 ∂μ).toNNReal from
    Subtype.ext Measure.map_id] at hclt
  refine hclt.congr fun n => ProbabilityMeasure.toMeasure_injective ?_
  change Measure.map _ P = _
  rw [ProbabilityMeasure.toMeasure_map, hPn, ← infinitePi_map_fin μ n,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext ω
  simp [hmean, Fin.sum_univ_eq_sum_range (fun i => f (ω i))]

end Sample

section OneSample

/-- Density of `Q` with respect to `Q + P₀`. -/
private noncomputable def dQ {𝒴 : Type*} [MeasurableSpace 𝒴] (Q P₀ : Measure 𝒴) (y : 𝒴) : ℝ :=
  (Q.rnDeriv (Q + P₀) y).toReal

/-- Density of `P₀` with respect to `Q + P₀`. -/
private noncomputable def dP {𝒴 : Type*} [MeasurableSpace 𝒴] (Q P₀ : Measure 𝒴) (y : 𝒴) : ℝ :=
  (P₀.rnDeriv (Q + P₀) y).toReal

/-- The remainder of the quadratic-mean expansion `√q = √p (1 + a / 2) + r`. -/
private noncomputable def rem {𝒴 : Type*} [MeasurableSpace 𝒴] (Q P₀ : Measure 𝒴) (a : 𝒴 → ℝ)
    (y : 𝒴) : ℝ :=
  √(dQ Q P₀ y) - √(dP Q P₀ y) - (1 / 2 : ℝ) * a y * √(dP Q P₀ y)

/-- The centered square-root likelihood ratio `ω = 2 (√(q / p) - 1)`, with `q / 0 = 0`. -/
private noncomputable def sqrtLR {𝒴 : Type*} [MeasurableSpace 𝒴] (Q P₀ : Measure 𝒴) (y : 𝒴) : ℝ :=
  2 * (√(dQ Q P₀ y / dP Q P₀ y) - 1)

private theorem measurable_dQ {𝒴 : Type*} [MeasurableSpace 𝒴] (Q P₀ : Measure 𝒴) :
    Measurable (dQ Q P₀) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal

private theorem measurable_dP {𝒴 : Type*} [MeasurableSpace 𝒴] (Q P₀ : Measure 𝒴) :
    Measurable (dP Q P₀) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal

private theorem measurable_sqrtLR {𝒴 : Type*} [MeasurableSpace 𝒴] (Q P₀ : Measure 𝒴) :
    Measurable (sqrtLR Q P₀) := by
  unfold sqrtLR
  exact (((measurable_dQ Q P₀).div (measurable_dP Q P₀)).sqrt.sub_const 1).const_mul 2

private theorem measurable_rem {𝒴 : Type*} [MeasurableSpace 𝒴] (Q P₀ : Measure 𝒴)
    {a : 𝒴 → ℝ} (ha : Measurable a) : Measurable (rem Q P₀ a) := by
  unfold rem
  have h1 := (measurable_dQ Q P₀).sqrt
  have h2 := (measurable_dP Q P₀).sqrt
  fun_prop

private theorem dQ_nonneg {𝒴 : Type*} [MeasurableSpace 𝒴] (Q P₀ : Measure 𝒴) (y : 𝒴) :
    0 ≤ dQ Q P₀ y := ENNReal.toReal_nonneg

private theorem dP_nonneg {𝒴 : Type*} [MeasurableSpace 𝒴] (Q P₀ : Measure 𝒴) (y : 𝒴) :
    0 ≤ dP Q P₀ y := ENNReal.toReal_nonneg

private theorem integrable_dQ {𝒴 : Type*} [MeasurableSpace 𝒴] (Q P₀ : Measure 𝒴)
    [IsFiniteMeasure Q] : Integrable (dQ Q P₀) (Q + P₀) :=
  Measure.integrable_toReal_rnDeriv

private theorem integrable_dP {𝒴 : Type*} [MeasurableSpace 𝒴] (Q P₀ : Measure 𝒴)
    [IsFiniteMeasure P₀] : Integrable (dP Q P₀) (Q + P₀) :=
  Measure.integrable_toReal_rnDeriv

private theorem integral_dQ {𝒴 : Type*} [MeasurableSpace 𝒴] (Q P₀ : Measure 𝒴)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P₀] : ∫ y, dQ Q P₀ y ∂(Q + P₀) = 1 := by
  unfold dQ
  rw [Measure.integral_toReal_rnDeriv (Measure.AbsolutelyContinuous.rfl.add_right _)]
  simp

private theorem integral_dP {𝒴 : Type*} [MeasurableSpace 𝒴] (Q P₀ : Measure 𝒴)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P₀] : ∫ y, dP Q P₀ y ∂(Q + P₀) = 1 := by
  unfold dP
  rw [Measure.integral_toReal_rnDeriv (Measure.AbsolutelyContinuous.rfl.add_right' _)]
  simp

/-- Integrals against `P₀` as integrals against `Q + P₀` with density `p`. -/
private theorem integral_P₀_eq {𝒴 : Type*} [MeasurableSpace 𝒴] (Q P₀ : Measure 𝒴)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P₀] (f : 𝒴 → ℝ) :
    ∫ y, f y ∂P₀ = ∫ y, dP Q P₀ y * f y ∂(Q + P₀) :=
  (integral_toReal_rnDeriv_mul (Measure.AbsolutelyContinuous.rfl.add_right' _)).symm

private theorem integrable_P₀_iff {𝒴 : Type*} [MeasurableSpace 𝒴] (Q P₀ : Measure 𝒴)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P₀] (f : 𝒴 → ℝ) :
    Integrable f P₀ ↔ Integrable (fun y => dP Q P₀ y * f y) (Q + P₀) :=
  (integrable_toReal_rnDeriv_mul_iff (Measure.AbsolutelyContinuous.rfl.add_right' _)).symm

private theorem integrable_sqrt_mul {𝒴 : Type*} [MeasurableSpace 𝒴] (Q P₀ : Measure 𝒴)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P₀] :
    Integrable (fun y => √(dQ Q P₀ y) * √(dP Q P₀ y)) (Q + P₀) := by
  refine ((integrable_dQ Q P₀).add (integrable_dP Q P₀)).mono'
    ((measurable_dQ Q P₀).sqrt.mul (measurable_dP Q P₀).sqrt).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Pi.add_apply]
  have h1 := Real.sq_sqrt (dQ_nonneg Q P₀ y)
  have h2 := Real.sq_sqrt (dP_nonneg Q P₀ y)
  nlinarith [sq_nonneg (√(dQ Q P₀ y) - √(dP Q P₀ y))]

private theorem integrable_sqrt_sub_sq {𝒴 : Type*} [MeasurableSpace 𝒴] (Q P₀ : Measure 𝒴)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P₀] :
    Integrable (fun y => (√(dQ Q P₀ y) - √(dP Q P₀ y)) ^ 2) (Q + P₀) := by
  have h := ((integrable_dQ Q P₀).add (integrable_dP Q P₀)).sub
    ((integrable_sqrt_mul Q P₀).const_mul 2)
  refine h.congr (Eventually.of_forall fun y => ?_)
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [sub_sq, Real.sq_sqrt (dQ_nonneg Q P₀ y), Real.sq_sqrt (dP_nonneg Q P₀ y)]
  ring

/-- `∫ (√q - √p)² = 2 - 2 ∫ √q √p`. -/
private theorem integral_sqrt_sub_sq {𝒴 : Type*} [MeasurableSpace 𝒴] (Q P₀ : Measure 𝒴)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P₀] :
    ∫ y, (√(dQ Q P₀ y) - √(dP Q P₀ y)) ^ 2 ∂(Q + P₀) =
      2 - 2 * ∫ y, √(dQ Q P₀ y) * √(dP Q P₀ y) ∂(Q + P₀) := by
  have h : (fun y => (√(dQ Q P₀ y) - √(dP Q P₀ y)) ^ 2) =
      fun y => dQ Q P₀ y + dP Q P₀ y - 2 * (√(dQ Q P₀ y) * √(dP Q P₀ y)) := by
    funext y
    rw [sub_sq, Real.sq_sqrt (dQ_nonneg Q P₀ y), Real.sq_sqrt (dP_nonneg Q P₀ y)]
    ring
  have hI : Integrable (fun y => dQ Q P₀ y + dP Q P₀ y) (Q + P₀) :=
    (integrable_dQ Q P₀).add (integrable_dP Q P₀)
  rw [h, integral_sub hI ((integrable_sqrt_mul Q P₀).const_mul 2), integral_add (integrable_dQ Q P₀)
    (integrable_dP Q P₀), integral_const_mul, integral_dQ, integral_dP]
  ring

private theorem dP_mul_sqrtLR {𝒴 : Type*} [MeasurableSpace 𝒴] (Q P₀ : Measure 𝒴) (y : 𝒴) :
    dP Q P₀ y * sqrtLR Q P₀ y = 2 * (√(dQ Q P₀ y) * √(dP Q P₀ y) - dP Q P₀ y) := by
  unfold sqrtLR
  rcases (dP_nonneg Q P₀ y).eq_or_lt with h | h
  · rw [← h]; simp
  · rw [Real.sqrt_div' _ h.le]
    have hs : 0 < √(dP Q P₀ y) := Real.sqrt_pos.2 h
    have h2 := Real.mul_self_sqrt h.le
    field_simp
    linear_combination (-√(dQ Q P₀ y)) * h2

/-- `E_{P₀}[ω] = -∫ (√q - √p)²`. -/
private theorem integral_sqrtLR {𝒴 : Type*} [MeasurableSpace 𝒴] (Q P₀ : Measure 𝒴)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P₀] :
    ∫ y, sqrtLR Q P₀ y ∂P₀ = -∫ y, (√(dQ Q P₀ y) - √(dP Q P₀ y)) ^ 2 ∂(Q + P₀) := by
  rw [integral_P₀_eq Q P₀, integral_sqrt_sub_sq]
  simp_rw [dP_mul_sqrtLR]
  rw [integral_const_mul, integral_sub (integrable_sqrt_mul Q P₀) (integrable_dP Q P₀),
    integral_dP]
  ring

private theorem integrable_a_sq_dP {𝒴 : Type*} [MeasurableSpace 𝒴] (Q P₀ : Measure 𝒴)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P₀] {a : 𝒴 → ℝ}
    (ha2 : Integrable (fun y => a y ^ 2) P₀) :
    Integrable (fun y => dP Q P₀ y * a y ^ 2) (Q + P₀) :=
  (integrable_P₀_iff Q P₀ _).1 ha2

private theorem sqrt_sub_eq {𝒴 : Type*} [MeasurableSpace 𝒴] (Q P₀ : Measure 𝒴) (a : 𝒴 → ℝ)
    (y : 𝒴) : √(dQ Q P₀ y) - √(dP Q P₀ y) =
      (1 / 2 : ℝ) * a y * √(dP Q P₀ y) + rem Q P₀ a y := by
  unfold rem; ring

private theorem integrable_rem_sq {𝒴 : Type*} [MeasurableSpace 𝒴] (Q P₀ : Measure 𝒴)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P₀] {a : 𝒴 → ℝ} (ha : Measurable a)
    (ha2 : Integrable (fun y => a y ^ 2) P₀) :
    Integrable (fun y => rem Q P₀ a y ^ 2) (Q + P₀) := by
  refine (((integrable_sqrt_sub_sq Q P₀).const_mul 2).add
    ((integrable_a_sq_dP Q P₀ ha2).const_mul (1 / 2))).mono'
    ((measurable_rem Q P₀ ha).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply]
  have e := sqrt_sub_eq Q P₀ a y
  have hp := Real.sq_sqrt (dP_nonneg Q P₀ y)
  set D := √(dQ Q P₀ y) - √(dP Q P₀ y)
  set x := (1 / 2 : ℝ) * a y * √(dP Q P₀ y) with hx
  have hx2 : x ^ 2 = (1 / 4 : ℝ) * (dP Q P₀ y * a y ^ 2) := by
    rw [hx, mul_pow, mul_pow, hp]; ring
  have : rem Q P₀ a y = D - x := by linarith
  rw [this]
  nlinarith [sq_nonneg (D + x)]

/-- The key pointwise bound `p (c ω - b)² ≤ 4 c² r²` when `c a = b`. -/
private theorem dP_mul_sq_le {𝒴 : Type*} [MeasurableSpace 𝒴] (Q P₀ : Measure 𝒴) {a b : 𝒴 → ℝ}
    {c : ℝ} (hab : ∀ y, c * a y = b y) (y : 𝒴) :
    dP Q P₀ y * (c * sqrtLR Q P₀ y - b y) ^ 2 ≤ 4 * c ^ 2 * rem Q P₀ a y ^ 2 := by
  rcases (dP_nonneg Q P₀ y).eq_or_lt with h | h
  · rw [← h, zero_mul]; positivity
  · have hs : 0 < √(dP Q P₀ y) := Real.sqrt_pos.2 h
    have h2 := Real.sq_sqrt h.le
    have key : √(dP Q P₀ y) * (c * sqrtLR Q P₀ y - b y) = 2 * c * rem Q P₀ a y := by
      unfold sqrtLR rem
      rw [Real.sqrt_div' _ h.le, ← hab y]
      field_simp
    calc dP Q P₀ y * (c * sqrtLR Q P₀ y - b y) ^ 2 =
        (√(dP Q P₀ y) * (c * sqrtLR Q P₀ y - b y)) ^ 2 := by rw [mul_pow, h2]
      _ = 4 * c ^ 2 * rem Q P₀ a y ^ 2 := by rw [key]; ring
      _ ≤ _ := le_rfl

private theorem integrable_sqrtLR_sub_sq {𝒴 : Type*} [MeasurableSpace 𝒴] (Q P₀ : Measure 𝒴)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P₀] {a b : 𝒴 → ℝ} (ha : Measurable a)
    (hb : Measurable b) (ha2 : Integrable (fun y => a y ^ 2) P₀) {c : ℝ}
    (hab : ∀ y, c * a y = b y) :
    Integrable (fun y => (c * sqrtLR Q P₀ y - b y) ^ 2) P₀ := by
  rw [integrable_P₀_iff Q P₀]
  refine ((integrable_rem_sq Q P₀ ha ha2).const_mul (4 * c ^ 2)).mono'
    ((measurable_dP Q P₀).mul (((measurable_sqrtLR Q P₀).const_mul c).sub hb |>.pow_const 2)
      ).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (dP_nonneg Q P₀ y) (sq_nonneg _))]
  exact dP_mul_sq_le Q P₀ hab y

/-- `E_{P₀}[(c ω - b)²] ≤ 4 c² ∫ r²` when `c a = b`. -/
private theorem integral_sqrtLR_sub_sq_le {𝒴 : Type*} [MeasurableSpace 𝒴] (Q P₀ : Measure 𝒴)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P₀] {a b : 𝒴 → ℝ} (ha : Measurable a)
    (hb : Measurable b) (ha2 : Integrable (fun y => a y ^ 2) P₀) {c : ℝ}
    (hab : ∀ y, c * a y = b y) :
    ∫ y, (c * sqrtLR Q P₀ y - b y) ^ 2 ∂P₀ ≤ 4 * c ^ 2 * ∫ y, rem Q P₀ a y ^ 2 ∂(Q + P₀) := by
  rw [integral_P₀_eq Q P₀, ← integral_const_mul]
  refine integral_mono ((integrable_P₀_iff Q P₀ _).1
    (integrable_sqrtLR_sub_sq Q P₀ ha hb ha2 hab)) ((integrable_rem_sq Q P₀ ha ha2).const_mul _)
    fun y => dP_mul_sq_le Q P₀ hab y

/-- Expansion of the squared Hellinger term: `∫ (√q - √p)² ≈ (1/4) E_{P₀}[a²]`. -/
private theorem abs_integral_sqrt_sub_sq_sub_le {𝒴 : Type*} [MeasurableSpace 𝒴]
    (Q P₀ : Measure 𝒴) [IsProbabilityMeasure Q] [IsProbabilityMeasure P₀] {a : 𝒴 → ℝ}
    (ha : Measurable a) (ha2 : Integrable (fun y => a y ^ 2) P₀) {η : ℝ} (hη : 0 < η) :
    |∫ y, (√(dQ Q P₀ y) - √(dP Q P₀ y)) ^ 2 ∂(Q + P₀) - (1 / 4 : ℝ) * ∫ y, a y ^ 2 ∂P₀| ≤
      η / 4 * ∫ y, a y ^ 2 ∂P₀ + (1 + 1 / η) * ∫ y, rem Q P₀ a y ^ 2 ∂(Q + P₀) := by
  set x : 𝒴 → ℝ := fun y => (1 / 2 : ℝ) * a y * √(dP Q P₀ y) with hx
  set r := rem Q P₀ a with hr
  have hxm : Measurable x := (ha.const_mul _).mul (measurable_dP Q P₀).sqrt
  have hx2 : ∀ y, x y ^ 2 = (1 / 4 : ℝ) * (dP Q P₀ y * a y ^ 2) := fun y => by
    simp only [x]; rw [mul_pow, mul_pow, Real.sq_sqrt (dP_nonneg Q P₀ y)]; ring
  have hxi : Integrable (fun y => x y ^ 2) (Q + P₀) :=
    ((integrable_a_sq_dP Q P₀ ha2).const_mul (1 / 4)).congr
      (Eventually.of_forall fun y => (hx2 y).symm)
  have hri := integrable_rem_sq Q P₀ ha ha2
  have hxr : Integrable (fun y => 2 * x y * r y + r y ^ 2) (Q + P₀) := by
    have hrm : Measurable r := measurable_rem Q P₀ ha
    refine ((hxi.add hri).add hri).mono'
      (((hxm.const_mul 2).mul hrm).add (hrm.pow_const 2)).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs]
    have : |2 * x y * r y| ≤ x y ^ 2 + r y ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x y + r y), sq_nonneg (x y - r y)]
    calc |2 * x y * r y + r y ^ 2| ≤ |2 * x y * r y| + |r y ^ 2| := abs_add_le _ _
      _ ≤ x y ^ 2 + r y ^ 2 + r y ^ 2 := by rw [abs_of_nonneg (sq_nonneg (r y))]; linarith
  have hsplit : ∫ y, (√(dQ Q P₀ y) - √(dP Q P₀ y)) ^ 2 ∂(Q + P₀) =
      (1 / 4 : ℝ) * ∫ y, a y ^ 2 ∂P₀ + ∫ y, (2 * x y * r y + r y ^ 2) ∂(Q + P₀) := by
    have e : (fun y => (√(dQ Q P₀ y) - √(dP Q P₀ y)) ^ 2) =
        fun y => x y ^ 2 + (2 * x y * r y + r y ^ 2) := by
      funext y; rw [sqrt_sub_eq Q P₀ a y]; ring
    rw [e, integral_add hxi hxr, integral_P₀_eq Q P₀ (fun y => a y ^ 2)]
    simp_rw [hx2]
    rw [integral_const_mul]
  rw [hsplit, add_sub_cancel_left]
  have hb : ∀ y, |2 * x y * r y + r y ^ 2| ≤ η * x y ^ 2 + (1 + 1 / η) * r y ^ 2 := by
    intro y
    have h1 : |2 * x y * r y| ≤ η * x y ^ 2 + 1 / η * r y ^ 2 := by
      rw [abs_le]
      constructor
      · have := sq_nonneg (η * x y + r y)
        field_simp
        nlinarith
      · have := sq_nonneg (η * x y - r y)
        field_simp
        nlinarith
    calc |2 * x y * r y + r y ^ 2| ≤ |2 * x y * r y| + |r y ^ 2| := abs_add_le _ _
      _ ≤ _ := by rw [abs_of_nonneg (sq_nonneg (r y))]; linarith
  calc |∫ y, (2 * x y * r y + r y ^ 2) ∂(Q + P₀)| ≤
      ∫ y, |2 * x y * r y + r y ^ 2| ∂(Q + P₀) := abs_integral_le_integral_abs
    _ ≤ ∫ y, (η * x y ^ 2 + (1 + 1 / η) * r y ^ 2) ∂(Q + P₀) :=
        integral_mono hxr.abs ((hxi.const_mul _).add (hri.const_mul _)) hb
    _ = η / 4 * ∫ y, a y ^ 2 ∂P₀ + (1 + 1 / η) * ∫ y, rem Q P₀ a y ^ 2 ∂(Q + P₀) := by
        rw [integral_add (hxi.const_mul _) (hri.const_mul _), integral_const_mul,
          integral_const_mul, integral_P₀_eq Q P₀ (fun y => a y ^ 2)]
        simp_rw [hx2]
        rw [integral_const_mul]
        ring

/-- The bound behind the mean-zero property of the score:
`|E_{P₀}[a]| ≤ η + (1/η) ∫ r² + (1/2) E_{P₀}[a²] + 2 ∫ r²`. -/
private theorem abs_integral_le_of_dqm {𝒴 : Type*} [MeasurableSpace 𝒴] (Q P₀ : Measure 𝒴)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P₀] {a : 𝒴 → ℝ} (ha : Measurable a)
    (ha1 : Integrable a P₀) (ha2 : Integrable (fun y => a y ^ 2) P₀) {η : ℝ} (hη : 0 < η) :
    |∫ y, a y ∂P₀| ≤ η + 1 / η * ∫ y, rem Q P₀ a y ^ 2 ∂(Q + P₀) +
      (1 / 2 : ℝ) * ∫ y, a y ^ 2 ∂P₀ + 2 * ∫ y, rem Q P₀ a y ^ 2 ∂(Q + P₀) := by
  set r := rem Q P₀ a with hr
  have hrm : Measurable r := measurable_rem Q P₀ ha
  have hri := integrable_rem_sq Q P₀ ha ha2
  have hrp : Integrable (fun y => r y * √(dP Q P₀ y)) (Q + P₀) := by
    refine (hri.add (integrable_dP Q P₀)).mono' (hrm.mul (measurable_dP Q P₀).sqrt
      ).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, Pi.add_apply]
    have hp := Real.sq_sqrt (dP_nonneg Q P₀ y)
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (r y + √(dP Q P₀ y)),
      sq_nonneg (r y - √(dP Q P₀ y))]
  have hap : Integrable (fun y => dP Q P₀ y * a y) (Q + P₀) := (integrable_P₀_iff Q P₀ _).1 ha1
  have hid : ∀ y, dQ Q P₀ y - dP Q P₀ y = (√(dQ Q P₀ y) - √(dP Q P₀ y)) ^ 2 +
      dP Q P₀ y * a y + 2 * (r y * √(dP Q P₀ y)) := by
    intro y
    have e := sqrt_sub_eq Q P₀ a y
    have hq := Real.sq_sqrt (dQ_nonneg Q P₀ y)
    have hp := Real.sq_sqrt (dP_nonneg Q P₀ y)
    have : r y = √(dQ Q P₀ y) - √(dP Q P₀ y) - (1 / 2 : ℝ) * a y * √(dP Q P₀ y) := by
      simp only [hr]; linarith
    rw [this]
    linear_combination (-1 : ℝ) * hq + (1 + a y) * hp
  have hzero : ∫ y, (dQ Q P₀ y - dP Q P₀ y) ∂(Q + P₀) = 0 := by
    rw [integral_sub (integrable_dQ Q P₀) (integrable_dP Q P₀), integral_dQ, integral_dP,
      sub_self]
  have hsplit : ∫ y, (dQ Q P₀ y - dP Q P₀ y) ∂(Q + P₀) =
      ∫ y, (√(dQ Q P₀ y) - √(dP Q P₀ y)) ^ 2 ∂(Q + P₀) + ∫ y, a y ∂P₀ +
        2 * ∫ y, r y * √(dP Q P₀ y) ∂(Q + P₀) := by
    simp_rw [hid]
    have h1 : Integrable (fun y => (√(dQ Q P₀ y) - √(dP Q P₀ y)) ^ 2 + dP Q P₀ y * a y)
        (Q + P₀) := (integrable_sqrt_sub_sq Q P₀).add hap
    rw [integral_add h1 (hrp.const_mul 2),
      integral_add (integrable_sqrt_sub_sq Q P₀) hap, integral_const_mul,
      ← integral_P₀_eq Q P₀ a]
  have hb1 : |2 * ∫ y, r y * √(dP Q P₀ y) ∂(Q + P₀)| ≤ η + 1 / η * ∫ y, r y ^ 2 ∂(Q + P₀) := by
    have hpt : ∀ y, |2 * (r y * √(dP Q P₀ y))| ≤ η * dP Q P₀ y + 1 / η * r y ^ 2 := by
      intro y
      have hp := Real.sq_sqrt (dP_nonneg Q P₀ y)
      rw [abs_le]
      constructor
      · have := sq_nonneg (η * √(dP Q P₀ y) + r y)
        field_simp
        nlinarith
      · have := sq_nonneg (η * √(dP Q P₀ y) - r y)
        field_simp
        nlinarith
    calc |2 * ∫ y, r y * √(dP Q P₀ y) ∂(Q + P₀)| = |∫ y, 2 * (r y * √(dP Q P₀ y)) ∂(Q + P₀)| := by
          rw [integral_const_mul]
      _ ≤ ∫ y, |2 * (r y * √(dP Q P₀ y))| ∂(Q + P₀) := abs_integral_le_integral_abs
      _ ≤ ∫ y, (η * dP Q P₀ y + 1 / η * r y ^ 2) ∂(Q + P₀) :=
          integral_mono (hrp.const_mul 2).abs (((integrable_dP Q P₀).const_mul η).add
            (hri.const_mul _)) hpt
      _ = η + 1 / η * ∫ y, r y ^ 2 ∂(Q + P₀) := by
          rw [integral_add ((integrable_dP Q P₀).const_mul η) (hri.const_mul _),
            integral_const_mul, integral_const_mul, integral_dP, mul_one]
  have hb2 : ∫ y, (√(dQ Q P₀ y) - √(dP Q P₀ y)) ^ 2 ∂(Q + P₀) ≤
      (1 / 2 : ℝ) * ∫ y, a y ^ 2 ∂P₀ + 2 * ∫ y, r y ^ 2 ∂(Q + P₀) := by
    have h := abs_integral_sqrt_sub_sq_sub_le Q P₀ ha ha2 one_pos
    have hnn : 0 ≤ ∫ y, a y ^ 2 ∂P₀ := integral_nonneg fun y => sq_nonneg _
    have := (abs_le.1 h).2
    simp only [div_one] at this
    linarith
  have hnn : 0 ≤ ∫ y, (√(dQ Q P₀ y) - √(dP Q P₀ y)) ^ 2 ∂(Q + P₀) :=
    integral_nonneg fun y => sq_nonneg _
  rw [hsplit] at hzero
  have : ∫ y, a y ∂P₀ = -(∫ y, (√(dQ Q P₀ y) - √(dP Q P₀ y)) ^ 2 ∂(Q + P₀)) -
      2 * ∫ y, r y * √(dP Q P₀ y) ∂(Q + P₀) := by linarith
  rw [this]
  calc |-(∫ y, (√(dQ Q P₀ y) - √(dP Q P₀ y)) ^ 2 ∂(Q + P₀)) -
        2 * ∫ y, r y * √(dP Q P₀ y) ∂(Q + P₀)| ≤
      |∫ y, (√(dQ Q P₀ y) - √(dP Q P₀ y)) ^ 2 ∂(Q + P₀)| +
        |2 * ∫ y, r y * √(dP Q P₀ y) ∂(Q + P₀)| := by
        rw [← abs_neg (∫ y, (√(dQ Q P₀ y) - √(dP Q P₀ y)) ^ 2 ∂(Q + P₀))]
        exact abs_sub _ _
    _ ≤ _ := by rw [abs_of_nonneg hnn]; linarith

private theorem dP_mul_sqrtLR_sq_le {𝒴 : Type*} [MeasurableSpace 𝒴] (Q P₀ : Measure 𝒴) (y : 𝒴) :
    dP Q P₀ y * sqrtLR Q P₀ y ^ 2 ≤ 4 * (√(dQ Q P₀ y) - √(dP Q P₀ y)) ^ 2 := by
  have h := dP_mul_sq_le Q P₀ (a := fun _ => 0) (b := fun _ => 0) (c := 1) (fun y => by simp) y
  simp only [one_mul, sub_zero, one_pow, mul_one] at h
  refine h.trans_eq ?_
  unfold rem; ring

private theorem integrable_sqrtLR_sq {𝒴 : Type*} [MeasurableSpace 𝒴] (Q P₀ : Measure 𝒴)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P₀] :
    Integrable (fun y => sqrtLR Q P₀ y ^ 2) P₀ := by
  rw [integrable_P₀_iff Q P₀]
  refine ((integrable_sqrt_sub_sq Q P₀).const_mul 4).mono'
    ((measurable_dP Q P₀).mul ((measurable_sqrtLR Q P₀).pow_const 2)).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (dP_nonneg Q P₀ y) (sq_nonneg _))]
  exact dP_mul_sqrtLR_sq_le Q P₀ y

private theorem memLp_sqrtLR {𝒴 : Type*} [MeasurableSpace 𝒴] (Q P₀ : Measure 𝒴)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P₀] : MemLp (sqrtLR Q P₀) 2 P₀ :=
  (memLp_two_iff_integrable_sq (measurable_sqrtLR Q P₀).aestronglyMeasurable).2
    (integrable_sqrtLR_sq Q P₀)

/-- The likelihood ratio `q / p` is `(1 + ω / 2)²`. -/
private theorem div_eq_one_add_sqrtLR_sq {𝒴 : Type*} [MeasurableSpace 𝒴] (Q P₀ : Measure 𝒴)
    (y : 𝒴) : dQ Q P₀ y / dP Q P₀ y = (1 + sqrtLR Q P₀ y / 2) ^ 2 := by
  unfold sqrtLR
  rw [show 1 + 2 * (√(dQ Q P₀ y / dP Q P₀ y) - 1) / 2 = √(dQ Q P₀ y / dP Q P₀ y) by ring,
    Real.sq_sqrt (div_nonneg (dQ_nonneg Q P₀ y) (dP_nonneg Q P₀ y))]

end OneSample

section Helpers

/-- The DQM remainder integral `∫ r_u²` at the increment `u`. -/
private noncomputable def dqmInt {k : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    (P : EuclideanSpace ℝ (Fin k) → ProbabilityMeasure 𝒴) (θ₀ : EuclideanSpace ℝ (Fin k))
    (s : 𝒴 → EuclideanSpace ℝ (Fin k)) (u : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∫ y, rem (P (θ₀ + u) : Measure 𝒴) (P θ₀ : Measure 𝒴) (fun y => dotProduct u (s y)) y ^ 2
    ∂((P (θ₀ + u) : Measure 𝒴) + (P θ₀ : Measure 𝒴))

private theorem measurable_dot {k : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    {s : 𝒴 → EuclideanSpace ℝ (Fin k)} (hs : Measurable s) (h : EuclideanSpace ℝ (Fin k)) :
    Measurable (fun y => dotProduct h (s y)) := by
  unfold dotProduct
  refine Finset.measurable_sum _ fun i _ => measurable_const.mul ?_
  exact (PiLp.continuous_apply 2 _ i).measurable.comp hs

private theorem integrable_dot_sq {k : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴] (μ : Measure 𝒴)
    {s : 𝒴 → EuclideanSpace ℝ (Fin k)}
    (hInt : ∀ i j : Fin k, Integrable (fun y => (s y) i * (s y) j) μ)
    (h : EuclideanSpace ℝ (Fin k)) : Integrable (fun y => dotProduct h (s y) ^ 2) μ := by
  have : (fun y => dotProduct h (s y) ^ 2) =
      fun y => ∑ i, ∑ j, (h i * h j) * ((s y) i * (s y) j) := by
    funext y
    simp only [dotProduct, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [this]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hInt i j).const_mul _

private theorem memLp_dot {k : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴] (μ : Measure 𝒴)
    {s : 𝒴 → EuclideanSpace ℝ (Fin k)} (hs : Measurable s)
    (hInt : ∀ i j : Fin k, Integrable (fun y => (s y) i * (s y) j) μ)
    (h : EuclideanSpace ℝ (Fin k)) : MemLp (fun y => dotProduct h (s y)) 2 μ :=
  (memLp_two_iff_integrable_sq (measurable_dot hs h).aestronglyMeasurable).2
    (integrable_dot_sq μ hInt h)

private theorem dot_smul_left {k : ℕ} (c : ℝ) (h x : EuclideanSpace ℝ (Fin k)) :
    dotProduct (c • h) x = c * dotProduct h x := by
  simp [dotProduct, Finset.mul_sum, mul_assoc]

private theorem tendsto_zero_of_le_ofReal {a : ℕ → ℝ≥0∞} {b : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 0)) (hab : ∀ᶠ n in atTop, a n ≤ ENNReal.ofReal (b n)) :
    Tendsto a atTop (𝓝 0) := by
  have : Tendsto (fun n => ENNReal.ofReal (b n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hb
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds this
    (Eventually.of_forall fun _ => zero_le) hab

private theorem tendsto_zero_of_le_add {a b c : ℕ → ℝ≥0∞} (hb : Tendsto b atTop (𝓝 0))
    (hc : Tendsto c atTop (𝓝 0)) (h : ∀ᶠ n in atTop, a n ≤ b n + c n) :
    Tendsto a atTop (𝓝 0) := by
  have : Tendsto (fun n => b n + c n) atTop (𝓝 0) := by simpa using hb.add hc
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds this
    (Eventually.of_forall fun _ => zero_le) h

/-- Markov's inequality on squares. -/
private theorem meas_le_sq_div {𝒴 : Type*} [MeasurableSpace 𝒴] (μ : Measure 𝒴)
    [IsFiniteMeasure μ] {Y : 𝒴 → ℝ} (hY : Integrable (fun y => Y y ^ 2) μ) {c : ℝ}
    (hc : 0 < c) : μ {y | c ≤ |Y y|} ≤ ENNReal.ofReal ((∫ y, Y y ^ 2 ∂μ) / c ^ 2) := by
  have hset : {y | c ≤ |Y y|} = {y | c ^ 2 ≤ Y y ^ 2} := by
    ext y
    simp only [Set.mem_ofPred_eq]
    rw [← sq_abs (Y y)]
    exact (pow_le_pow_iff_left₀ hc.le (abs_nonneg _) two_ne_zero).symm
  have h := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun y => sq_nonneg (Y y))
    hY (c ^ 2)
  rw [hset, ← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact h

/-- The tail bound `n P(c √n ≤ |X|) → 0` for a square-integrable `X`. -/
private theorem tendsto_mul_meas_tail {𝒴 : Type*} [MeasurableSpace 𝒴] (μ : Measure 𝒴)
    [IsFiniteMeasure μ] {X : 𝒴 → ℝ} (hXm : Measurable X) (hX : Integrable (fun y => X y ^ 2) μ)
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (n : ℝ≥0∞) * μ {y | c * √(n : ℝ) ≤ |X y|}) atTop (𝓝 0) := by
  set g : ℕ → 𝒴 → ℝ := fun n => {y | c * √(n : ℝ) ≤ |X y|}.indicator (fun y => X y ^ 2)
  have hmeas : ∀ n : ℕ, MeasurableSet {y | c * √(n : ℝ) ≤ |X y|} := fun n =>
    measurableSet_le measurable_const hXm.abs
  have hg : Tendsto (fun n => ∫ y, g n y ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := μ) (fun y => X y ^ 2)
      (F := g) (f := fun _ => 0)
      (fun n => (hX.indicator (hmeas n)).aestronglyMeasurable) hX
      (fun n => Eventually.of_forall fun y => by
        simp only [g]
        rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun y _ => sq_nonneg (X y)) y)]
        exact Set.indicator_le_self' (fun y _ => sq_nonneg (X y)) y)
      (Eventually.of_forall fun y => by
        refine tendsto_const_nhds.congr' ?_
        have ht : Tendsto (fun n : ℕ => c * √(n : ℝ)) atTop atTop :=
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
        filter_upwards [ht.eventually (eventually_gt_atTop |X y|)] with n hn
        simp only [g]
        rw [Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq, not_le]; exact hn)])
    simpa using h
  have hbound : ∀ n : ℕ, (n : ℝ≥0∞) * μ {y | c * √(n : ℝ) ≤ |X y|} ≤
      ENNReal.ofReal ((∫ y, g n y ∂μ) / c ^ 2) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := g n)
      (Eventually.of_forall fun y => Set.indicator_nonneg (fun y _ => sq_nonneg (X y)) y)
      (hX.indicator (hmeas n)) (c ^ 2 * n)
    have hsub : {y | c * √(n : ℝ) ≤ |X y|} ⊆ {y | c ^ 2 * n ≤ g n y} := by
      intro y hy
      simp only [Set.mem_ofPred_eq, g] at hy ⊢
      rw [Set.indicator_of_mem (by simpa using hy)]
      rw [← sq_abs (X y)]
      calc c ^ 2 * n = (c * √(n : ℝ)) ^ 2 := by rw [mul_pow, Real.sq_sqrt hn'.le]
        _ ≤ |X y| ^ 2 := pow_le_pow_left₀ (by positivity) hy 2
    have h2 : c ^ 2 * n * μ.real {y | c * √(n : ℝ) ≤ |X y|} ≤ ∫ y, g n y ∂μ :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by positivity)).trans h
    rw [← ofReal_measureReal, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul n.cast_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ (by positivity)]
    linarith
  exact tendsto_zero_of_le_ofReal (by simpa using hg.div_const (c ^ 2))
    (Eventually.of_forall hbound)

private theorem abs_two_log_sub_le {x : ℝ} (hx : |x| ≤ 1) :
    |2 * Real.log (1 + x / 2) - x + x ^ 2 / 4| ≤ |x| ^ 3 / 2 := by
  have hx2 : |-x / 2| < 1 := by rw [abs_div, abs_neg]; norm_num; linarith
  have h := Real.abs_log_sub_add_sum_range_le hx2 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
    Nat.cast_one] at h
  rw [show (1 : ℝ) - -x / 2 = 1 + x / 2 by ring] at h
  have hax : |-x / 2| = |x| / 2 := by rw [abs_div, abs_neg]; norm_num
  rw [hax] at h
  have hden : 1 / 2 ≤ 1 - |x| / 2 := by linarith
  have hnum : 0 ≤ (|x| / 2) ^ (2 + 1) := by positivity
  have h' : (|x| / 2) ^ (2 + 1) / (1 - |x| / 2) ≤ |x| ^ 3 / 4 := by
    rw [div_le_iff₀ (by linarith)]
    have : (|x| / 2) ^ (2 + 1) = |x| ^ 3 / 8 := by ring
    rw [this]
    nlinarith [pow_nonneg (abs_nonneg x) 3]
  have e : 2 * Real.log (1 + x / 2) - x + x ^ 2 / 4 =
      2 * ((-x / 2) ^ (0 + 1) / (0 + 1) + (-x / 2) ^ (1 + 1) / (1 + 1) +
        Real.log (1 + x / 2)) := by ring
  rw [e, abs_mul, abs_two]
  linarith

private theorem withDensity_ofReal_dQ {𝒴 : Type*} [MeasurableSpace 𝒴] (Q P₀ : Measure 𝒴)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P₀] :
    (Q + P₀).withDensity (fun y => ENNReal.ofReal (dQ Q P₀ y)) = Q := by
  have hac : Q ≪ Q + P₀ := Measure.AbsolutelyContinuous.rfl.add_right _
  conv_rhs => rw [← Measure.withDensity_rnDeriv_eq Q (Q + P₀) hac]
  refine withDensity_congr_ae ?_
  filter_upwards [Measure.rnDeriv_lt_top Q (Q + P₀)] with y hy
  exact ENNReal.ofReal_toReal hy.ne

private theorem withDensity_ofReal_dP {𝒴 : Type*} [MeasurableSpace 𝒴] (Q P₀ : Measure 𝒴)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P₀] :
    (Q + P₀).withDensity (fun y => ENNReal.ofReal (dP Q P₀ y)) = P₀ := by
  have hac : P₀ ≪ Q + P₀ := Measure.AbsolutelyContinuous.rfl.add_right' _
  conv_rhs => rw [← Measure.withDensity_rnDeriv_eq P₀ (Q + P₀) hac]
  refine withDensity_congr_ae ?_
  filter_upwards [Measure.rnDeriv_lt_top P₀ (Q + P₀)] with y hy
  exact ENNReal.ofReal_toReal hy.ne

/-- The product likelihood ratio is a sub-density of the product alternative:
`∫ W F dP₀ⁿ ≤ ∫ F dQⁿ` for `W = ∏ (q/p)(xᵢ)` and every `F ≥ 0`. -/
private theorem lintegral_mul_prod_le {𝒴 : Type*} [MeasurableSpace 𝒴] (Q P₀ : Measure 𝒴)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P₀] (n : ℕ)
    {F : (Fin n → 𝒴) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, ENNReal.ofReal (∏ i, dQ Q P₀ (x i) / dP Q P₀ (x i)) * F x
      ∂(Measure.pi fun _ : Fin n => P₀) ≤ ∫⁻ x, F x ∂(Measure.pi fun _ : Fin n => Q) := by
  set ν := Q + P₀
  set q' : 𝒴 → ℝ≥0∞ := fun y => ENNReal.ofReal (dQ Q P₀ y)
  set p' : 𝒴 → ℝ≥0∞ := fun y => ENNReal.ofReal (dP Q P₀ y)
  have hq' : Measurable q' := (measurable_dQ Q P₀).ennreal_ofReal
  have hp' : Measurable p' := (measurable_dP Q P₀).ennreal_ofReal
  have : SigmaFinite (ν.withDensity q') := by
    rw [withDensity_ofReal_dQ]; infer_instance
  have : SigmaFinite (ν.withDensity p') := by
    rw [withDensity_ofReal_dP]; infer_instance
  have hQn : (Measure.pi fun _ : Fin n => Q) =
      (Measure.pi fun _ : Fin n => ν).withDensity (fun x => ∏ i, q' (x i)) := by
    rw [← Measure.pi_withDensity (μ := fun _ => ν) fun _ => hq', withDensity_ofReal_dQ]
  have hPn : (Measure.pi fun _ : Fin n => P₀) =
      (Measure.pi fun _ : Fin n => ν).withDensity (fun x => ∏ i, p' (x i)) := by
    rw [← Measure.pi_withDensity (μ := fun _ => ν) fun _ => hp', withDensity_ofReal_dP]
  have hmq : Measurable fun x : Fin n → 𝒴 => ∏ i, q' (x i) :=
    Finset.measurable_prod _ fun i _ => hq'.comp (measurable_pi_apply i)
  have hmp : Measurable fun x : Fin n → 𝒴 => ∏ i, p' (x i) :=
    Finset.measurable_prod _ fun i _ => hp'.comp (measurable_pi_apply i)
  rw [hQn, hPn, lintegral_withDensity_eq_lintegral_mul _ hmq hF,
    lintegral_withDensity_eq_lintegral_mul _ hmp]
  · refine lintegral_mono fun x => ?_
    simp only [Pi.mul_apply]
    rw [← mul_assoc]
    refine mul_le_mul_left ?_ _
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ =>
      div_nonneg (dQ_nonneg Q P₀ _) (dP_nonneg Q P₀ _)), ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun i _ => ?_
    simp only [p', q']
    rw [← ENNReal.ofReal_mul (dP_nonneg Q P₀ _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases (dP_nonneg Q P₀ (x i)).eq_or_lt with h | h
    · rw [← h, zero_mul]; exact dQ_nonneg Q P₀ _
    · rw [mul_div_cancel₀ _ h.ne']
  · exact (Measurable.ennreal_ofReal (Finset.measurable_prod _ fun i _ =>
      ((measurable_dQ Q P₀).div (measurable_dP Q P₀)).comp (measurable_pi_apply i))).mul hF

private theorem measurable_Delta {k : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    {s : 𝒴 → EuclideanSpace ℝ (Fin k)} (hs : Measurable s) (n : ℕ) :
    Measurable (fun x : Fin n → 𝒴 => (√(n : ℝ))⁻¹ • ∑ i, s (x i)) := by
  have : ∀ i : Fin n, Measurable fun x : Fin n → 𝒴 => s (x i) := fun i =>
    hs.comp (measurable_pi_apply i)
  fun_prop

private theorem dot_Delta {k : ℕ} {𝒴 : Type*} (s : 𝒴 → EuclideanSpace ℝ (Fin k))
    (h : EuclideanSpace ℝ (Fin k)) {n : ℕ} (x : Fin n → 𝒴) :
    dotProduct h ((√(n : ℝ))⁻¹ • ∑ i, s (x i) : EuclideanSpace ℝ (Fin k)) =
      (√(n : ℝ))⁻¹ * ∑ i, dotProduct h (s (x i)) := by
  simp [dotProduct_sum, dotProduct_smul]

/-- Prokhorov: a subsequence of joint laws with a convergent first marginal and a tight second
marginal converges. -/
private theorem joint_limit {X Y : Type*}
    [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : ℕ → ProbabilityMeasure (X × Y)) {ν : ProbabilityMeasure X}
    (h₁ : Tendsto (fun n => (μ n).map Prod.fst) atTop (𝓝 ν))
    (h₂ : IsTightMeasureSet (Set.range fun n => (μ n : Measure (X × Y)).map Prod.snd)) :
    ∃ (π : ProbabilityMeasure (X × Y)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (μ ∘ φ) atTop (𝓝 π) := by
  have ht : IsTightMeasureSet (Set.range fun n => (μ n : Measure (X × Y))) := by
    apply IsTightMeasureSet.prodMk
    · have h : IsTightMeasureSet
          (Set.range fun n => (((μ n).map Prod.fst : ProbabilityMeasure X) : Measure X)) := by
        simpa [Set.range] using isTightMeasureSet_of_isCompact_closure
          (h₁.isCompact_insert_range.closure_of_subset (Set.subset_insert _ _))
      simpa [← Set.range_comp, Function.comp_def, Measure.fst] using h
    · simpa [← Set.range_comp, Function.comp_def, Measure.snd] using h₂
  have hc : IsCompact (closure (Set.range μ)) := isCompact_closure_of_isTightMeasureSet (by
    simpa [Set.range] using ht)
  obtain ⟨π, _, φ, hφ, hπ⟩ := hc.tendsto_subseq (fun n => subset_closure (Set.mem_range_self n))
  exact ⟨π, φ, hφ, hπ⟩

private theorem tendsto_sqrt_inv_nhdsGT : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop), ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact inv_pos.2 (Real.sqrt_pos.2 (by exact_mod_cast hn))

private theorem tendsto_shift {k : ℕ} (θ₀ : EuclideanSpace ℝ (Fin k))
    (κ κdot : EuclideanSpace ℝ (Fin k) → ℝ)
    (hdir : ∀ h : EuclideanSpace ℝ (Fin k),
      Tendsto (fun t : ℝ => (κ (θ₀ + t • h) - κ θ₀) / t) (𝓝[>] 0) (𝓝 (κdot h)))
    (h : EuclideanSpace ℝ (Fin k)) :
    Tendsto (fun n : ℕ => √(n : ℝ) * (κ (θ₀ + (√(n : ℝ))⁻¹ • h) - κ θ₀)) atTop
      (𝓝 (κdot h)) := by
  refine ((hdir h).comp tendsto_sqrt_inv_nhdsGT).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp, div_inv_eq_mul]
  ring

/-- Under the local alternative `θ₀ + h/√n`, `√n (Tₙ - κ(θ₀))` converges to the limit law shifted
by `κdot h`. -/
private theorem tendsto_law_S {k : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    (P : EuclideanSpace ℝ (Fin k) → ProbabilityMeasure 𝒴) (θ₀ : EuclideanSpace ℝ (Fin k))
    (κ κdot : EuclideanSpace ℝ (Fin k) → ℝ)
    (hdir : ∀ h : EuclideanSpace ℝ (Fin k),
      Tendsto (fun t : ℝ => (κ (θ₀ + t • h) - κ θ₀) / t) (𝓝[>] 0) (𝓝 (κdot h)))
    (T : ∀ n, (Fin n → 𝒴) → ℝ) (hT : ∀ n, Measurable (T n)) (h : EuclideanSpace ℝ (Fin k))
    (L : ProbabilityMeasure ℝ) (hL : HasLimitLaw 𝒴 P θ₀ κ T h L) :
    Tendsto (fun n => (iidSample 𝒴 P θ₀ h n).map (fun ω => √(n : ℝ) * (T n ω - κ θ₀))) atTop
      (𝓝 (L.map (fun x => x + κdot h))) := by
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro t
  have hL' := ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 hL t
  set c : ℕ → ℝ := fun n => √(n : ℝ) * (κ (θ₀ + (√(n : ℝ))⁻¹ • h) - κ θ₀) with hc
  have hcl := tendsto_shift θ₀ κ κdot hdir h
  have hexp : Tendsto (fun n => Complex.exp (↑(inner ℝ (c n) t) * Complex.I)) atTop
      (𝓝 (Complex.exp (↑(inner ℝ (κdot h) t) * Complex.I))) := by
    have hcont : Continuous fun a : ℝ => Complex.exp (↑(inner ℝ a t) * Complex.I) := by
      fun_prop
    exact (hcont.tendsto _).comp hcl
  have hlim := hL'.mul hexp
  rw [ProbabilityMeasure.toMeasure_map, charFun_map_add_const] at *
  refine hlim.congr fun n => ?_
  have hZm : Measurable fun ω : Fin n → 𝒴 =>
      √(n : ℝ) * (T n ω - κ (θ₀ + (√(n : ℝ))⁻¹ • h)) := (hT n).sub_const _ |>.const_mul _
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map, ← charFun_map_add_const,
    Measure.map_map (measurable_add_const _) hZm]
  congr 2
  funext ω
  simp only [Function.comp, hc]
  ring

private theorem abs_min_mul_sub_le {a c k : ℝ} (ha : 0 < a) (hc : 0 < c) (hk : 0 ≤ k) :
    |min (a * c) k - min a k| ≤ k * |c - 1| := by
  have hk1 : k * (c - 1) ≤ k * |c - 1| := mul_le_mul_of_nonneg_left (le_abs_self _) hk
  have hk2 : k * (1 - c) ≤ k * |c - 1| :=
    mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact le_abs_self _) hk
  rcases le_total a k with h1 | h1 <;> rcases le_total (a * c) k with h2 | h2
  · rw [min_eq_left h1, min_eq_left h2, abs_le]
    constructor <;> rcases le_total c 1 with h3 | h3 <;>
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3), mul_nonneg ha.le (sub_nonneg.2 h3)]
  · rw [min_eq_left h1, min_eq_right h2, abs_le]
    constructor <;> rcases le_total c 1 with h3 | h3 <;>
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3), mul_nonneg ha.le (sub_nonneg.2 h3)]
  · rw [min_eq_right h1, min_eq_left h2, abs_le]
    constructor <;> rcases le_total c 1 with h3 | h3 <;>
      nlinarith [mul_nonneg (sub_nonneg.2 h1) hc.le, mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3)]
  · rw [min_eq_right h1, min_eq_right h2, sub_self, abs_zero]; positivity

private theorem abs_min_exp_add_sub_le (x v : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    |min (Real.exp (x + v)) k - min (Real.exp x) k| ≤ k * |Real.exp v - 1| := by
  rw [Real.exp_add]
  exact abs_min_mul_sub_le (Real.exp_pos x) (Real.exp_pos v) hk

/-- Bounded convergence in probability implies convergence in `L¹`. -/
private theorem tendsto_integral_abs_of_bdd {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, ProbabilityMeasure (Ω n)) (X : ∀ n, Ω n → ℝ) (hX : ∀ n, Measurable (X n))
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ n x, |X n x| ≤ C)
    (hconv : ∀ δ : ℝ, 0 < δ → Tendsto (fun n => (μ n : Measure (Ω n)) {x | δ ≤ |X n x|}) atTop
      (𝓝 0)) :
    Tendsto (fun n => ∫ x, |X n x| ∂(μ n : Measure (Ω n))) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < ε / 2 := half_pos hε
  have hreal : Tendsto (fun n => (μ n : Measure (Ω n)).real {x | ε / 2 ≤ |X n x|}) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hconv (ε / 2) hδ)
    simpa only [Function.comp_def, ENNReal.toReal_zero, measureReal_def] using this
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hreal (ε / (2 * (C + 1))) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hm := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hm
  have hset : MeasurableSet {x | ε / 2 ≤ |X n x|} := measurableSet_le measurable_const (hX n).abs
  have hpt : ∀ x, |X n x| ≤ ε / 2 + C * {x | ε / 2 ≤ |X n x|}.indicator 1 x := by
    intro x
    by_cases hx : ε / 2 ≤ |X n x|
    · rw [Set.indicator_of_mem hx]; simp only [Pi.one_apply, mul_one]; linarith [hC n x]
    · rw [Set.indicator_of_notMem hx]; simp only [mul_zero, add_zero]; linarith [not_le.1 hx]
  have hind : Integrable (fun x => {x | ε / 2 ≤ |X n x|}.indicator (1 : Ω n → ℝ) x)
      (μ n : Measure (Ω n)) := (integrable_const (1 : ℝ)).indicator hset
  have hint : Integrable (fun x => ε / 2 + C * {x | ε / 2 ≤ |X n x|}.indicator 1 x)
      (μ n : Measure (Ω n)) := (integrable_const _).add (hind.const_mul C)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  calc ∫ x, |X n x| ∂(μ n : Measure (Ω n)) ≤
      ∫ x, (ε / 2 + C * {x | ε / 2 ≤ |X n x|}.indicator 1 x) ∂(μ n : Measure (Ω n)) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hint
          (Eventually.of_forall hpt)
    _ = ε / 2 + C * (μ n : Measure (Ω n)).real {x | ε / 2 ≤ |X n x|} := by
        rw [integral_add (integrable_const _) (hind.const_mul C), integral_const_mul,
          integral_indicator_one hset]
        simp
    _ < ε := by
        have : C * (μ n : Measure (Ω n)).real {x | ε / 2 ≤ |X n x|} ≤ C * (ε / (2 * (C + 1))) :=
          mul_le_mul_of_nonneg_left hm.le hC0
        have h2 : C * (ε / (2 * (C + 1))) < ε / 2 := by
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith

/-- **Change of measure.** If `W` is a sub-density of `Q n` with respect to `P₀ n`, `W > 0` with
`P₀ n`-probability tending to one and `log W - a(D) → 0` in `P₀ n`-probability, then every
truncated tilt of a joint limit `J` of `(S, D)` under `P₀ n` is dominated by the limit law `ν` of
`S` under `Q n`. -/
private theorem tilt_le {k : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P₀ Q : ∀ n, ProbabilityMeasure (Ω n)) (S : ∀ n, Ω n → ℝ) (hS : ∀ n, Measurable (S n))
    (D : ∀ n, Ω n → EuclideanSpace ℝ (Fin k)) (hD : ∀ n, Measurable (D n))
    (W : ∀ n, Ω n → ℝ) (hWm : ∀ n, Measurable (W n)) (hW0 : ∀ n x, 0 ≤ W n x)
    (hweight : ∀ n (F : Ω n → ℝ≥0∞), Measurable F →
      ∫⁻ x, ENNReal.ofReal (W n x) * F x ∂(P₀ n : Measure (Ω n)) ≤
        ∫⁻ x, F x ∂(Q n : Measure (Ω n)))
    (a : EuclideanSpace ℝ (Fin k) → ℝ) (ha : Continuous a)
    (hpos : Tendsto (fun n => (P₀ n : Measure (Ω n)) {x | W n x ≤ 0}) atTop (𝓝 0))
    (hlan : ∀ η : ℝ, 0 < η → Tendsto (fun n => (P₀ n : Measure (Ω n))
      {x | η ≤ |Real.log (W n x) - a (D n x)|}) atTop (𝓝 0))
    (J : ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin k))) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hJ : Tendsto (fun m => (P₀ (φ m)).map (fun x => (S (φ m) x, D (φ m) x))) atTop (𝓝 J))
    (ν : ProbabilityMeasure ℝ) (hν : Tendsto (fun n => (Q n).map (S n)) atTop (𝓝 ν))
    (f : ℝ →ᵇ ℝ) (hf : 0 ≤ f) {K : ℝ} (hK : 0 ≤ K) :
    ∫ z, min (Real.exp (a z.2)) K * f z.1 ∂(J : Measure (ℝ × EuclideanSpace ℝ (Fin k))) ≤
      ∫ x, f x ∂(ν : Measure ℝ) := by
  have hf0 : ∀ x, 0 ≤ f x := fun x => hf x
  have hfb : ∀ x, f x ≤ ‖f‖ := fun x => (le_abs_self _).trans (f.norm_coe_le_norm x)
  set X : ∀ n, Ω n → ℝ := fun n x => min (W n x) K - min (Real.exp (a (D n x))) K with hX
  have hXm : ∀ n, Measurable (X n) := fun n =>
    ((hWm n).min measurable_const).sub ((ha.measurable.comp (hD n)).exp.min measurable_const)
  have hXb : ∀ n x, |X n x| ≤ K := by
    intro n x
    have h1 : 0 ≤ min (W n x) K := le_min (hW0 n x) hK
    have h2 : 0 ≤ min (Real.exp (a (D n x))) K := le_min (Real.exp_pos _).le hK
    rw [abs_le]
    constructor <;> linarith [min_le_right (W n x) K, min_le_right (Real.exp (a (D n x))) K]
  -- convergence in probability of the truncated difference
  have hXp : ∀ δ : ℝ, 0 < δ → Tendsto (fun n => (P₀ n : Measure (Ω n)) {x | δ ≤ |X n x|})
      atTop (𝓝 0) := by
    intro δ hδ
    set η := min 1 (δ / (2 * (K + 1))) with hη
    have hη0 : 0 < η := lt_min one_pos (by positivity)
    refine tendsto_zero_of_le_add hpos (hlan η hη0) (Eventually.of_forall fun n => ?_)
    refine (measure_mono fun x hx => ?_).trans (measure_union_le _ _)
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hx hc
    obtain ⟨hc1, hc2⟩ := hc
    set v := Real.log (W n x) - a (D n x)
    have hWe : W n x = Real.exp (a (D n x) + v) := by
      rw [show a (D n x) + v = Real.log (W n x) by simp only [v]; ring, Real.exp_log hc1]
    have hv1 : |v| ≤ 1 := hc2.le.trans (min_le_left _ _)
    have hb := abs_min_exp_add_sub_le (a (D n x)) v hK
    rw [← hWe] at hb
    have he := Real.abs_exp_sub_one_le hv1
    have hηK : 2 * K * η < δ := by
      have : η ≤ δ / (2 * (K + 1)) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at this
      nlinarith
    have : |X n x| ≤ K * (2 * |v|) := hb.trans (mul_le_mul_of_nonneg_left he hK)
    nlinarith [abs_nonneg v]
  have hL1 := tendsto_integral_abs_of_bdd P₀ X hXm hK hXb hXp
  -- the three integrals
  set A : ℕ → ℝ := fun n => ∫ x, min (W n x) K * f (S n x) ∂(P₀ n : Measure (Ω n)) with hA
  set B : ℕ → ℝ := fun n => ∫ x, f x ∂((Q n).map (S n) : Measure ℝ) with hB
  set Cc : ℕ → ℝ := fun n => ∫ x, min (Real.exp (a (D n x))) K * f (S n x)
    ∂(P₀ n : Measure (Ω n)) with hCc
  have hAB : ∀ n, A n ≤ B n := by
    intro n
    have hint : Integrable (fun x => f (S n x)) (Q n : Measure (Ω n)) :=
      Integrable.of_bound (f.continuous.measurable.comp (hS n)).aestronglyMeasurable ‖f‖
        (Eventually.of_forall fun x => f.norm_coe_le_norm _)
    have hB' : B n = ∫ x, f (S n x) ∂(Q n : Measure (Ω n)) := by
      simp only [hB, ProbabilityMeasure.toMeasure_map]
      rw [integral_map (hS n).aemeasurable f.continuous.aestronglyMeasurable]
    rw [hB']
    change ∫ x, min (W n x) K * f (S n x) ∂(P₀ n : Measure (Ω n)) ≤ _
    have hmeasA : Measurable fun x => min (W n x) K * f (S n x) :=
      ((hWm n).min measurable_const).mul (f.continuous.measurable.comp (hS n))
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x =>
      mul_nonneg (le_min (hW0 n x) hK) (hf0 _)) hmeasA.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => hf0 _)
        hint.aestronglyMeasurable]
    have hfin : ∫⁻ x, ENNReal.ofReal (f (S n x)) ∂(Q n : Measure (Ω n)) ≠ ∞ := by
      refine ne_top_of_le_ne_top (b := ∫⁻ _, ENNReal.ofReal ‖f‖ ∂(Q n : Measure (Ω n))) ?_
        (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hfb (S n x)))
      simp
    refine ENNReal.toReal_mono hfin ?_
    calc ∫⁻ x, ENNReal.ofReal (min (W n x) K * f (S n x)) ∂(P₀ n : Measure (Ω n)) ≤
        ∫⁻ x, ENNReal.ofReal (W n x) * ENNReal.ofReal (f (S n x)) ∂(P₀ n : Measure (Ω n)) := by
          refine lintegral_mono fun x => ?_
          rw [← ENNReal.ofReal_mul (hW0 n x)]
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (min_le_left _ _) (hf0 _))
      _ ≤ _ := hweight n _ (f.continuous.measurable.comp (hS n)).ennreal_ofReal
  have hAC : Tendsto (fun n => A n - Cc n) atTop (𝓝 0) := by
    have hbound : ∀ n, |A n - Cc n| ≤ ‖f‖ * ∫ x, |X n x| ∂(P₀ n : Measure (Ω n)) := by
      intro n
      have hi1 : Integrable (fun x => min (W n x) K * f (S n x)) (P₀ n : Measure (Ω n)) :=
        Integrable.of_bound (((hWm n).min measurable_const).mul
          (f.continuous.measurable.comp (hS n))).aestronglyMeasurable (K * ‖f‖)
          (Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_min (hW0 n x) hK),
              abs_of_nonneg (hf0 _)]
            exact mul_le_mul (min_le_right _ _) (hfb _) (hf0 _) hK)
      have hi2 : Integrable (fun x => min (Real.exp (a (D n x))) K * f (S n x))
          (P₀ n : Measure (Ω n)) :=
        Integrable.of_bound (((ha.measurable.comp (hD n)).exp.min measurable_const).mul
          (f.continuous.measurable.comp (hS n))).aestronglyMeasurable (K * ‖f‖)
          (Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_min (Real.exp_pos _).le hK),
              abs_of_nonneg (hf0 _)]
            exact mul_le_mul (min_le_right _ _) (hfb _) (hf0 _) hK)
      have hiX : Integrable (fun x => |X n x|) (P₀ n : Measure (Ω n)) :=
        Integrable.of_bound (hXm n).abs.aestronglyMeasurable K
          (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_abs]; exact hXb n x)
      change |∫ x, min (W n x) K * f (S n x) ∂(P₀ n : Measure (Ω n)) -
        ∫ x, min (Real.exp (a (D n x))) K * f (S n x) ∂(P₀ n : Measure (Ω n))| ≤ _
      rw [← integral_sub hi1 hi2, ← integral_const_mul]
      refine (abs_integral_le_integral_abs).trans (integral_mono (hi1.sub hi2).abs
        (hiX.const_mul _) fun x => ?_)
      simp only [hX]
      rw [← sub_mul, abs_mul, mul_comm, abs_of_nonneg (hf0 _)]
      exact mul_le_mul_of_nonneg_right (hfb _) (abs_nonneg _)
    have h0 : Tendsto (fun n => ‖f‖ * ∫ x, |X n x| ∂(P₀ n : Measure (Ω n))) atTop (𝓝 0) := by
      simpa using hL1.const_mul ‖f‖
    exact squeeze_zero_norm (fun n => (Real.norm_eq_abs _).le.trans (hbound n)) h0
  -- the bounded continuous test function of the joint limit
  set g : ℝ × EuclideanSpace ℝ (Fin k) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z => min (Real.exp (a z.2)) K * f z.1)
    (((ha.comp continuous_snd).rexp.min continuous_const).mul (f.continuous.comp continuous_fst))
    (K * ‖f‖) (fun z => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_min (Real.exp_pos _).le hK),
        abs_of_nonneg (hf0 _)]
      exact mul_le_mul (min_le_right _ _) (hfb _) (hf0 _) hK) with hg
  have hC : Tendsto (fun m => Cc (φ m)) atTop
      (𝓝 (∫ z, min (Real.exp (a z.2)) K * f z.1
        ∂(J : Measure (ℝ × EuclideanSpace ℝ (Fin k))))) := by
    have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hJ) g
    refine h.congr fun m => ?_
    simp only [ProbabilityMeasure.toMeasure_map, hCc, hg,
      BoundedContinuousFunction.coe_ofNormedAddCommGroup]
    rw [integral_map ((hS _).prodMk (hD _)).aemeasurable (by
      exact (((ha.comp continuous_snd).rexp.min continuous_const).mul
        (f.continuous.comp continuous_fst)).aestronglyMeasurable)]
  have hB : Tendsto (fun m => B (φ m)) atTop (𝓝 (∫ x, f x ∂(ν : Measure ℝ))) :=
    ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hν) f).comp hφ.tendsto_atTop
  have hA' : Tendsto (fun m => A (φ m)) atTop
      (𝓝 (∫ z, min (Real.exp (a z.2)) K * f z.1
        ∂(J : Measure (ℝ × EuclideanSpace ℝ (Fin k))))) := by
    have := hC.add (hAC.comp hφ.tendsto_atTop)
    simp only [add_zero, Function.comp_def] at this
    exact this.congr fun m => by ring
  exact le_of_tendsto_of_tendsto' hA' hB fun m => hAB (φ m)

/-- Two probability measures on `ℝ` agree if one dominates the other on nonnegative bounded
continuous functions. -/
private theorem eq_of_forall_integral_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ∀ f : ℝ →ᵇ ℝ, 0 ≤ f → ∫ x, f x ∂μ ≤ ∫ x, f x ∂ν) : μ = ν :=
  ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => tendsto_nhds_unique
    (BoundedContinuousFunction.tendsto_integral_of_forall_integral_le_liminf_integral
      (μs := fun _ : ℕ => ν) (L := atTop) (fun g hg => by simpa using h g hg) f)
    tendsto_const_nhds

private theorem iidSample_zero {k : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    (P : EuclideanSpace ℝ (Fin k) → ProbabilityMeasure 𝒴) (θ₀ : EuclideanSpace ℝ (Fin k))
    (n : ℕ) :
    (iidSample 𝒴 P θ₀ 0 n : Measure (Fin n → 𝒴)) = Measure.pi fun _ => (P θ₀ : Measure 𝒴) := by
  simp [iidSample]

end Helpers

section DQM

variable {k : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    (P : EuclideanSpace ℝ (Fin k) → ProbabilityMeasure 𝒴) (θ₀ : EuclideanSpace ℝ (Fin k))
    (s : 𝒴 → EuclideanSpace ℝ (Fin k)) (hs : Measurable s)
    (hInt : ∀ i j : Fin k, Integrable (fun y => (s y) i * (s y) j) (P θ₀ : Measure 𝒴))
    (hDQM : Tendsto (fun h : EuclideanSpace ℝ (Fin k) =>
      (∫⁻ y, ENNReal.ofReal (rem (P (θ₀ + h) : Measure 𝒴) (P θ₀ : Measure 𝒴)
        (fun y => dotProduct h (s y)) y ^ 2) ∂((P (θ₀ + h) : Measure 𝒴) + (P θ₀ : Measure 𝒴)))
        / ENNReal.ofReal (‖h‖ ^ 2)) (𝓝[≠] 0) (𝓝 0))
include hs hInt hDQM

/-- The DQM hypothesis as an eventual bound `∫ r_u² ≤ ε ‖u‖²`. -/
private theorem dqm_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin k)), dqmInt P θ₀ s u ≤ ε * ‖u‖ ^ 2 := by
  filter_upwards [hDQM.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε)),
    self_mem_nhdsWithin] with u hu hu0
  have hu0' : u ≠ 0 := hu0
  have hpos : 0 < ‖u‖ ^ 2 := by positivity
  have hri := integrable_rem_sq (P (θ₀ + u) : Measure 𝒴) (P θ₀ : Measure 𝒴)
    (measurable_dot hs u) (integrable_dot_sq _ hInt u)
  rw [← ofReal_integral_eq_lintegral_ofReal hri (Eventually.of_forall fun _ => sq_nonneg _),
    ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.2 hpos).ne') (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul hε.le, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hu
  exact hu.le

/-- Along the local parameters `h / √n`, the DQM remainder is `o(1 / n)`. -/
private theorem tendsto_mul_dqmInt (h : EuclideanSpace ℝ (Fin k)) :
    Tendsto (fun n : ℕ => (n : ℝ) * dqmInt P θ₀ s ((√(n : ℝ))⁻¹ • h)) atTop (𝓝 0) := by
  have hnn : ∀ n : ℕ, 0 ≤ (n : ℝ) * dqmInt P θ₀ s ((√(n : ℝ))⁻¹ • h) := fun n =>
    mul_nonneg n.cast_nonneg (integral_nonneg fun _ => sq_nonneg _)
  rcases eq_or_ne h 0 with rfl | hh
  · have : dqmInt P θ₀ s 0 = 0 := by
      unfold dqmInt rem dQ dP
      simp
    simp [this]
  have hu : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹ • h) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      simpa using this.smul_const h
    · filter_upwards [eventually_gt_atTop 0] with n hn
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, smul_eq_zero, inv_eq_zero, not_or]
      exact ⟨by positivity, hh⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hh2 : 0 < ‖h‖ ^ 2 := by positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hu.eventually (dqm_eventually P θ₀ s hs hInt hDQM
    (ε := ε / (2 * ‖h‖ ^ 2)) (by positivity)))
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  have hb := hN n (le_of_max_le_left hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn n)]
  have hnorm : ‖(√(n : ℝ))⁻¹ • h‖ ^ 2 = ‖h‖ ^ 2 / n := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt n.cast_nonneg]
    ring
  rw [hnorm] at hb
  calc (n : ℝ) * dqmInt P θ₀ s ((√(n : ℝ))⁻¹ • h) ≤ n * (ε / (2 * ‖h‖ ^ 2) * (‖h‖ ^ 2 / n)) :=
        mul_le_mul_of_nonneg_left hb n.cast_nonneg
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

/-- Differentiability in quadratic mean forces the score to have mean zero. -/
private theorem integral_dot_score (v : EuclideanSpace ℝ (Fin k)) :
    ∫ y, dotProduct v (s y) ∂(P θ₀ : Measure 𝒴) = 0 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  set m := ∫ y, dotProduct v (s y) ∂(P θ₀ : Measure 𝒴) with hm
  set σ2 := ∫ y, dotProduct v (s y) ^ 2 ∂(P θ₀ : Measure 𝒴) with hσ2
  have hσ0 : 0 ≤ σ2 := integral_nonneg fun _ => sq_nonneg _
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have key : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → |m| ≤ 5 * δ := by
    intro δ hδ hδ1
    have hε : 0 < δ ^ 2 / (‖v‖ ^ 2 + 1) := by positivity
    have hsm : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
        simpa using this.smul_const v
      · filter_upwards [self_mem_nhdsWithin] with t ht
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, smul_eq_zero, not_or]
        exact ⟨(Set.mem_Ioi.1 ht).ne', hv⟩
    have hev := hsm.eventually (dqm_eventually P θ₀ s hs hInt hDQM hε)
    have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≤ min 1 (δ / (σ2 + 1)) :=
      (nhdsWithin_le_nhds (Iic_mem_nhds (lt_min one_pos (by positivity))))
    obtain ⟨t, ht1, ht2, ht3⟩ := (hev.and (hsmall.and self_mem_nhdsWithin)).exists
    have ht : 0 < t := ht3
    have htle1 : t ≤ 1 := ht2.trans (min_le_left _ _)
    have htσ : t * σ2 ≤ δ := by
      have : t ≤ δ / (σ2 + 1) := ht2.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at this
      nlinarith
    set u := t • v with hu
    have hD : dqmInt P θ₀ s u ≤ δ ^ 2 * t ^ 2 := by
      refine ht1.trans ?_
      rw [hu, norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_pow]
      have : δ ^ 2 / (‖v‖ ^ 2 + 1) * ‖v‖ ^ 2 ≤ δ ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg δ]
      nlinarith [sq_nonneg t]
    have hD0 : 0 ≤ dqmInt P θ₀ s u := integral_nonneg fun _ => sq_nonneg _
    have hb := abs_integral_le_of_dqm (P (θ₀ + u) : Measure 𝒴) (P θ₀ : Measure 𝒴)
      (measurable_dot hs u) ((memLp_dot _ hs hInt u).integrable one_le_two)
      (integrable_dot_sq _ hInt u) (η := δ * t) (by positivity)
    have hau : ∀ y, dotProduct u (s y) = t * dotProduct v (s y) := fun y => dot_smul_left t v _
    have e1 : ∫ y, dotProduct u (s y) ∂(P θ₀ : Measure 𝒴) = t * m := by
      simp_rw [hau]; rw [integral_const_mul]
    have e2 : ∫ y, dotProduct u (s y) ^ 2 ∂(P θ₀ : Measure 𝒴) = t ^ 2 * σ2 := by
      simp_rw [hau, mul_pow]; rw [integral_const_mul]
    rw [e1, e2, abs_mul, abs_of_pos ht] at hb
    change t * |m| ≤ δ * t + 1 / (δ * t) * dqmInt P θ₀ s u + 1 / 2 * (t ^ 2 * σ2) +
      2 * dqmInt P θ₀ s u at hb
    have h1 : 1 / (δ * t) * dqmInt P θ₀ s u ≤ δ * t := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      nlinarith
    have hdt : δ * t ≤ 1 := by nlinarith
    have hdt0 : 0 ≤ δ * t := by positivity
    have hsq : δ ^ 2 * t ^ 2 ≤ δ * t := by nlinarith
    have h2 : 2 * dqmInt P θ₀ s u ≤ 2 * (δ * t) := by linarith
    have h3 : 1 / 2 * (t ^ 2 * σ2) ≤ δ * t := by nlinarith
    have : t * |m| ≤ t * (5 * δ) := by nlinarith
    exact le_of_mul_le_mul_left this ht
  by_contra hne
  have hpos : 0 < |m| := abs_pos.2 hne
  have := key (min 1 (|m| / 10)) (lt_min one_pos (by positivity)) (min_le_left _ _)
  have := min_le_right 1 (|m| / 10)
  linarith

/-- `E_{θ₀}[(√n ωₙ - h·s)²] → 0`. -/
private theorem tendsto_lan_sq (h : EuclideanSpace ℝ (Fin k)) :
    Tendsto (fun n : ℕ => ∫ y, (√(n : ℝ) * sqrtLR (P (θ₀ + (√(n : ℝ))⁻¹ • h) : Measure 𝒴)
      (P θ₀ : Measure 𝒴) y - dotProduct h (s y)) ^ 2 ∂(P θ₀ : Measure 𝒴)) atTop (𝓝 0) := by
  have hT := (tendsto_mul_dqmInt P θ₀ s hs hInt hDQM h).const_mul 4
  rw [mul_zero] at hT
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT
    (Eventually.of_forall fun n => integral_nonneg fun _ => sq_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hab : ∀ y, √(n : ℝ) * dotProduct ((√(n : ℝ))⁻¹ • h) (s y) = dotProduct h (s y) := by
    intro y
    rw [dot_smul_left, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 hn').ne', one_mul]
  have := integral_sqrtLR_sub_sq_le (P (θ₀ + (√(n : ℝ))⁻¹ • h) : Measure 𝒴) (P θ₀ : Measure 𝒴)
    (measurable_dot hs _) (measurable_dot hs h) (integrable_dot_sq _ hInt _) hab
  rw [Real.sq_sqrt hn'.le] at this
  calc _ ≤ _ := this
    _ = 4 * ((n : ℝ) * dqmInt P θ₀ s ((√(n : ℝ))⁻¹ • h)) := by unfold dqmInt; ring

/-- `n E_{θ₀}[ωₙ] → -σ²/4`. -/
private theorem tendsto_lan_mean (h : EuclideanSpace ℝ (Fin k)) :
    Tendsto (fun n : ℕ => (n : ℝ) * ∫ y, sqrtLR (P (θ₀ + (√(n : ℝ))⁻¹ • h) : Measure 𝒴)
      (P θ₀ : Measure 𝒴) y ∂(P θ₀ : Measure 𝒴)) atTop
      (𝓝 (-(1 / 4 : ℝ) * ∫ y, dotProduct h (s y) ^ 2 ∂(P θ₀ : Measure 𝒴))) := by
  set σ2 := ∫ y, dotProduct h (s y) ^ 2 ∂(P θ₀ : Measure 𝒴) with hσ2
  have hσ0 : 0 ≤ σ2 := integral_nonneg fun _ => sq_nonneg _
  have hD := tendsto_mul_dqmInt P θ₀ s hs hInt hDQM h
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η := ε / (σ2 + 1) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hD (ε / (2 * (1 + 1 / η))) (by positivity)
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hDn := hN n (le_of_max_le_left hn)
  rw [Real.dist_eq, sub_zero] at hDn
  set u := (√(n : ℝ))⁻¹ • h with hu
  have hb := abs_integral_sqrt_sub_sq_sub_le (P (θ₀ + u) : Measure 𝒴) (P θ₀ : Measure 𝒴)
    (measurable_dot hs u) (integrable_dot_sq _ hInt u) hη0
  have hσu : ∫ y, dotProduct u (s y) ^ 2 ∂(P θ₀ : Measure 𝒴) = σ2 / n := by
    simp_rw [hu, dot_smul_left, mul_pow]
    rw [integral_const_mul, inv_pow, Real.sq_sqrt hn0.le, ← hσ2]
    field_simp
  rw [hσu] at hb
  rw [integral_sqrtLR, Real.dist_eq]
  change |(n : ℝ) * -(∫ y, (√(dQ (P (θ₀ + u) : Measure 𝒴) (P θ₀ : Measure 𝒴) y) -
    √(dP (P (θ₀ + u) : Measure 𝒴) (P θ₀ : Measure 𝒴) y)) ^ 2 ∂((P (θ₀ + u) : Measure 𝒴) +
      (P θ₀ : Measure 𝒴))) - -(1 / 4) * σ2| < ε
  set H := ∫ y, (√(dQ (P (θ₀ + u) : Measure 𝒴) (P θ₀ : Measure 𝒴) y) -
    √(dP (P (θ₀ + u) : Measure 𝒴) (P θ₀ : Measure 𝒴) y)) ^ 2 ∂((P (θ₀ + u) : Measure 𝒴) +
      (P θ₀ : Measure 𝒴))
  have hdq : dqmInt P θ₀ s u = ∫ y, rem (P (θ₀ + u) : Measure 𝒴) (P θ₀ : Measure 𝒴)
      (fun y => dotProduct u (s y)) y ^ 2 ∂((P (θ₀ + u) : Measure 𝒴) + (P θ₀ : Measure 𝒴)) :=
    rfl
  rw [← hdq] at hb
  have hD0 : 0 ≤ dqmInt P θ₀ s u := integral_nonneg fun _ => sq_nonneg _
  have e : (n : ℝ) * -H - -(1 / 4) * σ2 = -((n : ℝ) * (H - 1 / 4 * (σ2 / n))) := by
    field_simp; ring
  rw [e, abs_neg, abs_mul, abs_of_pos hn0]
  calc (n : ℝ) * |H - 1 / 4 * (σ2 / n)| ≤ n * (η / 4 * (σ2 / n) + (1 + 1 / η) * dqmInt P θ₀ s u) :=
        mul_le_mul_of_nonneg_left hb hn0.le
    _ = η / 4 * σ2 + (1 + 1 / η) * ((n : ℝ) * dqmInt P θ₀ s u) := by field_simp
    _ < ε / 2 + ε / 2 := by
        apply add_lt_add_of_le_of_lt
        · rw [hη, div_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        · have h1 : (n : ℝ) * dqmInt P θ₀ s u < ε / (2 * (1 + 1 / η)) := by
            rwa [abs_of_nonneg (mul_nonneg hn0.le hD0)] at hDn
          calc (1 + 1 / η) * ((n : ℝ) * dqmInt P θ₀ s u) < (1 + 1 / η) * (ε / (2 * (1 + 1 / η))) :=
                mul_lt_mul_of_pos_left h1 (by positivity)
            _ = ε / 2 := by field_simp
    _ = ε := add_halves ε

/-- `E_{θ₀}|(√n ωₙ)² - (h·s)²| → 0`. -/
private theorem tendsto_lan_sq_abs (h : EuclideanSpace ℝ (Fin k)) :
    Tendsto (fun n : ℕ => ∫ y, |(√(n : ℝ) * sqrtLR (P (θ₀ + (√(n : ℝ))⁻¹ • h) : Measure 𝒴)
      (P θ₀ : Measure 𝒴) y) ^ 2 - dotProduct h (s y) ^ 2| ∂(P θ₀ : Measure 𝒴)) atTop (𝓝 0) := by
  set σ2 := ∫ y, dotProduct h (s y) ^ 2 ∂(P θ₀ : Measure 𝒴) with hσ2
  have hσ0 : 0 ≤ σ2 := integral_nonneg fun _ => sq_nonneg _
  have hE := tendsto_lan_sq P θ₀ s hs hInt hDQM h
  have hX2 := integrable_dot_sq (P θ₀ : Measure 𝒴) hInt h
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η := ε / (2 * (σ2 + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hE (ε / (4 * (1 + 1 / η))) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  set ω := sqrtLR (P (θ₀ + (√(n : ℝ))⁻¹ • h) : Measure 𝒴) (P θ₀ : Measure 𝒴)
  have hEn := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hEn
  have hD2 : Integrable (fun y => (√(n : ℝ) * ω y - dotProduct h (s y)) ^ 2)
      (P θ₀ : Measure 𝒴) := by
    have h1 := ((integrable_sqrtLR_sq (P (θ₀ + (√(n : ℝ))⁻¹ • h) : Measure 𝒴)
      (P θ₀ : Measure 𝒴)).const_mul (2 * (√(n : ℝ)) ^ 2)).add (hX2.const_mul 2)
    refine h1.mono' (((measurable_sqrtLR _ _).const_mul _).sub (measurable_dot hs h) |>.pow_const 2
      ).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (√(n : ℝ) * ω y + dotProduct h (s y))]
  have hbound : ∀ y, |(√(n : ℝ) * ω y) ^ 2 - dotProduct h (s y) ^ 2| ≤
      (1 + 1 / η) * (√(n : ℝ) * ω y - dotProduct h (s y)) ^ 2 + η * dotProduct h (s y) ^ 2 := by
    intro y
    set D := √(n : ℝ) * ω y - dotProduct h (s y)
    set x := dotProduct h (s y)
    have e : (√(n : ℝ) * ω y) ^ 2 - x ^ 2 = D ^ 2 + 2 * D * x := by simp only [D]; ring
    rw [e]
    have h2 : |2 * D * x| ≤ 1 / η * D ^ 2 + η * x ^ 2 := by
      rw [abs_le]
      constructor
      · have := sq_nonneg (D + η * x)
        field_simp
        nlinarith
      · have := sq_nonneg (D - η * x)
        field_simp
        nlinarith
    calc |D ^ 2 + 2 * D * x| ≤ |D ^ 2| + |2 * D * x| := abs_add_le _ _
      _ ≤ _ := by rw [abs_of_nonneg (sq_nonneg D)]; linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  calc ∫ y, |(√(n : ℝ) * ω y) ^ 2 - dotProduct h (s y) ^ 2| ∂(P θ₀ : Measure 𝒴) ≤
      ∫ y, ((1 + 1 / η) * (√(n : ℝ) * ω y - dotProduct h (s y)) ^ 2 +
        η * dotProduct h (s y) ^ 2) ∂(P θ₀ : Measure 𝒴) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
          ((hD2.const_mul _).add (hX2.const_mul _)) (Eventually.of_forall hbound)
    _ = (1 + 1 / η) * ∫ y, (√(n : ℝ) * ω y - dotProduct h (s y)) ^ 2 ∂(P θ₀ : Measure 𝒴) +
        η * σ2 := by
        rw [integral_add (hD2.const_mul _) (hX2.const_mul _), integral_const_mul,
          integral_const_mul]
    _ < (1 + 1 / η) * (ε / (4 * (1 + 1 / η))) + ε / 2 := by
        apply add_lt_add_of_lt_of_le
        · exact mul_lt_mul_of_pos_left hEn (by positivity)
        · rw [hη, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
    _ < ε := by
        have : (1 + 1 / η) * (ε / (4 * (1 + 1 / η))) = ε / 4 := by field_simp
        rw [this]; linarith

/-- The linear term: `∑ ωₙ(Yᵢ) - h·Δₙ → -σ²/4` in probability. -/
private theorem lan_linear (h : EuclideanSpace ℝ (Fin k)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => (P θ₀ : Measure 𝒴))
      {x | ε ≤ |∑ i, sqrtLR (P (θ₀ + (√(n : ℝ))⁻¹ • h) : Measure 𝒴) (P θ₀ : Measure 𝒴) (x i) -
        (√(n : ℝ))⁻¹ * ∑ i, dotProduct h (s (x i)) +
          (1 / 4 : ℝ) * ∫ y, dotProduct h (s y) ^ 2 ∂(P θ₀ : Measure 𝒴)|}) atTop (𝓝 0) := by
  set σ2 := ∫ y, dotProduct h (s y) ^ 2 ∂(P θ₀ : Measure 𝒴) with hσ2
  have hE := tendsto_lan_sq P θ₀ s hs hInt hDQM h
  have hM := tendsto_lan_mean P θ₀ s hs hInt hDQM h
  refine tendsto_zero_of_le_ofReal (b := fun n : ℕ =>
    (∫ y, (√(n : ℝ) * sqrtLR (P (θ₀ + (√(n : ℝ))⁻¹ • h) : Measure 𝒴) (P θ₀ : Measure 𝒴) y -
      dotProduct h (s y)) ^ 2 ∂(P θ₀ : Measure 𝒴)) / (ε / 2) ^ 2)
    (by simpa using hE.div_const ((ε / 2) ^ 2)) ?_
  have hM' := hM.eventually (Metric.ball_mem_nhds _ (half_pos hε))
  filter_upwards [hM', eventually_gt_atTop 0] with n hn hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  set ω := sqrtLR (P (θ₀ + (√(n : ℝ))⁻¹ • h) : Measure 𝒴) (P θ₀ : Measure 𝒴) with hω
  set Z : 𝒴 → ℝ := fun y => ω y - (√(n : ℝ))⁻¹ * dotProduct h (s y) with hZ
  have hZL : MemLp Z 2 (P θ₀ : Measure 𝒴) :=
    (memLp_sqrtLR _ _).sub ((memLp_dot _ hs hInt h).const_mul _)
  have hZi : ∫ y, Z y ∂(P θ₀ : Measure 𝒴) = ∫ y, ω y ∂(P θ₀ : Measure 𝒴) := by
    rw [integral_sub (memLp_sqrtLR _ _ |>.integrable one_le_two)
      (((memLp_dot _ hs hInt h).integrable one_le_two).const_mul _), integral_const_mul,
      integral_dot_score P θ₀ s hs hInt hDQM h, mul_zero, sub_zero]
  have hvar : (n : ℝ) * Var[Z; (P θ₀ : Measure 𝒴)] ≤
      ∫ y, (√(n : ℝ) * ω y - dotProduct h (s y)) ^ 2 ∂(P θ₀ : Measure 𝒴) := by
    have h1 := variance_le_expectation_sq (μ := (P θ₀ : Measure 𝒴)) hZL.aestronglyMeasurable
    have h2 : ∀ y, (n : ℝ) * (Z ^ 2) y = (√(n : ℝ) * ω y - dotProduct h (s y)) ^ 2 := by
      intro y
      simp only [Pi.pow_apply, hZ]
      have : √(n : ℝ) * ω y - dotProduct h (s y) =
          √(n : ℝ) * (ω y - (√(n : ℝ))⁻¹ * dotProduct h (s y)) := by
        field_simp
      rw [this, mul_pow, Real.sq_sqrt hn'.le]
    calc (n : ℝ) * Var[Z; (P θ₀ : Measure 𝒴)] ≤ n * ∫ y, (Z ^ 2) y ∂(P θ₀ : Measure 𝒴) :=
          mul_le_mul_of_nonneg_left h1 hn'.le
      _ = _ := by rw [← integral_const_mul]; simp_rw [h2]
  have hcheb := meas_abs_sum_sub_ge_le (P θ₀ : Measure 𝒴) hZL n (half_pos hε)
  have hsub : {x : Fin n → 𝒴 | ε ≤ |∑ i, ω (x i) - (√(n : ℝ))⁻¹ * ∑ i, dotProduct h (s (x i)) +
      (1 / 4 : ℝ) * σ2|} ⊆ {x | ε / 2 ≤ |∑ i, Z (x i) - n * ∫ y, Z y ∂(P θ₀ : Measure 𝒴)|} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    have e : ∑ i, ω (x i) - (√(n : ℝ))⁻¹ * ∑ i, dotProduct h (s (x i)) + (1 / 4 : ℝ) * σ2 =
        (∑ i, Z (x i) - n * ∫ y, Z y ∂(P θ₀ : Measure 𝒴)) +
          ((n : ℝ) * ∫ y, ω y ∂(P θ₀ : Measure 𝒴) - -(1 / 4 : ℝ) * σ2) := by
      rw [hZi]; simp only [hZ, Finset.sum_sub_distrib, Finset.mul_sum]; ring
    rw [e] at hx
    have hb : |(n : ℝ) * ∫ y, ω y ∂(P θ₀ : Measure 𝒴) - -(1 / 4 : ℝ) * σ2| < ε / 2 := by
      rw [← Real.dist_eq]; exact hn
    have := abs_add_le (∑ i, Z (x i) - n * ∫ y, Z y ∂(P θ₀ : Measure 𝒴))
      ((n : ℝ) * ∫ y, ω y ∂(P θ₀ : Measure 𝒴) - -(1 / 4 : ℝ) * σ2)
    linarith
  refine (measure_mono hsub).trans (hcheb.trans (ENNReal.ofReal_le_ofReal ?_))
  exact div_le_div_of_nonneg_right hvar (by positivity)

/-- The quadratic term: `∑ ωₙ(Yᵢ)² → σ²` in probability. -/
private theorem lan_quadratic (h : EuclideanSpace ℝ (Fin k)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => (P θ₀ : Measure 𝒴))
      {x | ε ≤ |∑ i, sqrtLR (P (θ₀ + (√(n : ℝ))⁻¹ • h) : Measure 𝒴) (P θ₀ : Measure 𝒴) (x i) ^ 2 -
        ∫ y, dotProduct h (s y) ^ 2 ∂(P θ₀ : Measure 𝒴)|}) atTop (𝓝 0) := by
  set σ2 := ∫ y, dotProduct h (s y) ^ 2 ∂(P θ₀ : Measure 𝒴) with hσ2
  have hA := tendsto_lan_sq_abs P θ₀ s hs hInt hDQM h
  have hX2 := integrable_dot_sq (P θ₀ : Measure 𝒴) hInt h
  have hW := wlln (P θ₀ : Measure 𝒴) ((measurable_dot hs h).pow_const 2) hX2 (half_pos hε)
  refine tendsto_zero_of_le_add (b := fun n : ℕ => ENNReal.ofReal ((∫ y, |(√(n : ℝ) *
      sqrtLR (P (θ₀ + (√(n : ℝ))⁻¹ • h) : Measure 𝒴) (P θ₀ : Measure 𝒴) y) ^ 2 -
        dotProduct h (s y) ^ 2| ∂(P θ₀ : Measure 𝒴)) / (ε / 2)))
    (by simpa using ENNReal.tendsto_ofReal (hA.div_const (ε / 2))) hW ?_
  filter_upwards [eventually_gt_atTop 0] with n hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  set ω := sqrtLR (P (θ₀ + (√(n : ℝ))⁻¹ • h) : Measure 𝒴) (P θ₀ : Measure 𝒴) with hω
  set F : 𝒴 → ℝ := fun y => |ω y ^ 2 - dotProduct h (s y) ^ 2 / n| with hF
  have hFi : Integrable F (P θ₀ : Measure 𝒴) :=
    ((integrable_sqrtLR_sq _ _).sub (hX2.div_const _)).abs
  have hnF : (n : ℝ) * ∫ y, F y ∂(P θ₀ : Measure 𝒴) =
      ∫ y, |(√(n : ℝ) * ω y) ^ 2 - dotProduct h (s y) ^ 2| ∂(P θ₀ : Measure 𝒴) := by
    rw [← integral_const_mul]
    congr 1; funext y
    simp only [hF]
    rw [← abs_of_pos hn', ← abs_mul, abs_of_pos hn', mul_pow, Real.sq_sqrt hn'.le]
    congr 1; field_simp
  have hmk := meas_sum_ge_le (P θ₀ : Measure 𝒴) hFi (fun y => abs_nonneg _) n (half_pos hε)
  rw [hnF] at hmk
  have hsub : {x : Fin n → 𝒴 | ε ≤ |∑ i, ω (x i) ^ 2 - σ2|} ⊆
      {x | ε / 2 ≤ ∑ i, F (x i)} ∪
        {x | ε / 2 ≤ |(n : ℝ)⁻¹ * ∑ i, dotProduct h (s (x i)) ^ 2 - σ2|} := by
    intro x hx
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hx hc
    have e : ∑ i, ω (x i) ^ 2 - σ2 = ∑ i, (ω (x i) ^ 2 - dotProduct h (s (x i)) ^ 2 / n) +
        ((n : ℝ)⁻¹ * ∑ i, dotProduct h (s (x i)) ^ 2 - σ2) := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
      simp only [div_eq_inv_mul]
      ring
    rw [e] at hx
    have h1 : |∑ i, (ω (x i) ^ 2 - dotProduct h (s (x i)) ^ 2 / n)| ≤ ∑ i, F (x i) :=
      Finset.abs_sum_le_sum_abs _ _
    have := abs_add_le (∑ i, (ω (x i) ^ 2 - dotProduct h (s (x i)) ^ 2 / n))
      ((n : ℝ)⁻¹ * ∑ i, dotProduct h (s (x i)) ^ 2 - σ2)
    linarith [hc.1, hc.2]
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hmk le_rfl))

/-- The maximal term: `max |ωₙ(Yᵢ)| → 0` in probability. -/
private theorem lan_max (h : EuclideanSpace ℝ (Fin k)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => (P θ₀ : Measure 𝒴))
      {x | ∃ i, δ ≤ |sqrtLR (P (θ₀ + (√(n : ℝ))⁻¹ • h) : Measure 𝒴) (P θ₀ : Measure 𝒴) (x i)|})
      atTop (𝓝 0) := by
  have hE := tendsto_lan_sq P θ₀ s hs hInt hDQM h
  have hX2 := integrable_dot_sq (P θ₀ : Measure 𝒴) hInt h
  have hT := tendsto_mul_meas_tail (P θ₀ : Measure 𝒴) (measurable_dot hs h) hX2 (half_pos hδ)
  refine tendsto_zero_of_le_add (b := fun n : ℕ => ENNReal.ofReal ((∫ y, (√(n : ℝ) *
      sqrtLR (P (θ₀ + (√(n : ℝ))⁻¹ • h) : Measure 𝒴) (P θ₀ : Measure 𝒴) y - dotProduct h (s y)) ^ 2
        ∂(P θ₀ : Measure 𝒴)) / (δ / 2) ^ 2))
    (by simpa using ENNReal.tendsto_ofReal (hE.div_const ((δ / 2) ^ 2))) hT ?_
  filter_upwards [eventually_gt_atTop 0] with n hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  set ω := sqrtLR (P (θ₀ + (√(n : ℝ))⁻¹ • h) : Measure 𝒴) (P θ₀ : Measure 𝒴) with hω
  have hωm : Measurable ω := measurable_sqrtLR _ _
  have hD2 : Integrable (fun y => (√(n : ℝ) * ω y - dotProduct h (s y)) ^ 2)
      (P θ₀ : Measure 𝒴) := by
    have h1 := ((integrable_sqrtLR_sq (P (θ₀ + (√(n : ℝ))⁻¹ • h) : Measure 𝒴)
      (P θ₀ : Measure 𝒴)).const_mul (2 * (√(n : ℝ)) ^ 2)).add (hX2.const_mul 2)
    refine h1.mono' ((hωm.const_mul _).sub (measurable_dot hs h) |>.pow_const 2
      ).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (√(n : ℝ) * ω y + dotProduct h (s y))]
  have hA : MeasurableSet {y | δ ≤ |ω y|} := measurableSet_le measurable_const hωm.abs
  have hU := meas_exists_mem_le (P θ₀ : Measure 𝒴) hA n
  have hsplit : {y | δ ≤ |ω y|} ⊆ {y | δ / 2 * √(n : ℝ) ≤ |√(n : ℝ) * ω y - dotProduct h (s y)|} ∪
      {y | δ / 2 * √(n : ℝ) ≤ |dotProduct h (s y)|} := by
    intro y hy
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hy hc
    have h1 : √(n : ℝ) * δ ≤ √(n : ℝ) * |ω y| := mul_le_mul_of_nonneg_left hy hsq.le
    have h2 : √(n : ℝ) * |ω y| = |√(n : ℝ) * ω y| := by rw [abs_mul, abs_of_pos hsq]
    have := abs_sub_abs_le_abs_sub (√(n : ℝ) * ω y) (dotProduct h (s y))
    nlinarith
  have hm1 := meas_le_sq_div (P θ₀ : Measure 𝒴) hD2 (c := δ / 2 * √(n : ℝ)) (by positivity)
  have hm1' : (n : ℝ≥0∞) * (P θ₀ : Measure 𝒴)
      {y | δ / 2 * √(n : ℝ) ≤ |√(n : ℝ) * ω y - dotProduct h (s y)|} ≤
      ENNReal.ofReal ((∫ y, (√(n : ℝ) * ω y - dotProduct h (s y)) ^ 2 ∂(P θ₀ : Measure 𝒴)) /
        (δ / 2) ^ 2) := by
    refine (mul_le_mul' le_rfl hm1).trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul n.cast_nonneg]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [mul_pow, Real.sq_sqrt hn'.le]
    field_simp
  calc _ ≤ (n : ℝ≥0∞) * (P θ₀ : Measure 𝒴) {y | δ ≤ |ω y|} := hU
    _ ≤ (n : ℝ≥0∞) * ((P θ₀ : Measure 𝒴)
          {y | δ / 2 * √(n : ℝ) ≤ |√(n : ℝ) * ω y - dotProduct h (s y)|} +
        (P θ₀ : Measure 𝒴) {y | δ / 2 * √(n : ℝ) ≤ |dotProduct h (s y)|}) :=
        mul_le_mul' le_rfl ((measure_mono hsplit).trans (measure_union_le _ _))
    _ ≤ _ := by rw [mul_add]; exact add_le_add hm1' le_rfl

/-- With high probability every likelihood ratio factor is positive. -/
private theorem lan_pos (h : EuclideanSpace ℝ (Fin k)) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => (P θ₀ : Measure 𝒴))
      {x | ∏ i, dQ (P (θ₀ + (√(n : ℝ))⁻¹ • h) : Measure 𝒴) (P θ₀ : Measure 𝒴) (x i) /
        dP (P (θ₀ + (√(n : ℝ))⁻¹ • h) : Measure 𝒴) (P θ₀ : Measure 𝒴) (x i) ≤ 0})
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (lan_max P θ₀ s hs hInt hDQM h one_pos) (Eventually.of_forall fun _ => zero_le)
    (Eventually.of_forall fun n => measure_mono fun x hx => ?_)
  by_contra hc
  simp only [Set.mem_ofPred_eq, not_exists, not_le] at hx hc
  have hpos : 0 < ∏ i, dQ (P (θ₀ + (√(n : ℝ))⁻¹ • h) : Measure 𝒴) (P θ₀ : Measure 𝒴) (x i) /
      dP (P (θ₀ + (√(n : ℝ))⁻¹ • h) : Measure 𝒴) (P θ₀ : Measure 𝒴) (x i) := by
    refine Finset.prod_pos fun i _ => ?_
    rw [div_eq_one_add_sqrtLR_sq]
    have := hc i
    rw [abs_lt] at this
    nlinarith
  linarith

/-- **Local asymptotic normality** from differentiability in quadratic mean:
`log ∏ (q/p)(Yᵢ) - (h·Δₙ - σ²/2) → 0` in probability. -/
private theorem lan_log (h : EuclideanSpace ℝ (Fin k)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => (P θ₀ : Measure 𝒴))
      {x | ε ≤ |Real.log (∏ i, dQ (P (θ₀ + (√(n : ℝ))⁻¹ • h) : Measure 𝒴) (P θ₀ : Measure 𝒴) (x i) /
        dP (P (θ₀ + (√(n : ℝ))⁻¹ • h) : Measure 𝒴) (P θ₀ : Measure 𝒴) (x i)) -
        ((√(n : ℝ))⁻¹ * ∑ i, dotProduct h (s (x i)) -
          (1 / 2 : ℝ) * ∫ y, dotProduct h (s y) ^ 2 ∂(P θ₀ : Measure 𝒴))|}) atTop (𝓝 0) := by
  set σ2 := ∫ y, dotProduct h (s y) ^ 2 ∂(P θ₀ : Measure 𝒴) with hσ2
  have hσ0 : 0 ≤ σ2 := integral_nonneg fun _ => sq_nonneg _
  set δ := min (1 / 2 : ℝ) (ε / (6 * (σ2 + 1))) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδε : δ * (σ2 + 1) ≤ ε / 6 := by
    have := min_le_right (1 / 2 : ℝ) (ε / (6 * (σ2 + 1)))
    rw [← hδ, le_div_iff₀ (by positivity)] at this
    linarith
  have hT1 := lan_max P θ₀ s hs hInt hDQM h hδ0
  have hT2 := lan_linear P θ₀ s hs hInt hDQM h (ε := ε / 3) (by positivity)
  have hT3 := lan_quadratic P θ₀ s hs hInt hDQM h (ε := min 1 (ε / 3))
    (lt_min one_pos (by positivity))
  refine tendsto_zero_of_le_add hT1 (tendsto_zero_of_le_add hT2 hT3 (Eventually.of_forall
    fun n => le_rfl)) (Eventually.of_forall fun n => ?_)
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl (measure_union_le _ _)))
  intro x hx
  by_contra hc
  set ω := sqrtLR (P (θ₀ + (√(n : ℝ))⁻¹ • h) : Measure 𝒴) (P θ₀ : Measure 𝒴) with hω
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_le] at hx hc
  obtain ⟨hc1, hc2, hc3⟩ := hc
  have hlt : ∀ i, |ω (x i)| < δ := hc1
  have hR : ∀ i, dQ (P (θ₀ + (√(n : ℝ))⁻¹ • h) : Measure 𝒴) (P θ₀ : Measure 𝒴) (x i) /
      dP (P (θ₀ + (√(n : ℝ))⁻¹ • h) : Measure 𝒴) (P θ₀ : Measure 𝒴) (x i) = (1 + ω (x i) / 2) ^ 2 :=
    fun i => div_eq_one_add_sqrtLR_sq _ _ _
  have hpos : ∀ i, 0 < 1 + ω (x i) / 2 := by
    intro i; have := abs_lt.1 (hlt i); linarith
  have hlog : Real.log (∏ i, dQ (P (θ₀ + (√(n : ℝ))⁻¹ • h) : Measure 𝒴) (P θ₀ : Measure 𝒴) (x i) /
      dP (P (θ₀ + (√(n : ℝ))⁻¹ • h) : Measure 𝒴) (P θ₀ : Measure 𝒴) (x i)) =
      ∑ i, 2 * Real.log (1 + ω (x i) / 2) := by
    rw [Real.log_prod (fun i _ => by rw [hR i]; exact (pow_pos (hpos i) 2).ne')]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hR i, Real.log_pow]; norm_num
  rw [hlog] at hx
  set A := ∑ i, ω (x i)
  set B := ∑ i, ω (x i) ^ 2
  set L := (√(n : ℝ))⁻¹ * ∑ i, dotProduct h (s (x i))
  have hcub : |∑ i, 2 * Real.log (1 + ω (x i) / 2) - A + B / 4| ≤ δ / 2 * B := by
    have e : ∑ i, 2 * Real.log (1 + ω (x i) / 2) - A + B / 4 =
        ∑ i, (2 * Real.log (1 + ω (x i) / 2) - ω (x i) + ω (x i) ^ 2 / 4) := by
      simp only [A, B, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_div]
    rw [e, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have h1 := abs_two_log_sub_le (x := ω (x i)) ((hlt i).le.trans (by linarith))
    have h2 : |ω (x i)| ^ 3 / 2 ≤ δ / 2 * ω (x i) ^ 2 := by
      rw [← sq_abs (ω (x i))]
      have : |ω (x i)| ^ 3 = |ω (x i)| * |ω (x i)| ^ 2 := by ring
      rw [this]
      nlinarith [hlt i, sq_nonneg |ω (x i)|]
    linarith
  have hB : B ≤ σ2 + 1 := by
    have := (abs_lt.1 hc3).2
    have := min_le_left (1 : ℝ) (ε / 3)
    linarith
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hc3' : |B - σ2| < ε / 3 := hc3.trans_le (min_le_right _ _)
  have e : ∑ i, 2 * Real.log (1 + ω (x i) / 2) - (L - 1 / 2 * σ2) =
      (A - L + 1 / 4 * σ2) - (B - σ2) / 4 + (∑ i, 2 * Real.log (1 + ω (x i) / 2) - A + B / 4) := by
    ring
  rw [e] at hx
  have h1 := abs_add_le ((A - L + 1 / 4 * σ2) - (B - σ2) / 4)
    (∑ i, 2 * Real.log (1 + ω (x i) / 2) - A + B / 4)
  have h2 := abs_sub (A - L + 1 / 4 * σ2) ((B - σ2) / 4)
  have h3 : |(B - σ2) / 4| = |B - σ2| / 4 := by rw [abs_div]; norm_num
  have h4 : δ / 2 * B ≤ ε / 12 := by nlinarith
  linarith

/-- The central limit theorem for the projections `h · Δₙ`. -/
private theorem tendsto_dot_Delta (Pn : ∀ n : ℕ, ProbabilityMeasure (Fin n → 𝒴))
    (hPn : ∀ n, (Pn n : Measure (Fin n → 𝒴)) = Measure.pi fun _ => (P θ₀ : Measure 𝒴))
    (w : EuclideanSpace ℝ (Fin k)) :
    Tendsto (fun n => (Pn n).map (fun x =>
      dotProduct w ((√(n : ℝ))⁻¹ • ∑ i, s (x i) : EuclideanSpace ℝ (Fin k)))) atTop
      (𝓝 (gaussPM (∫ y, dotProduct w (s y) ^ 2 ∂(P θ₀ : Measure 𝒴)).toNNReal)) := by
  have := tendsto_pi_sum_gaussian (P θ₀ : Measure 𝒴) Pn hPn (measurable_dot hs w)
    (integrable_dot_sq _ hInt w) (integral_dot_score P θ₀ s hs hInt hDQM w)
  simpa only [dot_Delta] using this

/-- The laws of `Δₙ` under `θ₀` form a tight family (Chebyshev in every direction). -/
private theorem isTight_Delta (Pn : ∀ n : ℕ, ProbabilityMeasure (Fin n → 𝒴))
    (hPn : ∀ n, (Pn n : Measure (Fin n → 𝒴)) = Measure.pi fun _ => (P θ₀ : Measure 𝒴)) :
    IsTightMeasureSet (Set.range fun n =>
      ((Pn n : Measure (Fin n → 𝒴)).map (fun x => (√(n : ℝ))⁻¹ • ∑ i, s (x i)))) := by
  refine isTightMeasureSet_of_inner_tendsto ℝ fun w => ?_
  set σ2 := ∫ y, dotProduct w (s y) ^ 2 ∂(P θ₀ : Measure 𝒴)
  have hbound : ∀ r : ℝ, 0 < r → ⨆ μ ∈ Set.range (fun n =>
      ((Pn n : Measure (Fin n → 𝒴)).map (fun x => (√(n : ℝ))⁻¹ • ∑ i, s (x i)))),
      μ {x | r < ‖inner ℝ w x‖} ≤ ENNReal.ofReal (σ2 / r ^ 2) := by
    intro r hr
    refine iSup₂_le fun μ hμ => ?_
    obtain ⟨n, rfl⟩ := hμ
    rw [Measure.map_apply (measurable_Delta hs n)
      (measurableSet_lt measurable_const (by fun_prop)), hPn]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : {x : Fin 0 → 𝒴 | r < ‖inner ℝ w ((√((0 : ℕ) : ℝ))⁻¹ • ∑ i, s (x i))‖} = ∅ := by
        ext x; simp [hr.le.not_gt]
      rw [Set.preimage_ofPred_eq, this, measure_empty]; exact zero_le
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
    have hcheb := meas_abs_sum_sub_ge_le (P θ₀ : Measure 𝒴) (memLp_dot _ hs hInt w) n
      (c := r * √(n : ℝ)) (by positivity)
    rw [integral_dot_score P θ₀ s hs hInt hDQM w, mul_zero, variance_of_integral_eq_zero
      (measurable_dot hs w).aemeasurable (integral_dot_score P θ₀ s hs hInt hDQM w)] at hcheb
    refine (measure_mono fun x hx => ?_).trans (hcheb.trans (ENNReal.ofReal_le_ofReal ?_))
    · simp only [Set.preimage_ofPred_eq, Set.mem_ofPred_eq, Real.norm_eq_abs] at hx ⊢
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at hx
      change r < |dotProduct w ((√(n : ℝ))⁻¹ • ∑ i, s (x i) : EuclideanSpace ℝ (Fin k))| at hx
      rw [dot_Delta, abs_mul, abs_inv, abs_of_pos hsq, inv_mul_eq_div, lt_div_iff₀ hsq] at hx
      rw [sub_zero]
      exact hx.le
    · rw [mul_pow, Real.sq_sqrt hn'.le]
      apply le_of_eq
      change (n : ℝ) * σ2 / (r ^ 2 * n) = σ2 / r ^ 2
      field_simp
  have hlim : Tendsto (fun r : ℝ => ENNReal.ofReal (σ2 / r ^ 2)) atTop (𝓝 0) := by
    have : Tendsto (fun r : ℝ => σ2 / r ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
    simpa using ENNReal.tendsto_ofReal this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with r hr using hbound r hr

/-- **Asymptotic representation.** Along a subsequence the joint law of `(√n (Tₙ - κ(θ₀)), Δₙ)`
under `θ₀` converges to a law `J` whose projections `w · Δ` are centered Gaussian with variance
`E[(w·s)²]`, and for every `h` the limit law `L h`, shifted by `κdot h`, is the first marginal of
the exponential tilt `exp(h·Δ - E[(h·s)²]/2) · J`. -/
private theorem representation (κ κdot : EuclideanSpace ℝ (Fin k) → ℝ)
    (hdir : ∀ h : EuclideanSpace ℝ (Fin k),
      Tendsto (fun t : ℝ => (κ (θ₀ + t • h) - κ θ₀) / t) (𝓝[>] 0) (𝓝 (κdot h)))
    (T : ∀ n, (Fin n → 𝒴) → ℝ) (hT : ∀ n, Measurable (T n))
    (L : EuclideanSpace ℝ (Fin k) → ProbabilityMeasure ℝ)
    (hL : ∀ h, HasLimitLaw 𝒴 P θ₀ κ T h (L h)) :
    ∃ J : ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin k)),
      (∀ w : EuclideanSpace ℝ (Fin k),
        (J : Measure (ℝ × EuclideanSpace ℝ (Fin k))).map (fun z => dotProduct w z.2) =
          gaussianReal 0 (∫ y, dotProduct w (s y) ^ 2 ∂(P θ₀ : Measure 𝒴)).toNNReal) ∧
      (∀ h : EuclideanSpace ℝ (Fin k), ((L h).map (fun x => x + κdot h) : Measure ℝ) =
        ((J : Measure (ℝ × EuclideanSpace ℝ (Fin k))).withDensity (fun z => ENNReal.ofReal
          (Real.exp (dotProduct h z.2 -
            (1 / 2 : ℝ) * ∫ y, dotProduct h (s y) ^ 2 ∂(P θ₀ : Measure 𝒴))))).map Prod.fst) := by
  set S : ∀ n, (Fin n → 𝒴) → ℝ := fun n ω => √(n : ℝ) * (T n ω - κ θ₀) with hS
  have hSm : ∀ n, Measurable (S n) := fun n => ((hT n).sub_const _).const_mul _
  set D : ∀ n, (Fin n → 𝒴) → EuclideanSpace ℝ (Fin k) :=
    fun n ω => (√(n : ℝ))⁻¹ • ∑ i, s (ω i) with hD
  have hDm : ∀ n, Measurable (D n) := fun n => measurable_Delta hs n
  have hlaw : ∀ h, Tendsto (fun n => (iidSample 𝒴 P θ₀ h n).map (S n)) atTop
      (𝓝 ((L h).map (fun x => x + κdot h))) := fun h =>
    tendsto_law_S P θ₀ κ κdot hdir T hT h (L h) (hL h)
  set μ : ℕ → ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin k)) :=
    fun n => (iidSample 𝒴 P θ₀ 0 n).map (fun ω => (S n ω, D n ω)) with hμ
  have hfst : ∀ n, (μ n).map Prod.fst = (iidSample 𝒴 P θ₀ 0 n).map (S n) := fun n =>
    Subtype.ext (Measure.map_map measurable_fst ((hSm n).prodMk (hDm n)))
  have hsnd : ∀ n, (μ n : Measure (ℝ × EuclideanSpace ℝ (Fin k))).map Prod.snd =
      (iidSample 𝒴 P θ₀ 0 n : Measure (Fin n → 𝒴)).map (D n) := fun n => by
    simp only [hμ, ProbabilityMeasure.toMeasure_map]
    exact Measure.map_map measurable_snd ((hSm n).prodMk (hDm n))
  have htight := isTight_Delta P θ₀ s hs hInt hDQM (fun n => iidSample 𝒴 P θ₀ 0 n)
    (iidSample_zero P θ₀)
  obtain ⟨J, φ, hφ, hJ⟩ := joint_limit μ (ν := (L 0).map (fun x => x + κdot 0))
    (by simpa only [hfst] using hlaw 0) (by simpa only [hsnd, hD] using htight)
  -- the Gaussian projections of `J`
  have hproj : ∀ w : EuclideanSpace ℝ (Fin k),
      (J : Measure (ℝ × EuclideanSpace ℝ (Fin k))).map (fun z => dotProduct w z.2) =
        gaussianReal 0 (∫ y, dotProduct w (s y) ^ 2 ∂(P θ₀ : Measure 𝒴)).toNNReal := by
    intro w
    have hc : Continuous fun z : ℝ × EuclideanSpace ℝ (Fin k) => dotProduct w z.2 := by fun_prop
    have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hJ hc
    have h2 := (tendsto_dot_Delta P θ₀ s hs hInt hDQM (fun n => iidSample 𝒴 P θ₀ 0 n)
      (iidSample_zero P θ₀) w).comp hφ.tendsto_atTop
    have heq : ∀ m, ((μ ∘ φ) m).map (fun z : ℝ × EuclideanSpace ℝ (Fin k) => dotProduct w z.2) =
        (iidSample 𝒴 P θ₀ 0 (φ m)).map
          (fun x => dotProduct w ((√(φ m : ℝ))⁻¹ • ∑ i, s (x i) : EuclideanSpace ℝ (Fin k))) :=
        fun m => by
      apply Subtype.ext
      simp only [Function.comp_apply, hμ]
      exact Measure.map_map hc.measurable ((hSm _).prodMk (hDm _))
    have := tendsto_nhds_unique (h1.congr heq) h2
    simpa [gaussPM] using congrArg Subtype.val this
  refine ⟨J, hproj, fun h => ?_⟩
  set σ2 := ∫ y, dotProduct h (s y) ^ 2 ∂(P θ₀ : Measure 𝒴) with hσ2
  have hσ0 : 0 ≤ σ2 := integral_nonneg fun _ => sq_nonneg _
  set a : EuclideanSpace ℝ (Fin k) → ℝ := fun z => dotProduct h z - (1 / 2 : ℝ) * σ2 with ha
  have hac : Continuous a := by fun_prop
  set W : ∀ n, (Fin n → 𝒴) → ℝ := fun n x =>
    ∏ i, dQ (P (θ₀ + (√(n : ℝ))⁻¹ • h) : Measure 𝒴) (P θ₀ : Measure 𝒴) (x i) /
      dP (P (θ₀ + (√(n : ℝ))⁻¹ • h) : Measure 𝒴) (P θ₀ : Measure 𝒴) (x i) with hW
  have hWm : ∀ n, Measurable (W n) := fun n => Finset.measurable_prod _ fun i _ =>
    ((measurable_dQ _ _).div (measurable_dP _ _)).comp (measurable_pi_apply i)
  have hW0 : ∀ n x, 0 ≤ W n x := fun n x => Finset.prod_nonneg fun i _ =>
    div_nonneg (dQ_nonneg _ _ _) (dP_nonneg _ _ _)
  have hweight : ∀ n (F : (Fin n → 𝒴) → ℝ≥0∞), Measurable F →
      ∫⁻ x, ENNReal.ofReal (W n x) * F x ∂(iidSample 𝒴 P θ₀ 0 n : Measure (Fin n → 𝒴)) ≤
        ∫⁻ x, F x ∂(iidSample 𝒴 P θ₀ h n : Measure (Fin n → 𝒴)) := by
    intro n F hF
    rw [iidSample_zero]
    exact lintegral_mul_prod_le _ _ n hF
  have hpos : Tendsto (fun n => (iidSample 𝒴 P θ₀ 0 n : Measure (Fin n → 𝒴)) {x | W n x ≤ 0})
      atTop (𝓝 0) := by
    simpa only [iidSample_zero] using lan_pos P θ₀ s hs hInt hDQM h
  have hlan : ∀ η : ℝ, 0 < η → Tendsto (fun n => (iidSample 𝒴 P θ₀ 0 n : Measure (Fin n → 𝒴))
      {x | η ≤ |Real.log (W n x) - a (D n x)|}) atTop (𝓝 0) := by
    intro η hη
    simpa only [iidSample_zero, ha, hD, dot_Delta] using lan_log P θ₀ s hs hInt hDQM h hη
  have htilt := tilt_le (fun n => iidSample 𝒴 P θ₀ 0 n) (fun n => iidSample 𝒴 P θ₀ h n) S hSm
    D hDm W hWm hW0 hweight a hac hpos hlan J φ hφ hJ _ (hlaw h)
  -- integrability and unit mass of the tilt
  have hGa := hproj h
  rw [← hσ2] at hGa
  have hexpint : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin k) => Real.exp (a z.2))
      (J : Measure (ℝ × EuclideanSpace ℝ (Fin k))) := by
    have hi : Integrable (fun x : ℝ => Real.exp (1 * x - (1 / 2 : ℝ) * σ2))
        ((J : Measure (ℝ × EuclideanSpace ℝ (Fin k))).map (fun z => dotProduct h z.2)) := by
      rw [hGa]
      simp_rw [Real.exp_sub]
      exact (integrable_exp_mul_gaussianReal 1).div_const _
    rw [integrable_map_measure hi.aestronglyMeasurable (by fun_prop)] at hi
    refine hi.congr (Eventually.of_forall fun z => ?_)
    simp [ha, Function.comp]
  have hmass : ∫ z, Real.exp (a z.2) ∂(J : Measure (ℝ × EuclideanSpace ℝ (Fin k))) = 1 := by
    have e1 : ∫ z, Real.exp (a z.2) ∂(J : Measure (ℝ × EuclideanSpace ℝ (Fin k))) =
        ∫ x, Real.exp (x - (1 / 2 : ℝ) * σ2)
          ∂((J : Measure (ℝ × EuclideanSpace ℝ (Fin k))).map (fun z => dotProduct h z.2)) := by
      rw [integral_map (by fun_prop) (by fun_prop)]
    rw [e1, hGa]
    simp_rw [Real.exp_sub]
    rw [integral_div]
    have hm := congrFun (mgf_id_gaussianReal (μ := 0) (v := σ2.toNNReal)) 1
    simp only [mgf, id, one_mul, zero_add, one_pow, mul_one] at hm
    rw [hm, Real.coe_toNNReal _ hσ0]
    field_simp
  -- domination of the tilted law by the limit law
  have hle : ∀ f : ℝ →ᵇ ℝ, 0 ≤ f →
      ∫ z, Real.exp (a z.2) * f z.1 ∂(J : Measure (ℝ × EuclideanSpace ℝ (Fin k))) ≤
        ∫ x, f x ∂((L h).map (fun x => x + κdot h) : Measure ℝ) := by
    intro f hf
    have hf0 : ∀ x, 0 ≤ f x := fun x => hf x
    have hfb : ∀ x, f x ≤ ‖f‖ := fun x => (le_abs_self _).trans (f.norm_coe_le_norm x)
    have hlim : Tendsto (fun m : ℕ => ∫ z, min (Real.exp (a z.2)) m * f z.1
        ∂(J : Measure (ℝ × EuclideanSpace ℝ (Fin k)))) atTop
        (𝓝 (∫ z, Real.exp (a z.2) * f z.1 ∂(J : Measure (ℝ × EuclideanSpace ℝ (Fin k))))) := by
      refine tendsto_integral_of_dominated_convergence (fun z => Real.exp (a z.2) * ‖f‖)
        (fun m => by fun_prop) (hexpint.mul_const _) (fun m => Eventually.of_forall fun z => ?_)
        (Eventually.of_forall fun z => ?_)
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_min (Real.exp_pos _).le m.cast_nonneg),
          abs_of_nonneg (hf0 _)]
        exact mul_le_mul (min_le_left _ _) (hfb _) (hf0 _) (Real.exp_pos _).le
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop ⌈Real.exp (a z.2)⌉₊] with m hm
        rw [min_eq_left ((Nat.le_ceil _).trans (by exact_mod_cast hm))]
    exact le_of_tendsto' hlim fun m => htilt f hf m.cast_nonneg
  -- the tilted law is a probability measure dominated by the limit law, hence equal to it
  set ρ : Measure ℝ := ((J : Measure (ℝ × EuclideanSpace ℝ (Fin k))).withDensity
    (fun z => ENNReal.ofReal (Real.exp (a z.2)))).map Prod.fst with hρ
  have hemeas : Measurable fun z : ℝ × EuclideanSpace ℝ (Fin k) =>
      ENNReal.ofReal (Real.exp (a z.2)) := by fun_prop
  have hρprob : IsProbabilityMeasure ρ := by
    constructor
    rw [hρ, Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hexpint
        (Eventually.of_forall fun _ => (Real.exp_pos _).le), hmass, ENNReal.ofReal_one]
  have hρint : ∀ f : ℝ →ᵇ ℝ, ∫ x, f x ∂ρ =
      ∫ z, Real.exp (a z.2) * f z.1 ∂(J : Measure (ℝ × EuclideanSpace ℝ (Fin k))) := by
    intro f
    rw [hρ, integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hemeas
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  have := eq_of_forall_integral_le (μ := ρ) (ν := ((L h).map (fun x => x + κdot h) : Measure ℝ))
    fun f hf => (hρint f).trans_le (hle f hf)
  rw [← this]

end DQM

section Final

private theorem kdot_zero {k : ℕ} (θ₀ : EuclideanSpace ℝ (Fin k))
    (κ κdot : EuclideanSpace ℝ (Fin k) → ℝ)
    (hdir : ∀ h : EuclideanSpace ℝ (Fin k),
      Tendsto (fun t : ℝ => (κ (θ₀ + t • h) - κ θ₀) / t) (𝓝[>] 0) (𝓝 (κdot h))) :
    κdot 0 = 0 := by
  have h := hdir 0
  simp only [smul_zero, add_zero, sub_self, zero_div] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

private theorem kdot_smul {k : ℕ} (θ₀ : EuclideanSpace ℝ (Fin k))
    (κ κdot : EuclideanSpace ℝ (Fin k) → ℝ)
    (hdir : ∀ h : EuclideanSpace ℝ (Fin k),
      Tendsto (fun t : ℝ => (κ (θ₀ + t • h) - κ θ₀) / t) (𝓝[>] 0) (𝓝 (κdot h)))
    (v : EuclideanSpace ℝ (Fin k)) {c : ℝ} (hc : 0 < c) : κdot (c • v) = c * κdot v := by
  have hmul : Tendsto (fun u : ℝ => u * c) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun u : ℝ => u * c) (𝓝 0) (𝓝 (0 * c)) :=
        (continuous_id.mul continuous_const).tendsto 0
      rw [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact mul_pos hu hc
  have h1 := ((hdir v).comp hmul).const_mul c
  refine tendsto_nhds_unique (hdir (c • v)) (h1.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : (0 : ℝ) < u := hu
  simp only [Function.comp, smul_smul]
  field_simp

private theorem abs_exp_sub_one_le_mul_exp_abs (a : ℝ) :
    |Real.exp a - 1| ≤ |a| * Real.exp |a| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp a 1
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, Complex.norm_real, Real.norm_eq_abs] at h
  exact_mod_cast h

/-- The tilt `exp(t (v·Δ) - t² σ²/2)` has slope `v·Δ` at `t = 0`, and the slopes are dominated. -/
private theorem tendsto_tilt_slope {k : ℕ} (J : Measure (ℝ × EuclideanSpace ℝ (Fin k)))
    (v : EuclideanSpace ℝ (Fin k)) {σ2 : ℝ} (hσ : 0 ≤ σ2)
    (G : ℝ → ℝ × EuclideanSpace ℝ (Fin k) → ℝ) (G₀ : ℝ × EuclideanSpace ℝ (Fin k) → ℝ)
    (B : ℝ × EuclideanSpace ℝ (Fin k) → ℝ) (hGm : ∀ t, AEStronglyMeasurable (G t) J)
    (hGB : ∀ t z, |G t z| ≤ B z)
    (hB : Integrable (fun z => B z * (Real.exp (2 * dotProduct v z.2) +
      Real.exp (-(2 * dotProduct v z.2)))) J)
    (hG0 : ∀ᵐ z ∂J, Tendsto (fun t => G t z) (𝓝[>] 0) (𝓝 (G₀ z))) :
    Tendsto (fun t => ∫ z, G t z * ((Real.exp (t * dotProduct v z.2 - (1 / 2 : ℝ) * t ^ 2 * σ2)
      - 1) / t) ∂J) (𝓝[>] 0) (𝓝 (∫ z, G₀ z * dotProduct v z.2 ∂J)) := by
  set C := (1 + σ2) * Real.exp σ2 with hC
  have hC0 : 0 ≤ C := by positivity
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z => C * (B z * (Real.exp (2 * dotProduct v z.2) + Real.exp (-(2 * dotProduct v z.2)))))
    (Eventually.of_forall fun t => (hGm t).mul (by fun_prop)) ?_ (hB.const_mul C) ?_
  · have hI : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioc (0 : ℝ) 1 :=
      Ioc_mem_nhdsGT one_pos
    filter_upwards [hI] with t ht
    refine Eventually.of_forall fun z => ?_
    obtain ⟨ht0, ht1⟩ := ht
    set x := dotProduct v z.2
    have hB0 : 0 ≤ B z := (abs_nonneg _).trans (hGB t z)
    have ha : |t * x - (1 / 2 : ℝ) * t ^ 2 * σ2| ≤ t * (|x| + σ2) := by
      have h1 : |t * x| = t * |x| := by rw [abs_mul, abs_of_pos ht0]
      have h2 : |(1 / 2 : ℝ) * t ^ 2 * σ2| ≤ t * σ2 := by
        rw [abs_of_nonneg (by positivity)]
        nlinarith [mul_nonneg (mul_nonneg ht0.le hσ) (by linarith : (0 : ℝ) ≤ 1 - t / 2)]
      calc _ ≤ |t * x| + |(1 / 2 : ℝ) * t ^ 2 * σ2| := abs_sub _ _
        _ ≤ _ := by rw [h1]; linarith
    have hslope : |(Real.exp (t * x - (1 / 2 : ℝ) * t ^ 2 * σ2) - 1) / t| ≤
        C * (Real.exp (2 * x) + Real.exp (-(2 * x))) := by
      rw [abs_div, abs_of_pos ht0, div_le_iff₀ ht0]
      refine (abs_exp_sub_one_le_mul_exp_abs _).trans ?_
      have hea : Real.exp |t * x - (1 / 2 : ℝ) * t ^ 2 * σ2| ≤ Real.exp (|x| + σ2) := by
        refine Real.exp_le_exp.2 (ha.trans ?_)
        nlinarith [abs_nonneg x]
      have hx1 : |x| + σ2 ≤ (1 + σ2) * Real.exp |x| := by
        have := Real.add_one_le_exp |x|
        have h1 : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg x)
        nlinarith
      have hx2 : Real.exp |x| * Real.exp |x| ≤ Real.exp (2 * x) + Real.exp (-(2 * x)) := by
        rw [← Real.exp_add]
        rcases le_total 0 x with h | h
        · rw [abs_of_nonneg h]; ring_nf; linarith [Real.exp_pos (-(x * 2))]
        · rw [abs_of_nonpos h]; ring_nf; linarith [Real.exp_pos (x * 2)]
      calc |t * x - (1 / 2 : ℝ) * t ^ 2 * σ2| * Real.exp |t * x - (1 / 2 : ℝ) * t ^ 2 * σ2| ≤
          (t * (|x| + σ2)) * Real.exp (|x| + σ2) := mul_le_mul ha hea (by positivity)
            (by positivity)
        _ = t * ((|x| + σ2) * Real.exp |x| * Real.exp σ2) := by rw [Real.exp_add]; ring
        _ ≤ t * ((1 + σ2) * Real.exp |x| * Real.exp |x| * Real.exp σ2) := by
            gcongr
        _ = t * (C * (Real.exp |x| * Real.exp |x|)) := by rw [hC]; ring
        _ ≤ _ := by rw [mul_comm (C * _) t]; gcongr
    rw [Real.norm_eq_abs, abs_mul]
    calc |G t z| * |(Real.exp (t * x - (1 / 2 : ℝ) * t ^ 2 * σ2) - 1) / t| ≤
        B z * (C * (Real.exp (2 * x) + Real.exp (-(2 * x)))) :=
          mul_le_mul (hGB t z) hslope (abs_nonneg _) hB0
      _ = _ := by ring
  · filter_upwards [hG0] with z hz
    refine hz.mul ?_
    set x := dotProduct v z.2
    have h1 : HasDerivAt (fun t : ℝ => t * x - (1 / 2 : ℝ) * t ^ 2 * σ2) x 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).mul_const x).sub
        (((hasDerivAt_pow 2 (0 : ℝ)).const_mul (1 / 2 : ℝ)).mul_const σ2)
      convert this using 1
      · funext t; simp
      · norm_num
    have hd : HasDerivAt (fun t : ℝ => Real.exp (t * x - (1 / 2 : ℝ) * t ^ 2 * σ2)) x 0 := by
      convert h1.exp using 1
      simp
    have hs := hd.tendsto_slope_zero
    simp only [zero_add, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, sub_zero, Real.exp_zero, smul_eq_mul] at hs
    refine (hs.mono_left (nhdsWithin_mono _ fun t ht => ne_of_gt ht)).congr fun t => ?_
    ring

private theorem abs_le_exp_add_exp (x : ℝ) : |x| ≤ Real.exp (2 * x) + Real.exp (-(2 * x)) := by
  have h := Real.exp_abs_le (2 * x)
  rw [abs_mul, abs_two] at h
  linarith [Real.add_one_le_exp (2 * |x|), abs_nonneg x]

/-- A `J`-integral that is linear in the direction `v` is a dot product. -/
private theorem exists_dot_eq {k : ℕ} (J : Measure (ℝ × EuclideanSpace ℝ (Fin k)))
    (G₀ B : ℝ × EuclideanSpace ℝ (Fin k) → ℝ) (hG₀m : AEStronglyMeasurable G₀ J)
    (hG₀B : ∀ z, |G₀ z| ≤ B z)
    (hB : ∀ v : EuclideanSpace ℝ (Fin k), Integrable (fun z => B z *
      (Real.exp (2 * dotProduct v z.2) + Real.exp (-(2 * dotProduct v z.2)))) J) :
    ∃ c : EuclideanSpace ℝ (Fin k), ∀ v : EuclideanSpace ℝ (Fin k),
      ∫ z, G₀ z * dotProduct v z.2 ∂J = dotProduct c v := by
  have hint : ∀ j : Fin k, Integrable (fun z => G₀ z * z.2 j) J := by
    intro j
    have hcj : Continuous fun z : ℝ × EuclideanSpace ℝ (Fin k) => z.2 j :=
      (PiLp.continuous_apply 2 _ j).comp continuous_snd
    refine (hB (EuclideanSpace.single j 1)).mono' (hG₀m.mul hcj.aestronglyMeasurable)
      (Eventually.of_forall fun z => ?_)
    have hd : dotProduct (EuclideanSpace.single j (1 : ℝ)) z.2 = z.2 j := by simp
    rw [hd, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hG₀B z) (abs_le_exp_add_exp _) (abs_nonneg _)
      ((abs_nonneg _).trans (hG₀B z))
  refine ⟨WithLp.toLp 2 (fun j => ∫ z, G₀ z * z.2 j ∂J), fun v => ?_⟩
  have : (fun z => G₀ z * dotProduct v z.2) = fun z => ∑ j, v j * (G₀ z * z.2 j) := by
    funext z
    simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this, integral_finsetSum _ (fun j _ => (hint j).const_mul _)]
  simp only [integral_const_mul, dotProduct]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]

/-- Integrals against the tilted law, as `J`-integrals. -/
private theorem integral_tilt {k : ℕ} (J : Measure (ℝ × EuclideanSpace ℝ (Fin k)))
    {a : ℝ × EuclideanSpace ℝ (Fin k) → ℝ} (ha : Measurable a) {g : ℝ → ℝ}
    (hg : Measurable g) :
    ∫ x, g x ∂((J.withDensity (fun z => ENNReal.ofReal (Real.exp (a z)))).map Prod.fst) =
      ∫ z, Real.exp (a z) * g z.1 ∂J := by
  rw [integral_map measurable_fst.aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

private theorem lintegral_tilt {k : ℕ} (J : Measure (ℝ × EuclideanSpace ℝ (Fin k)))
    {a : ℝ × EuclideanSpace ℝ (Fin k) → ℝ} (ha : Measurable a) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ x, g x ∂((J.withDensity (fun z => ENNReal.ofReal (Real.exp (a z)))).map Prod.fst) =
      ∫⁻ z, ENNReal.ofReal (Real.exp (a z)) * g z.1 ∂J := by
  rw [lintegral_map hg measurable_fst]
  exact lintegral_withDensity_eq_lintegral_mul J (by fun_prop) (hg.comp measurable_fst)

private theorem integrable_exp_dot {k : ℕ} (J : Measure (ℝ × EuclideanSpace ℝ (Fin k)))
    {σ2 : EuclideanSpace ℝ (Fin k) → ℝ}
    (hproj : ∀ w : EuclideanSpace ℝ (Fin k),
      J.map (fun z => dotProduct w z.2) = gaussianReal 0 (σ2 w).toNNReal)
    (w : EuclideanSpace ℝ (Fin k)) (r : ℝ) :
    Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin k) => Real.exp (r * dotProduct w z.2)) J := by
  have hi : Integrable (fun x : ℝ => Real.exp (r * x)) (J.map (fun z => dotProduct w z.2)) := by
    rw [hproj]; exact integrable_exp_mul_gaussianReal r
  rwa [integrable_map_measure hi.aestronglyMeasurable (by fun_prop)] at hi

/-- Part (1): if the shifted limit laws are the tilts of `J` and have means `κdot h`, then
`κdot` is linear. -/
private theorem linear_of_unbiased {k : ℕ} (κdot : EuclideanSpace ℝ (Fin k) → ℝ)
    (hk0 : κdot 0 = 0) (hks : ∀ v (c : ℝ), 0 < c → κdot (c • v) = c * κdot v)
    (σ2 : EuclideanSpace ℝ (Fin k) → ℝ) (hσ0 : ∀ v, 0 ≤ σ2 v)
    (hσs : ∀ v (c : ℝ), σ2 (c • v) = c ^ 2 * σ2 v)
    (J : Measure (ℝ × EuclideanSpace ℝ (Fin k))) (law : EuclideanSpace ℝ (Fin k) → Measure ℝ)
    (hrep : ∀ h, law h = (J.withDensity (fun z => ENNReal.ofReal
      (Real.exp (dotProduct h z.2 - (1 / 2 : ℝ) * σ2 h)))).map Prod.fst)
    (hint : ∀ h, Integrable (fun x : ℝ => x) (law h)) (hmean : ∀ h, ∫ x, x ∂(law h) = κdot h) :
    ∃ c : EuclideanSpace ℝ (Fin k), ∀ v, κdot v = dotProduct c v := by
  have hA : ∀ h : EuclideanSpace ℝ (Fin k), Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin k) =>
      Real.exp (dotProduct h z.2 - (1 / 2 : ℝ) * σ2 h) * z.1) J := by
    intro h
    have ha : Measurable fun z : ℝ × EuclideanSpace ℝ (Fin k) =>
        dotProduct h z.2 - (1 / 2 : ℝ) * σ2 h := by fun_prop
    have h1 := (hint h).hasFiniteIntegral
    rw [hrep h, HasFiniteIntegral, lintegral_tilt J ha (g := fun x : ℝ => ‖x‖ₑ) (by fun_prop)]
      at h1
    refine ⟨by fun_prop, ?_⟩
    rw [HasFiniteIntegral]
    convert h1 using 2 with z
    funext z
    rw [eNorm_mul, Real.eNorm_of_nonneg (Real.exp_pos _).le]
  have hσ00 : σ2 0 = 0 := by simpa using hσs 0 0
  have hexp : ∀ (t : ℝ) (v : EuclideanSpace ℝ (Fin k)) (z : ℝ × EuclideanSpace ℝ (Fin k)),
      dotProduct (t • v) z.2 - (1 / 2 : ℝ) * σ2 (t • v) =
        t * dotProduct v z.2 - (1 / 2 : ℝ) * t ^ 2 * σ2 v := by
    intro t v z; rw [dot_smul_left, hσs]; ring
  have hB : ∀ v : EuclideanSpace ℝ (Fin k), Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin k) =>
      |z.1| * (Real.exp (2 * dotProduct v z.2) + Real.exp (-(2 * dotProduct v z.2)))) J := by
    intro v
    have h1 := ((hA ((2 : ℝ) • v)).abs).const_mul (Real.exp ((1 / 2 : ℝ) * σ2 ((2 : ℝ) • v)))
    have h2 := ((hA ((-2 : ℝ) • v)).abs).const_mul (Real.exp ((1 / 2 : ℝ) * σ2 ((-2 : ℝ) • v)))
    refine (h1.add h2).congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.add_apply, abs_mul, abs_of_pos (Real.exp_pos _), dot_smul_left]
    rw [Real.exp_sub, Real.exp_sub]
    field_simp
  refine exists_dot_eq J (fun z => z.1) (fun z => |z.1|) (by fun_prop) (fun z => le_rfl) hB
    |>.imp fun c hc v => ?_
  rw [← hc v]
  have hlim := tendsto_tilt_slope J v (hσ0 v) (fun _ z => z.1) (fun z => z.1) (fun z => |z.1|)
    (fun _ => by fun_prop) (fun _ _ => le_rfl) (hB v) (Eventually.of_forall fun _ =>
      tendsto_const_nhds)
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : (0 : ℝ) < t := ht
  have h1 := hmean (t • v)
  rw [hrep, integral_tilt J (g := fun x : ℝ => x) (by fun_prop) measurable_id] at h1
  simp only [hexp] at h1
  have h0 := hmean 0
  rw [hrep, integral_tilt J (g := fun x : ℝ => x) (by fun_prop) measurable_id] at h0
  simp only [hσ00, dotProduct, mul_zero, sub_zero, Real.exp_zero, one_mul,
    WithLp.ofLp_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero] at h0
  have hi1 : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin k) =>
      Real.exp (t * dotProduct v z.2 - (1 / 2 : ℝ) * t ^ 2 * σ2 v) * z.1) J := by
    have := hA (t • v); simp only [hexp] at this; exact this
  have hi0 : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin k) => z.1) J := by
    have := hA 0
    simp only [hσ00, dotProduct, WithLp.ofLp_zero, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, mul_zero, sub_zero, Real.exp_zero, one_mul] at this
    exact this
  have e : (fun z : ℝ × EuclideanSpace ℝ (Fin k) =>
      z.1 * ((Real.exp (t * dotProduct v z.2 - (1 / 2 : ℝ) * t ^ 2 * σ2 v) - 1) / t)) =
      fun z => (Real.exp (t * dotProduct v z.2 - (1 / 2 : ℝ) * t ^ 2 * σ2 v) * z.1 - z.1) / t := by
    funext z; ring
  rw [e, integral_div, integral_sub hi1 hi0, h1, h0, hks v t ht0, hk0, sub_zero]
  field_simp

private theorem abs_arctan_le (x : ℝ) : |Real.arctan x| ≤ Real.pi / 2 :=
  abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan x).le, (Real.arctan_lt_pi_div_two x).le⟩

/-- Part (2): if every shift `L.map (· + κdot h)` of one law is a tilt of `J`, then `κdot` is
linear. The test function is `arctan`: `c ↦ ∫ arctan (x + c) dL` has a positive derivative at
`0`. -/
private theorem linear_of_regular {k : ℕ} (κdot : EuclideanSpace ℝ (Fin k) → ℝ)
    (hk0 : κdot 0 = 0) (hks : ∀ v (c : ℝ), 0 < c → κdot (c • v) = c * κdot v)
    (σ2 : EuclideanSpace ℝ (Fin k) → ℝ) (hσ0 : ∀ v, 0 ≤ σ2 v)
    (hσs : ∀ v (c : ℝ), σ2 (c • v) = c ^ 2 * σ2 v)
    (J : Measure (ℝ × EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure J]
    (hproj : ∀ w : EuclideanSpace ℝ (Fin k),
      J.map (fun z => dotProduct w z.2) = gaussianReal 0 (σ2 w).toNNReal)
    (L : Measure ℝ) [IsProbabilityMeasure L]
    (hrep : ∀ h, L.map (fun x => x + κdot h) = (J.withDensity (fun z => ENNReal.ofReal
      (Real.exp (dotProduct h z.2 - (1 / 2 : ℝ) * σ2 h)))).map Prod.fst) :
    ∃ c : EuclideanSpace ℝ (Fin k), ∀ v, κdot v = dotProduct c v := by
  set Φ : ℝ → ℝ := fun c => ∫ x, Real.arctan (x + c) ∂L with hΦ
  set D : ℝ := ∫ x, 1 / (1 + x ^ 2) ∂L with hD
  have hD0 : 0 < D := by
    have hpos : ∀ x : ℝ, 0 < 1 / (1 + x ^ 2) := fun x => by positivity
    have hcont : Continuous (fun x : ℝ => 1 / (1 + x ^ 2)) :=
      Continuous.div (f := fun _ => (1 : ℝ)) (g := fun x : ℝ => 1 + x ^ 2) continuous_const
        (by fun_prop) (fun x => by positivity)
    have hi : Integrable (fun x : ℝ => 1 / (1 + x ^ 2)) L :=
      Integrable.of_bound hcont.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (hpos x), div_le_one (by positivity)]
        nlinarith [sq_nonneg x])
    rw [hD, integral_pos_iff_support_of_nonneg (fun x => (hpos x).le) hi]
    have : Function.support (fun x : ℝ => 1 / (1 + x ^ 2)) = Set.univ :=
      Set.eq_univ_of_forall fun x => (hpos x).ne'
    rw [this, measure_univ]; exact one_pos
  have hΦd : HasDerivAt Φ D 0 := by
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := L) (x₀ := (0 : ℝ))
      (F := fun c x => Real.arctan (x + c)) (F' := fun c x => 1 / (1 + (x + c) ^ 2))
      (bound := fun _ => 1) (s := Set.univ) Filter.univ_mem
      (Eventually.of_forall fun c => by fun_prop)
      (Integrable.of_bound (by fun_prop) (Real.pi / 2) (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact abs_arctan_le _))
      (Continuous.div (f := fun _ => (1 : ℝ)) (g := fun x : ℝ => 1 + (x + 0) ^ 2)
        continuous_const (by fun_prop) (fun x => by positivity)).aestronglyMeasurable
      (Eventually.of_forall fun x c _ => by
        rw [Real.norm_eq_abs, abs_of_pos (by positivity), div_le_one (by positivity)]
        nlinarith [sq_nonneg (x + c)])
      (integrable_const _)
      (Eventually.of_forall fun x c _ => by
        have := ((hasDerivAt_id c).const_add x).arctan
        simpa using this)
    simpa [hΦ, hD] using h.2
  have hval : ∀ h, Φ (κdot h) = ∫ z, Real.exp (dotProduct h z.2 - (1 / 2 : ℝ) * σ2 h) *
      Real.arctan z.1 ∂J := by
    intro h
    rw [← integral_tilt J (by fun_prop) Real.continuous_arctan.measurable, ← hrep h,
      integral_map (by fun_prop) Real.continuous_arctan.aestronglyMeasurable]
  have hσ00 : σ2 0 = 0 := by simpa using hσs 0 0
  have hexp : ∀ (t : ℝ) (v : EuclideanSpace ℝ (Fin k)) (z : ℝ × EuclideanSpace ℝ (Fin k)),
      dotProduct (t • v) z.2 - (1 / 2 : ℝ) * σ2 (t • v) =
        t * dotProduct v z.2 - (1 / 2 : ℝ) * t ^ 2 * σ2 v := by
    intro t v z; rw [dot_smul_left, hσs]; ring
  have hB : ∀ v : EuclideanSpace ℝ (Fin k), Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin k) =>
      Real.pi / 2 * (Real.exp (2 * dotProduct v z.2) + Real.exp (-(2 * dotProduct v z.2)))) J := by
    intro v
    refine ((integrable_exp_dot J hproj v 2).add ?_).const_mul _
    simpa using integrable_exp_dot J hproj v (-2)
  obtain ⟨c, hc⟩ := exists_dot_eq J (fun z => Real.arctan z.1) (fun _ => Real.pi / 2)
    (by fun_prop) (fun z => abs_arctan_le _) hB
  refine ⟨D⁻¹ • c, fun v => ?_⟩
  have hlimA := tendsto_tilt_slope J v (hσ0 v) (fun _ z => Real.arctan z.1)
    (fun z => Real.arctan z.1) (fun _ => Real.pi / 2) (fun _ => by fun_prop)
    (fun _ z => abs_arctan_le _) (hB v) (Eventually.of_forall fun _ => tendsto_const_nhds)
  have hlimB : Tendsto (fun t => (Φ (t * κdot v) - Φ 0) / t) (𝓝[>] 0) (𝓝 (D * κdot v)) := by
    have h1 : HasDerivAt (fun t => Φ (t * κdot v)) (D * κdot v) 0 := by
      have hΦd' : HasDerivAt Φ D (0 * κdot v) := by rw [zero_mul]; exact hΦd
      have hlin : HasDerivAt (fun t : ℝ => t * κdot v) (κdot v) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (κdot v)
      exact hΦd'.comp (0 : ℝ) hlin
    have := h1.tendsto_slope_zero
    simp only [zero_add, zero_mul, smul_eq_mul] at this
    refine (this.mono_left (nhdsWithin_mono _ fun t ht => ne_of_gt ht)).congr fun t => ?_
    ring
  have heq : ∀ᶠ t in 𝓝[>] (0 : ℝ), (Φ (t * κdot v) - Φ 0) / t =
      ∫ z, Real.arctan z.1 * ((Real.exp (t * dotProduct v z.2 - (1 / 2 : ℝ) * t ^ 2 * σ2 v) - 1)
        / t) ∂J := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : (0 : ℝ) < t := ht
    have h1 := hval (t • v)
    rw [hks v t ht0] at h1
    simp only [hexp] at h1
    have h0 := hval 0
    rw [hk0] at h0
    simp only [hσ00, dotProduct, WithLp.ofLp_zero, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, mul_zero, sub_zero, Real.exp_zero, one_mul] at h0
    have hi1 : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin k) =>
        Real.exp (t * dotProduct v z.2 - (1 / 2 : ℝ) * t ^ 2 * σ2 v) * Real.arctan z.1) J := by
      have he : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin k) =>
          Real.exp (t * dotProduct v z.2 - (1 / 2 : ℝ) * t ^ 2 * σ2 v)) J := by
        have := (integrable_exp_dot J hproj v t).div_const (Real.exp ((1 / 2 : ℝ) * t ^ 2 * σ2 v))
        refine this.congr (Eventually.of_forall fun z => ?_)
        simp only [Real.exp_sub]
      refine he.mul_bdd (c := Real.pi / 2) (by fun_prop) (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs]; exact abs_arctan_le _
    have hi0 : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin k) => Real.arctan z.1) J :=
      Integrable.of_bound (by fun_prop) (Real.pi / 2) (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]; exact abs_arctan_le _)
    have e : (fun z : ℝ × EuclideanSpace ℝ (Fin k) => Real.arctan z.1 *
        ((Real.exp (t * dotProduct v z.2 - (1 / 2 : ℝ) * t ^ 2 * σ2 v) - 1) / t)) =
        fun z => (Real.exp (t * dotProduct v z.2 - (1 / 2 : ℝ) * t ^ 2 * σ2 v) *
          Real.arctan z.1 - Real.arctan z.1) / t := by
      funext z; ring
    rw [e, integral_div, integral_sub hi1 hi0, ← h1, ← h0]
  have key := tendsto_nhds_unique (hlimB.congr' heq) hlimA
  rw [hc v] at key
  have : dotProduct (D⁻¹ • c) v = D⁻¹ * dotProduct c v := by
    simp [dotProduct, Finset.mul_sum, mul_assoc]
  rw [this, ← key]
  field_simp

/-- Part (3): if the shifted limit laws are tilts of `J`, all assign mass `α` to `(-∞, κdot h]`,
and the distribution function at `h = 0` has a positive derivative at `0`, then `κdot` is
linear. -/
private theorem linear_of_quantile {k : ℕ} (κdot : EuclideanSpace ℝ (Fin k) → ℝ)
    (hk0 : κdot 0 = 0) (hks : ∀ v (c : ℝ), 0 < c → κdot (c • v) = c * κdot v)
    (σ2 : EuclideanSpace ℝ (Fin k) → ℝ) (hσ0 : ∀ v, 0 ≤ σ2 v)
    (hσs : ∀ v (c : ℝ), σ2 (c • v) = c ^ 2 * σ2 v)
    (J : Measure (ℝ × EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure J]
    (hproj : ∀ w : EuclideanSpace ℝ (Fin k),
      J.map (fun z => dotProduct w z.2) = gaussianReal 0 (σ2 w).toNNReal)
    (L : EuclideanSpace ℝ (Fin k) → Measure ℝ) [∀ h, IsProbabilityMeasure (L h)]
    (hrep : ∀ h, (L h).map (fun x => x + κdot h) = (J.withDensity (fun z => ENNReal.ofReal
      (Real.exp (dotProduct h z.2 - (1 / 2 : ℝ) * σ2 h)))).map Prod.fst)
    {α : ℝ} (hα0 : 0 ≤ α) (hα : ∀ h, (L h) (Set.Iic 0) = ENNReal.ofReal α)
    {F' : ℝ} (hF' : 0 < F') (hD : HasDerivAt (fun x => ((L 0) (Set.Iic x)).toReal) F' 0) :
    ∃ c : EuclideanSpace ℝ (Fin k), ∀ v, κdot v = dotProduct c v := by
  set F₀ : ℝ → ℝ := fun x => ((L 0) (Set.Iic x)).toReal with hF₀
  have hσ00 : σ2 0 = 0 := by simpa using hσs 0 0
  have hexp : ∀ (t : ℝ) (v : EuclideanSpace ℝ (Fin k)) (z : ℝ × EuclideanSpace ℝ (Fin k)),
      dotProduct (t • v) z.2 - (1 / 2 : ℝ) * σ2 (t • v) =
        t * dotProduct v z.2 - (1 / 2 : ℝ) * t ^ 2 * σ2 v := by
    intro t v z; rw [dot_smul_left, hσs]; ring
  have hL0 : L 0 = J.map Prod.fst := by
    have h := hrep 0
    rw [hk0] at h
    simp only [add_zero, Measure.map_id', hσ00, dotProduct, WithLp.ofLp_zero, Pi.zero_apply,
      zero_mul, Finset.sum_const_zero, mul_zero, sub_zero, Real.exp_zero,
      ENNReal.ofReal_one] at h
    rw [h]
    congr 1
    exact withDensity_one
  have hind : ∀ c : ℝ, Measurable ((Set.Iic c).indicator (1 : ℝ → ℝ)) := fun c =>
    measurable_const.indicator measurableSet_Iic
  have hF0 : ∀ c, F₀ c = ∫ z, (Set.Iic c).indicator 1 z.1 ∂J := by
    intro c
    rw [← integral_map measurable_fst.aemeasurable (hind c).aestronglyMeasurable,
      integral_indicator_one measurableSet_Iic, ← hL0]
    rfl
  have hq : ∀ h : EuclideanSpace ℝ (Fin k), α = ∫ z, Real.exp (dotProduct h z.2 -
      (1 / 2 : ℝ) * σ2 h) *
      (Set.Iic (κdot h)).indicator 1 z.1 ∂J := by
    intro h
    rw [← integral_tilt J (by fun_prop) (hind _), ← hrep h, integral_indicator_one
      measurableSet_Iic, measureReal_def, Measure.map_apply (measurable_add_const _)
      measurableSet_Iic]
    have : (fun x => x + κdot h) ⁻¹' Set.Iic (κdot h) = Set.Iic 0 := by
      ext x; simp
    rw [this, hα h, ENNReal.toReal_ofReal hα0]
  have hFα : F₀ 0 = α := by simp only [hF₀, hα 0, ENNReal.toReal_ofReal hα0]
  -- no atom at `0`
  have hatom : J {z | z.1 = 0} = 0 := by
    have hset : {z : ℝ × EuclideanSpace ℝ (Fin k) | z.1 = 0} = Prod.fst ⁻¹' {0} := rfl
    rw [hset, ← Measure.map_apply measurable_fst (measurableSet_singleton 0), ← hL0]
    have hcont : Tendsto (fun δ : ℝ => F₀ 0 - F₀ (-δ)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun δ : ℝ => -δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      have h2 := hD.continuousAt.tendsto.comp h1
      simpa using h2.const_sub (F₀ 0)
    have hle : ∀ δ : ℝ, 0 < δ → ((L 0) {0}).toReal ≤ F₀ 0 - F₀ (-δ) := by
      intro δ hδ
      have hsub : ({0} : Set ℝ) ⊆ Set.Iic 0 \ Set.Iic (-δ) := by
        intro x hx; simp only [Set.mem_singleton_iff] at hx; subst hx
        simp only [Set.mem_sdiff, Set.mem_Iic, le_refl, true_and, not_le]; linarith
      have h1 := measure_mono (μ := L 0) hsub
      rw [measure_sdiff (Set.Iic_subset_Iic.2 (by linarith)) measurableSet_Iic.nullMeasurableSet
        (measure_ne_top _ _)] at h1
      simp only [hF₀]
      rw [← ENNReal.toReal_sub_of_le (measure_mono (Set.Iic_subset_Iic.2 (by linarith)))
        (measure_ne_top _ _)]
      exact ENNReal.toReal_mono (by finiteness) h1
    have h0 : ((L 0) {0}).toReal ≤ 0 := ge_of_tendsto hcont (by
      filter_upwards [self_mem_nhdsWithin] with δ hδ using hle δ hδ)
    have := (ENNReal.toReal_eq_zero_iff _).1 (le_antisymm h0 ENNReal.toReal_nonneg)
    rcases this with h | h
    · exact h
    · exact absurd h (measure_ne_top _ _)
  have hB : ∀ v : EuclideanSpace ℝ (Fin k), Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin k) =>
      (1 : ℝ) * (Real.exp (2 * dotProduct v z.2) + Real.exp (-(2 * dotProduct v z.2)))) J := by
    intro v
    refine ((integrable_exp_dot J hproj v 2).add ?_).const_mul _
    simpa using integrable_exp_dot J hproj v (-2)
  have hGB : ∀ (c : ℝ) (x : ℝ), |(Set.Iic c).indicator (1 : ℝ → ℝ) x| ≤ 1 := by
    intro c x
    by_cases hx : x ∈ Set.Iic c
    · rw [Set.indicator_of_mem hx]; simp
    · rw [Set.indicator_of_notMem hx]; simp
  obtain ⟨c, hc⟩ := exists_dot_eq J (fun z => (Set.Iic 0).indicator (1 : ℝ → ℝ) z.1) (fun _ => 1)
    ((hind 0).comp measurable_fst).aestronglyMeasurable (fun z => hGB 0 _) hB
  refine ⟨(-F')⁻¹ • c, fun v => ?_⟩
  set κ := κdot v with hκ
  have hG0 : ∀ᵐ z ∂J, Tendsto (fun t : ℝ => (Set.Iic (t * κ)).indicator (1 : ℝ → ℝ) z.1)
      (𝓝[>] 0) (𝓝 ((Set.Iic 0).indicator 1 z.1)) := by
    have hne : ∀ᵐ z ∂J, z.1 ≠ 0 := by
      rw [ae_iff]; simpa using hatom
    filter_upwards [hne] with z hz
    refine tendsto_const_nhds.congr' ?_
    have ht : Tendsto (fun t : ℝ => t * κ) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using h0.mul_const κ
    filter_upwards [ht.eventually (Metric.ball_mem_nhds 0 (abs_pos.2 hz))] with t htz
    rw [Real.dist_eq, sub_zero] at htz
    have h1 := abs_lt.1 htz
    by_cases hz0 : z.1 < 0
    · rw [Set.indicator_of_mem (show z.1 ∈ Set.Iic 0 from hz0.le),
        Set.indicator_of_mem (show z.1 ∈ Set.Iic (t * κ) by
          rw [abs_of_neg hz0] at h1; simp only [Set.mem_Iic]; linarith)]
    · have hz1 : 0 < z.1 := lt_of_le_of_ne (not_lt.1 hz0) (Ne.symm hz)
      rw [Set.indicator_of_notMem (show z.1 ∉ Set.Iic 0 by simp [hz1]),
        Set.indicator_of_notMem (show z.1 ∉ Set.Iic (t * κ) by
          rw [abs_of_pos hz1] at h1; simp only [Set.mem_Iic, not_le]; linarith)]
  have hlimA := tendsto_tilt_slope J v (hσ0 v)
    (fun t z => (Set.Iic (t * κ)).indicator (1 : ℝ → ℝ) z.1)
    (fun z => (Set.Iic 0).indicator (1 : ℝ → ℝ) z.1) (fun _ => 1)
    (fun t => ((hind _).comp measurable_fst).aestronglyMeasurable) (fun t z => hGB _ _) (hB v)
    hG0
  have hlimB : Tendsto (fun t => (α - F₀ (t * κ)) / t) (𝓝[>] 0) (𝓝 (-(F' * κ))) := by
    have h1 : HasDerivAt (fun t => F₀ (t * κ)) (F' * κ) 0 := by
      have hD' : HasDerivAt F₀ F' (0 * κ) := by rw [zero_mul]; exact hD
      have hlin : HasDerivAt (fun t : ℝ => t * κ) κ 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const κ
      exact hD'.comp (0 : ℝ) hlin
    have := h1.tendsto_slope_zero.neg
    simp only [zero_add, zero_mul, smul_eq_mul, hFα] at this
    refine (this.mono_left (nhdsWithin_mono _ fun t ht => ne_of_gt ht)).congr fun t => ?_
    ring
  have heq : ∀ᶠ t in 𝓝[>] (0 : ℝ), (α - F₀ (t * κ)) / t =
      ∫ z, (Set.Iic (t * κ)).indicator (1 : ℝ → ℝ) z.1 *
        ((Real.exp (t * dotProduct v z.2 - (1 / 2 : ℝ) * t ^ 2 * σ2 v) - 1) / t) ∂J := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : (0 : ℝ) < t := ht
    have h1 := hq (t • v)
    rw [hks v t ht0] at h1
    simp only [hexp] at h1
    have he : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin k) =>
        Real.exp (t * dotProduct v z.2 - (1 / 2 : ℝ) * t ^ 2 * σ2 v)) J := by
      have := (integrable_exp_dot J hproj v t).div_const (Real.exp ((1 / 2 : ℝ) * t ^ 2 * σ2 v))
      refine this.congr (Eventually.of_forall fun z => ?_)
      simp only [Real.exp_sub]
    have hi1 : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin k) =>
        Real.exp (t * dotProduct v z.2 - (1 / 2 : ℝ) * t ^ 2 * σ2 v) *
          (Set.Iic (t * κ)).indicator (1 : ℝ → ℝ) z.1) J :=
      he.mul_bdd (c := 1) ((hind _).comp measurable_fst).aestronglyMeasurable
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hGB _ _)
    have hi0 : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin k) =>
        (Set.Iic (t * κ)).indicator (1 : ℝ → ℝ) z.1) J :=
      Integrable.of_bound ((hind _).comp measurable_fst).aestronglyMeasurable 1
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hGB _ _)
    have e : (fun z : ℝ × EuclideanSpace ℝ (Fin k) => (Set.Iic (t * κ)).indicator (1 : ℝ → ℝ) z.1 *
        ((Real.exp (t * dotProduct v z.2 - (1 / 2 : ℝ) * t ^ 2 * σ2 v) - 1) / t)) =
        fun z => (Real.exp (t * dotProduct v z.2 - (1 / 2 : ℝ) * t ^ 2 * σ2 v) *
          (Set.Iic (t * κ)).indicator (1 : ℝ → ℝ) z.1 -
            (Set.Iic (t * κ)).indicator (1 : ℝ → ℝ) z.1) / t := by
      funext z; ring
    rw [e, integral_div, integral_sub hi1 hi0, ← h1, ← hF0]
  have key := tendsto_nhds_unique (hlimB.congr' heq) hlimA
  rw [hc v] at key
  have : dotProduct ((-F')⁻¹ • c) v = (-F')⁻¹ * dotProduct c v := by
    simp [dotProduct, Finset.mul_sum, mul_assoc]
  rw [this, ← key]
  field_simp

end Final

end Proof

/-- **No locally asymptotically unbiased or regular estimators of a nondifferentiable functional,
for a model differentiable in quadratic mean.** Let `P` be a family of probability measures on
`𝒴` indexed by `ℝᵏ`, let `θ₀ ∈ ℝᵏ`, and let `s : 𝒴 → ℝᵏ` be a measurable score such that every
product `sᵢ sⱼ` is integrable under `P θ₀`. Suppose that `P` is differentiable in quadratic mean
at `θ₀` with score `s`: writing `pₕ` and `p₀` for the densities of `P (θ₀ + h)` and `P θ₀` with
respect to `ν = P (θ₀ + h) + P θ₀`, `∫ (√pₕ - √p₀ - (h ⬝ᵥ s) √p₀ / 2)² dν / ‖h‖² → 0` as
`h → 0` with `h ≠ 0`. Let `κ : ℝᵏ → ℝ` have the one-sided directional derivative
`κdot h = lim_{t → 0⁺} (κ (θ₀ + t • h) - κ θ₀) / t` in every direction `h`, and suppose that
`κdot` is not linear: no `c ∈ ℝᵏ` has `κdot h = c ⬝ᵥ h` for every `h`. Say that a sequence of
measurable estimators `T n : 𝒴ⁿ → ℝ` has limit laws `L h` if `HasLimitLaw 𝒴 P θ₀ κ T h (L h)`
holds for every `h`: under the law `iidSample 𝒴 P θ₀ h n` of an i.i.d. sample of size `n` from
`P (θ₀ + h / √n)`, `√n (T n - κ (θ₀ + h / √n))` converges weakly to `L h`. Then:
(1) no estimator sequence has limit laws that are all integrable with mean `0`;
(2) no estimator sequence has limit laws `L h = L` that do not depend on `h`;
(3) for every `α ∈ (0, 1)`, no estimator sequence both has limit laws with `L h (-∞, 0] = α`
for every `h` and has `√n (T n - κ θ₀)` converging weakly, under `iidSample 𝒴 P θ₀ 0 n`, to a
law `L₀` whose distribution function `x ↦ L₀ (-∞, x]` has a positive derivative at `0`.

The source states the theorem for a model on a nonempty open set `Θ ∋ θ₀` whose Fisher
information matrix `E_{θ₀}[s sᵀ]` is nonsingular; here `P` and `κ` are defined on all of `ℝᵏ`,
and the statement without the nonsingularity is derived here. The measurability of the score and
of the estimators, and the existence of the means in (1), are implicit in the source.

Source: [K. Hirano and J. R. Porter, *Impossibility results for nondifferentiable functionals*
(§3.1, model (1), Assumptions 1 and 2, display (2) and the estimator properties, pp. 1774–1775;
§3.2, Theorem 2, p. 1778)][hirano2012impossibility]. -/
public theorem no_unbiased_or_regular_estimator_of_nondifferentiable_of_dqm
    {k : ℕ} (𝒴 : Type*) [MeasurableSpace 𝒴]
    (θ₀ : EuclideanSpace ℝ (Fin k))
    (P : EuclideanSpace ℝ (Fin k) → ProbabilityMeasure 𝒴)
    (s : 𝒴 → EuclideanSpace ℝ (Fin k)) (hs : Measurable s)
    (hInt : ∀ i j : Fin k,
      Integrable (fun y => (s y) i * (s y) j) (P θ₀ : Measure 𝒴))
    (hDQM : Tendsto (fun h : EuclideanSpace ℝ (Fin k) =>
      let ν : Measure 𝒴 := (P (θ₀ + h) : Measure 𝒴) + (P θ₀ : Measure 𝒴)
      let pₕ : 𝒴 → ℝ := fun y => ((P (θ₀ + h) : Measure 𝒴).rnDeriv ν y).toReal
      let p₀ : 𝒴 → ℝ := fun y => ((P θ₀ : Measure 𝒴).rnDeriv ν y).toReal
      (∫⁻ y, ENNReal.ofReal ((Real.sqrt (pₕ y) - Real.sqrt (p₀ y) -
        (1 / 2 : ℝ) * dotProduct h (s y) * Real.sqrt (p₀ y)) ^ 2) ∂ν)
        / ENNReal.ofReal (‖h‖ ^ 2)) (𝓝[≠] 0) (𝓝 0))
    (κ : EuclideanSpace ℝ (Fin k) → ℝ)
    (κdot : EuclideanSpace ℝ (Fin k) → ℝ)
    (hdir : ∀ h : EuclideanSpace ℝ (Fin k),
      Tendsto (fun t : ℝ => (κ (θ₀ + t • h) - κ θ₀) / t) (𝓝[>] 0) (𝓝 (κdot h)))
    (hNonlin : ¬ ∃ c : EuclideanSpace ℝ (Fin k),
      ∀ h, κdot h = dotProduct c h) :
    (¬ ∃ (T : ∀ n, (Fin n → 𝒴) → ℝ)
        (L : EuclideanSpace ℝ (Fin k) → ProbabilityMeasure ℝ),
      (∀ n, Measurable (T n)) ∧
      (∀ h, HasLimitLaw 𝒴 P θ₀ κ T h (L h)) ∧
      (∀ h, Integrable (fun x : ℝ => x) (L h : Measure ℝ)) ∧
      (∀ h, ∫ x, x ∂(L h : Measure ℝ) = 0)) ∧
    (¬ ∃ (T : ∀ n, (Fin n → 𝒴) → ℝ) (L : ProbabilityMeasure ℝ),
      (∀ n, Measurable (T n)) ∧
      (∀ h, HasLimitLaw 𝒴 P θ₀ κ T h L)) ∧
    (∀ α : ℝ, 0 < α → α < 1 →
      ¬ ∃ (T : ∀ n, (Fin n → 𝒴) → ℝ)
        (L : EuclideanSpace ℝ (Fin k) → ProbabilityMeasure ℝ)
        (L₀ : ProbabilityMeasure ℝ),
        (∀ n, Measurable (T n)) ∧
        (∀ h, HasLimitLaw 𝒴 P θ₀ κ T h (L h)) ∧
        (∀ h, (L h : Measure ℝ) (Set.Iic 0) = ENNReal.ofReal α) ∧
        Tendsto (fun n => (iidSample 𝒴 P θ₀ 0 n).map
          (fun ω => Real.sqrt (n : ℝ) * (T n ω - κ θ₀))) atTop (𝓝 L₀) ∧
        ∃ F' : ℝ, 0 < F' ∧
          HasDerivAt (fun x : ℝ => ((L₀ : Measure ℝ) (Set.Iic x)).toReal) F' 0) := by
  have hk0 := kdot_zero θ₀ κ κdot hdir
  have hks : ∀ v (c : ℝ), 0 < c → κdot (c • v) = c * κdot v := fun v c hc =>
    kdot_smul θ₀ κ κdot hdir v hc
  have hσ0 : ∀ v : EuclideanSpace ℝ (Fin k),
      0 ≤ ∫ y, dotProduct v (s y) ^ 2 ∂(P θ₀ : Measure 𝒴) := fun v =>
    integral_nonneg fun _ => sq_nonneg _
  have hσs : ∀ (v : EuclideanSpace ℝ (Fin k)) (c : ℝ),
      ∫ y, dotProduct (c • v) (s y) ^ 2 ∂(P θ₀ : Measure 𝒴) =
        c ^ 2 * ∫ y, dotProduct v (s y) ^ 2 ∂(P θ₀ : Measure 𝒴) := by
    intro v c
    simp_rw [dot_smul_left, mul_pow]
    rw [integral_const_mul]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨T, L, hT, hL, hLint, hLmean⟩
    obtain ⟨J, -, hrep⟩ := representation P θ₀ s hs hInt hDQM κ κdot hdir T hT L hL
    refine hNonlin (linear_of_unbiased κdot hk0 hks _ hσ0 hσs J
      (fun h => ((L h).map (fun x => x + κdot h) : Measure ℝ)) hrep (fun h => ?_) (fun h => ?_))
    · rw [ProbabilityMeasure.toMeasure_map, integrable_map_measure (g := fun x : ℝ => x)
        aestronglyMeasurable_id (measurable_add_const _).aemeasurable]
      exact (hLint h).add (integrable_const _)
    · rw [ProbabilityMeasure.toMeasure_map, integral_map (f := fun x : ℝ => x)
        (measurable_add_const _).aemeasurable aestronglyMeasurable_id,
        integral_add (hLint h) (integrable_const _), hLmean h]
      simp
  · rintro ⟨T, L, hT, hL⟩
    obtain ⟨J, hproj, hrep⟩ := representation P θ₀ s hs hInt hDQM κ κdot hdir T hT
      (fun _ => L) hL
    exact hNonlin (linear_of_regular κdot hk0 hks _ hσ0 hσs J hproj L hrep)
  · intro α hα0 _ ⟨T, L, L₀, hT, hL, hα, hL₀, F', hF', hD⟩
    obtain ⟨J, hproj, hrep⟩ := representation P θ₀ s hs hInt hDQM κ κdot hdir T hT L hL
    have hL0 : L₀ = L 0 := by
      have h := hL 0
      simp only [HasLimitLaw, smul_zero, add_zero] at h
      exact tendsto_nhds_unique hL₀ h
    subst hL0
    exact hNonlin (linear_of_quantile κdot hk0 hks _ hσ0 hσs J hproj (fun h => (L h : Measure ℝ))
      hrep hα0.le hα hF' hD)

-- `hΘ`, `hθ₀` and `hFisher` are unused: the general theorem above holds without them.
set_option linter.unusedVariables false in
/-- Under differentiability in quadratic mean at `θ₀` with nonsingular Fisher information
(Assumption 1) and one-sided directional derivatives of `κ` in every direction
(Assumption 2), if the directional-derivative map `κdot` is not linear in `h`, then:
(1) no estimator sequence is locally asymptotically unbiased for `κ`;
(2) no estimator sequence is regular for `κ`;
(3) for every `α ∈ (0, 1)`, no locally asymptotically `α`-quantile unbiased estimator
sequence has `√n (Tₙ - κ(θ₀))` converging weakly under `θ₀` to a law whose distribution
function has a positive derivative at `0`.
Here `P` and `κ` are total maps on `ℝᵏ` extending the model on `Θ`; `iidSample` is the
i.i.d. product law at the local parameter `θ₀ + h / √n`; measurability of the score and
the estimators and finiteness of the Fisher information and of the limit-law means are the
source's standard conditions.

Source: K. Hirano and J. R. Porter, "Impossibility results for nondifferentiable
functionals", *Econometrica* 80(4), 1769–1790 (2012), Theorem 2 (with Assumptions 1–2
and the estimator properties of §3.1). https://doi.org/10.3982/ECTA8681 -/
@[nolint unusedArguments]
public theorem no_unbiased_or_regular_estimator_of_nondifferentiable
    {k : ℕ} (𝒴 : Type*) [MeasurableSpace 𝒴]
    (Θ : Set (EuclideanSpace ℝ (Fin k))) (hΘ : IsOpen Θ)
    (θ₀ : EuclideanSpace ℝ (Fin k)) (hθ₀ : θ₀ ∈ Θ)
    (P : EuclideanSpace ℝ (Fin k) → ProbabilityMeasure 𝒴)
    (s : 𝒴 → EuclideanSpace ℝ (Fin k)) (hs : Measurable s)
    (hInt : ∀ i j : Fin k,
      Integrable (fun y => (s y) i * (s y) j) (P θ₀ : Measure 𝒴))
    (hFisher : Matrix.det
      (fun i j => ∫ y, (s y) i * (s y) j ∂(P θ₀ : Measure 𝒴)) ≠ 0)
    (hDQM : Tendsto (fun h : EuclideanSpace ℝ (Fin k) =>
      let ν : Measure 𝒴 := (P (θ₀ + h) : Measure 𝒴) + (P θ₀ : Measure 𝒴)
      let pₕ : 𝒴 → ℝ := fun y => ((P (θ₀ + h) : Measure 𝒴).rnDeriv ν y).toReal
      let p₀ : 𝒴 → ℝ := fun y => ((P θ₀ : Measure 𝒴).rnDeriv ν y).toReal
      (∫⁻ y, ENNReal.ofReal ((Real.sqrt (pₕ y) - Real.sqrt (p₀ y) -
        (1 / 2 : ℝ) * dotProduct h (s y) * Real.sqrt (p₀ y)) ^ 2) ∂ν)
        / ENNReal.ofReal (‖h‖ ^ 2)) (𝓝[≠] 0) (𝓝 0))
    (κ : EuclideanSpace ℝ (Fin k) → ℝ)
    (κdot : EuclideanSpace ℝ (Fin k) → ℝ)
    (hdir : ∀ h : EuclideanSpace ℝ (Fin k),
      Tendsto (fun t : ℝ => (κ (θ₀ + t • h) - κ θ₀) / t) (𝓝[>] 0) (𝓝 (κdot h)))
    (hNonlin : ¬ ∃ c : EuclideanSpace ℝ (Fin k),
      ∀ h, κdot h = dotProduct c h) :
    (¬ ∃ (T : ∀ n, (Fin n → 𝒴) → ℝ)
        (L : EuclideanSpace ℝ (Fin k) → ProbabilityMeasure ℝ),
      (∀ n, Measurable (T n)) ∧
      (∀ h, HasLimitLaw 𝒴 P θ₀ κ T h (L h)) ∧
      (∀ h, Integrable (fun x : ℝ => x) (L h : Measure ℝ)) ∧
      (∀ h, ∫ x, x ∂(L h : Measure ℝ) = 0)) ∧
    (¬ ∃ (T : ∀ n, (Fin n → 𝒴) → ℝ) (L : ProbabilityMeasure ℝ),
      (∀ n, Measurable (T n)) ∧
      (∀ h, HasLimitLaw 𝒴 P θ₀ κ T h L)) ∧
    (∀ α : ℝ, 0 < α → α < 1 →
      ¬ ∃ (T : ∀ n, (Fin n → 𝒴) → ℝ)
        (L : EuclideanSpace ℝ (Fin k) → ProbabilityMeasure ℝ)
        (L₀ : ProbabilityMeasure ℝ),
        (∀ n, Measurable (T n)) ∧
        (∀ h, HasLimitLaw 𝒴 P θ₀ κ T h (L h)) ∧
        (∀ h, (L h : Measure ℝ) (Set.Iic 0) = ENNReal.ofReal α) ∧
        Tendsto (fun n => (iidSample 𝒴 P θ₀ 0 n).map
          (fun ω => Real.sqrt (n : ℝ) * (T n ω - κ θ₀))) atTop (𝓝 L₀) ∧
        ∃ F' : ℝ, 0 < F' ∧
          HasDerivAt (fun x : ℝ => ((L₀ : Measure ℝ) (Set.Iic x)).toReal) F' 0) :=
  no_unbiased_or_regular_estimator_of_nondifferentiable_of_dqm 𝒴 θ₀ P s hs hInt hDQM κ κdot hdir
    hNonlin

end WantedExt.Economics.NondifferentiableFunctionalImpossibility
