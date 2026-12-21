/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Order.Filter.Extr
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Joint analysis for two-stage case–control association designs

A fraction `π ∈ (0, 1)` of cases and controls is genotyped at all `M` markers; the markers
whose first-stage statistic passes the gate `|Z₁| > c₁` are genotyped on the remaining
fraction, and each marker is tested with the joint statistic
`jointStatistic π Z₁ Z₂ = √π Z₁ + √(1 - π) Z₂`.

This module provides `jointStatistic`, the bivariate null law `jointNullLaw` with
correlation `√π`, the rejection region `rejectionRegion`, the stage-two selection
`passingMarkers` and the realized cost `genotypingCost`, and proves
`jointAnalysis_twoStage`: under standard-normal null limits with independent stage
samples, the pair of first-stage and joint statistics converges in distribution to
`jointNullLaw π` (via characteristic functions and Lévy's continuity theorem), the
marker-wise rejection probability converges to its value under that law (via the
Portmanteau theorem, since the rejection region has null boundary), and the expected
genotyping cost splits into the stage-one cost plus the expected stage-two cost.

Sources: S. A. Stanhope and A. D. Skol, "Improved minimum cost and maximum power two stage
genome-wide association study designs", PLoS ONE 7 (2012), e42367,
https://doi.org/10.1371/journal.pone.0042367, Methods (statistics, critical values, cost and power
optimization); A. D. Skol, L. J. Scott, G. R. Abecasis and M. Boehnke, "Joint analysis is more
efficient than replication-based analysis for two-stage genome-wide association studies",
Nature Genetics 38 (2006), 209–213, https://doi.org/10.1038/ng1706.
-/

@[expose] public noncomputable section

namespace WantedExt.Biology.JointAnalysisWanted

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal Matrix

/-- The joint statistic `√π z₁ + √(1 − π) z₂` of the stage statistics `z₁`, `z₂` when stage 1
carries the fraction `π` of the information. -/
def jointStatistic (π z₁ z₂ : ℝ) : ℝ :=
  Real.sqrt π * z₁ + Real.sqrt (1 - π) * z₂

/-- Bivariate standard normal law of the first-stage and joint statistics under the null,
with correlation `√π`, for `0 < π < 1`. -/
abbrev jointNullLaw (π : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  multivariateGaussian 0 (Matrix.of fun i j : Fin 2 => if i = j then 1 else Real.sqrt π)

/-- The rejection region: the pairs `(z₁, z)` of a first-stage statistic and a joint statistic
with `|z₁| > c₁` and `|z| > c₂`. A marker is significant when it passes both the first-stage
threshold `c₁` and the joint threshold `c₂`. -/
def rejectionRegion (c₁ c₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | c₁ < |z 0| ∧ c₂ < |z 1|}

/-- The markers `i` among `M` whose first-stage statistic passes the gate `|z₁ᵢ| > c₁`; exactly
these are genotyped in stage two. -/
def passingMarkers (M : ℕ) (c₁ : ℝ) (z₁ : Fin M → ℝ) : Finset (Fin M) :=
  Finset.univ.filter fun i => c₁ < |z₁ i|

/-- The realized genotyping cost `M n₁ κ₁ + #{i : |z₁ᵢ| > c₁} n₂ κ₂` for stage sizes `n₁`, `n₂`
and per-genotype costs `κ₁`, `κ₂`: all `M` markers are genotyped on the stage-one sample, and the
markers passing the first-stage gate on the stage-two sample. -/
def genotypingCost (M : ℕ) (n₁ n₂ κ₁ κ₂ c₁ : ℝ) (z₁ : Fin M → ℝ) : ℝ :=
  M * n₁ * κ₁ + (passingMarkers M c₁ z₁).card * n₂ * κ₂

-- The null covariance `[[1, √π], [√π, 1]]` is positive semidefinite, via its Cholesky factor.
private theorem covariance_posSemidef (π : ℝ) (hπ₀ : 0 < π) (hπ₁ : π < 1) :
    (Matrix.of fun i j : Fin 2 => if i = j then (1 : ℝ) else Real.sqrt π).PosSemidef := by
  have ha : Real.sqrt π * Real.sqrt π = π := Real.mul_self_sqrt hπ₀.le
  have hb : Real.sqrt (1 - π) * Real.sqrt (1 - π) = 1 - π :=
    Real.mul_self_sqrt (sub_nonneg.mpr hπ₁.le)
  have hSL : (Matrix.of fun i j : Fin 2 => if i = j then (1 : ℝ) else Real.sqrt π)
      = (!![1, Real.sqrt π; 0, Real.sqrt (1 - π)] : Matrix (Fin 2) (Fin 2) ℝ)ᴴ
        * !![1, Real.sqrt π; 0, Real.sqrt (1 - π)] := by
    rw [← Matrix.ext_iff]
    simp only [Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simp [Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
    · simp [Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
    · simp [Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
    · simp [Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, ha, hb]
  rw [hSL]
  exact Matrix.posSemidef_conjTranspose_mul_self _

-- Inner product of an explicit pair with `t` in `EuclideanSpace ℝ (Fin 2)`.
private theorem inner_toLp_pair (v : Fin 2 → ℝ) (t : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (WithLp.toLp 2 v) t = t 0 * v 0 + t 1 * v 1 := by
  have h : inner ℝ (WithLp.toLp 2 v) (WithLp.toLp 2 t.ofLp)
      = t.ofLp 0 * v 0 + t.ofLp 1 * v 1 := by
    rw [EuclideanSpace.inner_toLp_toLp]
    simp [dotProduct, Fin.sum_univ_two, star_trivial]
  exact h

-- A pair of measurable real functions is measurable as a Euclidean-space-valued map.
private theorem measurable_toLp_pair {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable fun ω => WithLp.toLp 2 ![f ω, g ω] := by
  have hfg : Measurable fun ω => ![f ω, g ω] := by
    rw [measurable_pi_iff, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · simpa [Matrix.cons_val_zero] using hf
    · simpa [Matrix.cons_val_zero, Matrix.cons_val_one] using hg
  exact (WithLp.measurable_toLp 2 _).comp hfg

-- The joint statistic of measurable stage statistics is measurable.
private theorem measurable_jointStatistic {Ω : Type*} [MeasurableSpace Ω] (π : ℝ)
    {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun ω => jointStatistic π (f ω) (g ω) := by
  change Measurable fun ω => Real.sqrt π * f ω + Real.sqrt (1 - π) * g ω
  exact (hf.const_mul _).add (hg.const_mul _)

-- The characteristic function of one pair factors over the independent stages.
private theorem charFun_pair {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (π : ℝ) (n : ℕ) (Z₁ Z₂ : ℕ → Ω → ℝ)
    (hmeas₁ : Measurable (Z₁ n)) (hmeas₂ : Measurable (Z₂ n))
    (hindependent : IndepFun (Z₁ n) (Z₂ n) P)
    (t : EuclideanSpace ℝ (Fin 2)) :
    charFun (P.map fun ω => WithLp.toLp 2 ![Z₁ n ω, jointStatistic π (Z₁ n ω) (Z₂ n ω)]) t
      = charFun (P.map (Z₁ n)) (t 0 + Real.sqrt π * t 1)
        * charFun (P.map (Z₂ n)) (Real.sqrt (1 - π) * t 1) := by
  have hX : AEMeasurable
      (fun ω => WithLp.toLp 2 ![Z₁ n ω, jointStatistic π (Z₁ n ω) (Z₂ n ω)]) P :=
    (measurable_toLp_pair hmeas₁ (measurable_jointStatistic π hmeas₁ hmeas₂)).aemeasurable
  have hU : AEMeasurable (fun ω => (t 0 + Real.sqrt π * t 1) * Z₁ n ω) P :=
    (hmeas₁.const_mul _).aemeasurable
  have hV : AEMeasurable (fun ω => (Real.sqrt (1 - π) * t 1) * Z₂ n ω) P :=
    (hmeas₂.const_mul _).aemeasurable
  have hindepUV : (fun ω => (t 0 + Real.sqrt π * t 1) * Z₁ n ω) ⟂ᵢ[P]
      (fun ω => (Real.sqrt (1 - π) * t 1) * Z₂ n ω) :=
    hindependent.comp (measurable_const_mul _) (measurable_const_mul _)
  have hinner : ∀ ω, inner ℝ
        (WithLp.toLp 2 ![Z₁ n ω, jointStatistic π (Z₁ n ω) (Z₂ n ω)]) t
      = (t 0 + Real.sqrt π * t 1) * Z₁ n ω
        + (Real.sqrt (1 - π) * t 1) * Z₂ n ω := by
    intro ω
    have h1 : (![Z₁ n ω, jointStatistic π (Z₁ n ω) (Z₂ n ω)] : Fin 2 → ℝ) 1
        = jointStatistic π (Z₁ n ω) (Z₂ n ω) := by
      simp [Matrix.cons_val_one]
    rw [inner_toLp_pair, Matrix.cons_val_zero, h1]
    rw [show jointStatistic π (Z₁ n ω) (Z₂ n ω)
      = Real.sqrt π * Z₁ n ω + Real.sqrt (1 - π) * Z₂ n ω from rfl]
    ring
  have hfun : (fun ω => inner ℝ
        (WithLp.toLp 2 ![Z₁ n ω, jointStatistic π (Z₁ n ω) (Z₂ n ω)]) t)
      = fun ω => (t 0 + Real.sqrt π * t 1) * Z₁ n ω
        + (Real.sqrt (1 - π) * t 1) * Z₂ n ω :=
    funext hinner
  have hmapU : P.map (fun ω => (t 0 + Real.sqrt π * t 1) * Z₁ n ω)
      = (P.map (Z₁ n)).map fun x => (t 0 + Real.sqrt π * t 1) * x := by
    change P.map ((fun x => (t 0 + Real.sqrt π * t 1) * x) ∘ (Z₁ n)) = _
    rw [Measure.map_map (measurable_const_mul _) hmeas₁]
  have hmapV : P.map (fun ω => (Real.sqrt (1 - π) * t 1) * Z₂ n ω)
      = (P.map (Z₂ n)).map fun x => (Real.sqrt (1 - π) * t 1) * x := by
    change P.map ((fun x => (Real.sqrt (1 - π) * t 1) * x) ∘ (Z₂ n)) = _
    rw [Measure.map_map (measurable_const_mul _) hmeas₂]
  rw [charFun_map_eq_charFun_map_inner_one hX t, hfun,
    IndepFun.charFun_map_fun_add_eq_mul hU hV hindepUV, Pi.mul_apply, hmapU, hmapV,
    charFun_map_mul, charFun_map_mul, mul_one, mul_one]

-- The pair converges in distribution to the bivariate null law (first conclusion).
private theorem tendsto_pair_null {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (π : ℝ) (hπ₀ : 0 < π) (hπ₁ : π < 1)
    (Z₁ Z₂ : ℕ → Ω → ℝ)
    (hmeas₁ : ∀ n, Measurable (Z₁ n)) (hmeas₂ : ∀ n, Measurable (Z₂ n))
    (hindependent : ∀ n, IndepFun (Z₁ n) (Z₂ n) P)
    (hstage₁ : TendstoInDistribution Z₁ atTop id (fun _ => P) (gaussianReal 0 1))
    (hstage₂ : TendstoInDistribution Z₂ atTop id (fun _ => P) (gaussianReal 0 1)) :
    TendstoInDistribution
      (fun n ω => WithLp.toLp 2 ![Z₁ n ω, jointStatistic π (Z₁ n ω) (Z₂ n ω)])
      atTop id (fun _ => P) (jointNullLaw π) := by
  have hX : ∀ n, AEMeasurable
      (fun ω => WithLp.toLp 2 ![Z₁ n ω, jointStatistic π (Z₁ n ω) (Z₂ n ω)]) P :=
    fun n => (measurable_toLp_pair (hmeas₁ n)
      (measurable_jointStatistic π (hmeas₁ n) (hmeas₂ n))).aemeasurable
  have hpos := covariance_posSemidef π hπ₀ hπ₁
  have hG : ∀ r : ℝ,
      charFun (gaussianReal 0 1) r = Complex.exp (-((r ^ 2 : ℝ) : ℂ) / 2) := by
    intro r
    rw [charFun_gaussianReal]
    congr 1
    push_cast
    ring
  have hJ : ∀ t : EuclideanSpace ℝ (Fin 2), charFun (jointNullLaw π) t
      = Complex.exp (-((t.ofLp ⬝ᵥ
        (Matrix.of fun i j : Fin 2 => if i = j then (1 : ℝ) else Real.sqrt π).mulVec
        t.ofLp : ℝ) : ℂ) / 2) := by
    intro t
    unfold jointNullLaw
    rw [charFun_multivariateGaussian hpos t, inner_zero_right]
    congr 1
    push_cast
    ring
  have hQ : ∀ t : EuclideanSpace ℝ (Fin 2),
      t.ofLp ⬝ᵥ (Matrix.of fun i j : Fin 2 => if i = j then (1 : ℝ) else Real.sqrt π).mulVec
        t.ofLp
        = t 0 ^ 2 + 2 * Real.sqrt π * t 0 * t 1 + t 1 ^ 2 := by
    intro t
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_two]
    ring_nf
    simp
    ring
  have hQQ : ∀ t : EuclideanSpace ℝ (Fin 2),
      (t 0 + Real.sqrt π * t 1) ^ 2 + (Real.sqrt (1 - π) * t 1) ^ 2
        = t.ofLp ⬝ᵥ (Matrix.of fun i j : Fin 2 => if i = j then (1 : ℝ) else Real.sqrt π).mulVec
          t.ofLp := by
    intro t
    rw [hQ t]
    have ha2 : Real.sqrt π ^ 2 = π := Real.sq_sqrt hπ₀.le
    have hb2 : Real.sqrt (1 - π) ^ 2 = 1 - π := Real.sq_sqrt (sub_nonneg.mpr hπ₁.le)
    linear_combination (t 1) ^ 2 * ha2 + (t 1) ^ 2 * hb2
  refine TendstoInDistribution.of_tendsto_charFun hX measurable_id.aemeasurable fun t => ?_
  simp only [Measure.map_id]
  have h1 : Tendsto (fun n => charFun (P.map (Z₁ n)) (t 0 + Real.sqrt π * t 1)) atTop
      (𝓝 (charFun (gaussianReal 0 1) (t 0 + Real.sqrt π * t 1))) := by
    have h := hstage₁.tendsto_charFun (t 0 + Real.sqrt π * t 1)
    simpa [Measure.map_id] using h
  have h2 : Tendsto (fun n => charFun (P.map (Z₂ n)) (Real.sqrt (1 - π) * t 1)) atTop
      (𝓝 (charFun (gaussianReal 0 1) (Real.sqrt (1 - π) * t 1))) := by
    have h := hstage₂.tendsto_charFun (Real.sqrt (1 - π) * t 1)
    simpa [Measure.map_id] using h
  have hprod := h1.mul h2
  have hExp : (-(((t 0 + Real.sqrt π * t 1) ^ 2 : ℝ) : ℂ) / 2
      + -(((Real.sqrt (1 - π) * t 1) ^ 2 : ℝ) : ℂ) / 2)
      = (-((t.ofLp ⬝ᵥ (Matrix.of fun i j : Fin 2 => if i = j then (1 : ℝ) else Real.sqrt π).mulVec
        t.ofLp : ℝ) : ℂ) / 2) := by
    have h := congrArg (fun r : ℝ => (r : ℂ)) (hQQ t)
    push_cast at h ⊢
    linear_combination -h / 2
  have hlim : charFun (gaussianReal 0 1) (t 0 + Real.sqrt π * t 1)
        * charFun (gaussianReal 0 1) (Real.sqrt (1 - π) * t 1)
      = charFun (jointNullLaw π) t := by
    rw [hG, hG, hJ t, ← Complex.exp_add, hExp]
  rw [hlim] at hprod
  refine Tendsto.congr (fun n => ?_) hprod
  exact (charFun_pair P π n Z₁ Z₂ (hmeas₁ n) (hmeas₂ n) (hindependent n) t).symm

-- The absolute value of a coordinate is continuous on `EuclideanSpace ℝ (Fin 2)`.
private theorem continuous_abs_eval (i : Fin 2) :
    Continuous fun z : EuclideanSpace ℝ (Fin 2) => |z i| := by
  have heq : (fun z : EuclideanSpace ℝ (Fin 2) => |z i|)
      = fun z => |inner ℝ (EuclideanSpace.single i 1) z| := by
    funext z
    congr 1
    rw [EuclideanSpace.inner_single_left]
    simp
  rw [heq]
  exact (continuous_const.inner continuous_id).abs

-- The rejection region is open.
private theorem isOpen_rejectionRegion (c₁ c₂ : ℝ) :
    IsOpen (rejectionRegion c₁ c₂) := by
  unfold rejectionRegion
  exact (isOpen_Ioi.preimage (continuous_abs_eval 0)).inter
    (isOpen_Ioi.preimage (continuous_abs_eval 1))

-- Sublevel sets of coordinate absolute values are closed.
private theorem isClosed_le_abs_eval (i : Fin 2) (c : ℝ) :
    IsClosed {z : EuclideanSpace ℝ (Fin 2) | c ≤ |z i|} :=
  isClosed_Ici.preimage (continuous_abs_eval i)

-- Each coordinate line has null mass under the null law.
private theorem null_abs_eval_eq (π : ℝ) (hπ₀ : 0 < π) (hπ₁ : π < 1)
    (i : Fin 2) (c : ℝ) : jointNullLaw π {z | |z i| = c} = 0 := by
  have hpos := covariance_posSemidef π hπ₀ hπ₁
  have hSii : ((Matrix.of fun i j : Fin 2 => if i = j then (1 : ℝ) else Real.sqrt π) i i).toNNReal
      = 1 := by
    have h : (Matrix.of fun i j : Fin 2 => if i = j then (1 : ℝ) else Real.sqrt π) i i = 1 := by
      simp [Matrix.of_apply]
    rw [h]
    exact Real.toNNReal_one
  have h0i : (0 : EuclideanSpace ℝ (Fin 2)).ofLp i = 0 := rfl
  have hmp := measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ (Fin 2))) (i := i) hpos
  rw [h0i, hSii] at hmp
  have hmeasSet : MeasurableSet {x : ℝ | |x| = c} := by
    have hpre : {x : ℝ | |x| = c} = (fun x : ℝ => |x|) ⁻¹' {c} := rfl
    rw [hpre]
    exact continuous_abs.measurable (measurableSet_singleton c)
  have hset : {z : EuclideanSpace ℝ (Fin 2) | |z i| = c}
      = (fun z => z.ofLp i) ⁻¹' {x : ℝ | |x| = c} := rfl
  rw [hset, ← Measure.map_apply hmp.measurable hmeasSet]
  simp only [jointNullLaw]
  rw [hmp.map_eq]
  have hsub : {x : ℝ | |x| = c} ⊆ ({c, -c} : Set ℝ) := by
    intro x hx
    rcases eq_or_eq_neg_of_abs_eq hx with rfl | rfl
    · simp
    · simp
  have hns : NullSingletonClass (gaussianReal 0 (1 : ℝ≥0)) :=
    nullSingletonClass_gaussianReal one_ne_zero
  refine measure_mono_null hsub ?_
  have hpair : ({c, -c} : Set ℝ) = {c} ∪ {-c} := rfl
  rw [hpair]
  exact measure_union_null (measure_singleton c) (measure_singleton (-c))

-- The rejection region has null boundary under the null law.
private theorem null_frontier_rejectionRegion (π : ℝ) (hπ₀ : 0 < π) (hπ₁ : π < 1)
    (c₁ c₂ : ℝ) : jointNullLaw π (frontier (rejectionRegion c₁ c₂)) = 0 := by
  have hopen := isOpen_rejectionRegion c₁ c₂
  have hsub : frontier (rejectionRegion c₁ c₂)
      ⊆ {z : EuclideanSpace ℝ (Fin 2) | |z 0| = c₁} ∪ {z | |z 1| = c₂} := by
    intro z hz
    rw [hopen.frontier_eq] at hz
    obtain ⟨hcl, hnR⟩ := hz
    have hnR' : ¬ (c₁ < |z 0| ∧ c₂ < |z 1|) := hnR
    have hclosed : IsClosed ({z : EuclideanSpace ℝ (Fin 2) | c₁ ≤ |z 0|}
        ∩ {z : EuclideanSpace ℝ (Fin 2) | c₂ ≤ |z 1|}) :=
      (isClosed_le_abs_eval 0 c₁).inter (isClosed_le_abs_eval 1 c₂)
    have hsubcl : closure (rejectionRegion c₁ c₂)
        ⊆ {z : EuclideanSpace ℝ (Fin 2) | c₁ ≤ |z 0|} ∩ {z | c₂ ≤ |z 1|} := by
      refine closure_minimal ?_ hclosed
      intro z hz
      have hz' : c₁ < |z 0| ∧ c₂ < |z 1| := hz
      exact ⟨hz'.1.le, hz'.2.le⟩
    have hle' : c₁ ≤ |z 0| ∧ c₂ ≤ |z 1| := hsubcl hcl
    rcases not_and_or.mp hnR' with h | h
    · left
      change |z 0| = c₁
      exact le_antisymm (le_of_not_gt h) hle'.1
    · right
      change |z 1| = c₂
      exact le_antisymm (le_of_not_gt h) hle'.2
  exact measure_mono_null hsub (measure_union_null
    (null_abs_eval_eq π hπ₀ hπ₁ 0 c₁) (null_abs_eval_eq π hπ₀ hπ₁ 1 c₂))

-- The rejection probability converges to its null value (second conclusion).
private theorem tendsto_rejection {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (π c₁ c₂ : ℝ) (hπ₀ : 0 < π) (hπ₁ : π < 1)
    (Z₁ Z₂ : ℕ → Ω → ℝ)
    (hconv : TendstoInDistribution
      (fun n ω => WithLp.toLp 2 ![Z₁ n ω, jointStatistic π (Z₁ n ω) (Z₂ n ω)])
      atTop id (fun _ => P) (jointNullLaw π)) :
    Tendsto (fun n => P.real {ω | c₁ < |Z₁ n ω| ∧
        c₂ < |jointStatistic π (Z₁ n ω) (Z₂ n ω)|})
      atTop (𝓝 ((jointNullLaw π).real (rejectionRegion c₁ c₂))) := by
  have hlim := by simpa [Measure.map_id] using hconv.tendsto
  have hnull : ((⟨jointNullLaw π, inferInstance⟩
      : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) : Measure _)
      (frontier (rejectionRegion c₁ c₂)) = 0 :=
    null_frontier_rejectionRegion π hπ₀ hπ₁ c₁ c₂
  have hport := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hlim hnull
  have hport' : Tendsto
      (fun n => (P.map fun ω => WithLp.toLp 2 ![Z₁ n ω, jointStatistic π (Z₁ n ω) (Z₂ n ω)])
        (rejectionRegion c₁ c₂))
      atTop (𝓝 ((jointNullLaw π) (rejectionRegion c₁ c₂))) :=
    hport
  have hreal := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hport'
  have hmeasR : MeasurableSet (rejectionRegion c₁ c₂) :=
    (isOpen_rejectionRegion c₁ c₂).measurableSet
  have hterm : ∀ n : ℕ, P.real {ω | c₁ < |Z₁ n ω| ∧
      c₂ < |jointStatistic π (Z₁ n ω) (Z₂ n ω)|}
      = ((P.map fun ω => WithLp.toLp 2 ![Z₁ n ω, jointStatistic π (Z₁ n ω) (Z₂ n ω)])
        (rejectionRegion c₁ c₂)).toReal := by
    intro n
    have hpre : {ω | c₁ < |Z₁ n ω| ∧ c₂ < |jointStatistic π (Z₁ n ω) (Z₂ n ω)|}
        = (fun ω => WithLp.toLp 2 ![Z₁ n ω, jointStatistic π (Z₁ n ω) (Z₂ n ω)])
          ⁻¹' (rejectionRegion c₁ c₂) := by
      ext ω
      simp [rejectionRegion]
    have hXae : AEMeasurable
        (fun ω => WithLp.toLp 2 ![Z₁ n ω, jointStatistic π (Z₁ n ω) (Z₂ n ω)]) P :=
      hconv.forall_aemeasurable n
    rw [hpre]
    change (P ((fun ω => WithLp.toLp 2 ![Z₁ n ω, jointStatistic π (Z₁ n ω) (Z₂ n ω)])
      ⁻¹' (rejectionRegion c₁ c₂))).toReal = _
    rw [← Measure.map_apply_of_aemeasurable hXae hmeasR]
  have hlimval : ((jointNullLaw π) (rejectionRegion c₁ c₂)).toReal
      = (jointNullLaw π).real (rejectionRegion c₁ c₂) := rfl
  simp_rw [hterm]
  rw [← hlimval]
  exact hreal

-- The passing-marker count is integrable.
private theorem integrable_passingCard {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (M : ℕ) (c₁ : ℝ) (X₁ : Fin M → Ω → ℝ)
    (hmeasMarkers : ∀ i, Measurable (X₁ i)) :
    Integrable (fun ω => ((passingMarkers M c₁ (fun i => X₁ i ω)).card : ℝ)) P := by
  have hcard : ∀ ω, ((passingMarkers M c₁ (fun i => X₁ i ω)).card : ℝ)
      = ∑ i ∈ Finset.univ, ({ω | c₁ < |X₁ i ω|}.indicator 1 ω : ℝ) := by
    intro ω
    rw [passingMarkers, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Nat.cast_ite, Set.indicator_apply]
  simp_rw [hcard]
  refine integrable_finsetSum _ fun i _ => ?_
  exact (integrable_const 1).indicator
    (measurableSet_lt measurable_const ((continuous_abs.measurable).comp (hmeasMarkers i)))

-- The expected cost splits into stage-one and stage-two parts (third conclusion).
private theorem expected_cost {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (M : ℕ) (c₁ : ℝ) (X₁ : Fin M → Ω → ℝ)
    (hmeasMarkers : ∀ i, Measurable (X₁ i)) (n₁ n₂ : ℕ) (κ₁ κ₂ : ℝ≥0) :
    (∫ ω, genotypingCost M n₁ n₂ κ₁ κ₂ c₁ (fun i => X₁ i ω) ∂P) =
      (M : ℝ) * n₁ * κ₁ +
        (∫ ω, ((passingMarkers M c₁ (fun i => X₁ i ω)).card : ℝ) ∂P) * n₂ * κ₂ := by
  have hint : Integrable (fun ω => ((passingMarkers M c₁ (fun i => X₁ i ω)).card : ℝ)) P :=
    integrable_passingCard P M c₁ X₁ hmeasMarkers
  have hfn : ∀ ω, genotypingCost M (↑n₁ : ℝ) (↑n₂ : ℝ) (↑κ₁ : ℝ) (↑κ₂ : ℝ) c₁
      (fun i => X₁ i ω)
      = (M : ℝ) * ↑n₁ * ↑κ₁
        + ((passingMarkers M c₁ (fun i => X₁ i ω)).card : ℝ) * ↑n₂ * ↑κ₂ := by
    intro ω
    rfl
  have hgint : Integrable
      (fun ω => ((passingMarkers M c₁ (fun i => X₁ i ω)).card : ℝ) * ↑n₂ * ↑κ₂) P :=
    (hint.mul_const _).mul_const _
  simp_rw [hfn]
  rw [integral_add (integrable_const _) hgint, integral_const,
    integral_mul_const, integral_mul_const]
  congr 1
  rw [show P.real Set.univ = 1 from by rw [measureReal_def, measure_univ, ENNReal.toReal_one]]
  rw [one_smul]

/-- **Joint analysis for two-stage case–control association designs.** A fraction `π ∈ (0, 1)`
of cases and controls is genotyped at all `M` markers; `passingMarkers` selects exactly the markers
with `|Z₁| > c₁` for genotyping on the remaining fraction. With equal per-individual information,
`jointStatistic π Z₁ Z₂ = √π Z₁ + √(1 - π) Z₂`.

The hypotheses `hstage₁` and `hstage₂` supply the standard-normal null limits of the standardized
allele-frequency statistics in the large-sample regime; `hindependent` expresses independent
stage samples. `Z₂` is the latent statistic on the remaining sample, observed only after
stage-one selection. These explicit null regularity hypotheses avoid claiming normality for
arbitrary finite samples or dependent observations. Then `(Z₁, Zjoint)` converges to the bivariate
standard normal law with correlation `√π`, and the marker-wise rejection probability converges to
`P(|Z₁| > c₁, |Zjoint| > c₂)` under that law. Not stated here: for a target `α` (for example
`0.05 / M`) the joint threshold solves this equation, as in `calibratedThresholds π c₁ α`.

The expected cost is `M n₁ κ₁ + E[number passing stage one] n₂ κ₂`. Measurability is explicit,
and `X₁` contains the first-stage statistics of all markers, including associated markers;
there is no independence assumption between markers. Not stated here: the design problems
of minimum cost at a required power and maximum power within a budget, over equal or separate
stage-one fractions of cases and controls, which `minimumCostDesigns` and `maximumPowerDesigns`
define.

Sources: S. A. Stanhope and A. D. Skol, "Improved minimum cost and maximum power two stage
genome-wide association study designs", PLoS ONE 7 (2012), e42367,
https://doi.org/10.1371/journal.pone.0042367, Methods (statistics, critical values, cost and power
optimization); A. D. Skol, L. J. Scott, G. R. Abecasis and M. Boehnke, "Joint analysis is more
efficient than replication-based analysis for two-stage genome-wide association studies",
Nature Genetics 38 (2006), 209–213, https://doi.org/10.1038/ng1706. -/
public theorem jointAnalysis_twoStage {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (M : ℕ) (π c₁ c₂ : ℝ)
    (hπ₀ : 0 < π) (hπ₁ : π < 1) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (Z₁ Z₂ : ℕ → Ω → ℝ)
    (hmeas₁ : ∀ n, Measurable (Z₁ n)) (hmeas₂ : ∀ n, Measurable (Z₂ n))
    (hindependent : ∀ n, IndepFun (Z₁ n) (Z₂ n) P)
    (hstage₁ : TendstoInDistribution Z₁ atTop id (fun _ => P) (gaussianReal 0 1))
    (hstage₂ : TendstoInDistribution Z₂ atTop id (fun _ => P) (gaussianReal 0 1))
    (X₁ : Fin M → Ω → ℝ) (hmeasMarkers : ∀ i, Measurable (X₁ i))
    (n₁ n₂ : ℕ) (κ₁ κ₂ : ℝ≥0) :
    TendstoInDistribution
      (fun n ω => WithLp.toLp 2 ![Z₁ n ω, jointStatistic π (Z₁ n ω) (Z₂ n ω)])
      atTop id (fun _ => P) (jointNullLaw π) ∧
    Tendsto
      (fun n => P.real {ω | c₁ < |Z₁ n ω| ∧
        c₂ < |jointStatistic π (Z₁ n ω) (Z₂ n ω)|})
      atTop (𝓝 ((jointNullLaw π).real (rejectionRegion c₁ c₂))) ∧
    (∫ ω, genotypingCost M n₁ n₂ κ₁ κ₂ c₁ (fun i => X₁ i ω) ∂P) =
      (M : ℝ) * n₁ * κ₁ +
        (∫ ω, ((passingMarkers M c₁ (fun i => X₁ i ω)).card : ℝ) ∂P) * n₂ * κ₂ := by
  -- The threshold signs are part of the interface; the argument is uniform in `c₁`, `c₂`.
  have _hc₁ := hc₁
  have _hc₂ := hc₂
  have hconv := tendsto_pair_null P π hπ₀ hπ₁ Z₁ Z₂ hmeas₁ hmeas₂ hindependent
    hstage₁ hstage₂
  refine ⟨hconv, ?_, ?_⟩
  · exact tendsto_rejection P π c₁ c₂ hπ₀ hπ₁ Z₁ Z₂ hconv
  · exact expected_cost P M c₁ X₁ hmeasMarkers n₁ n₂ κ₁ κ₂

end WantedExt.Biology.JointAnalysisWanted
