/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.Measurement.FactorAnalysis
public import MathlibExt.Probability.Distributions.ChiSquare
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.LinearAlgebra.Matrix.PosDef
import MathlibExt.Probability.CovarianceLinearMap
import MathlibExt.Probability.Distributions.CochranTheorem
import MathlibExt.Probability.Distributions.GaussianDensity
import MathlibExt.Probability.Statistics.Slutsky

/-!
# Genomic structural equation modelling

Whitening turns the fitted SNP effect and its residual into complementary projections.
Their squared norms give the Wald and heterogeneity statistics after scaling by sample size.
We retain the original namespace so that the factor model and its stratified extension share
one set of definitions.
-/

@[expose] public section

namespace WantedExt.Biology.GenomicSEMWanted

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open MathlibExt.Probability.Statistics.Measurement
open scoped Matrix

/-- Lower-triangular coordinates, including the diagonal, of a symmetric trait matrix. -/
abbrev VechIndex (k : ℕ) := {ij : Fin k × Fin k // ij.2 ≤ ij.1}

/-- The half-vectorization of a real `k × k` matrix `S`: the function on `VechIndex k` sending each
lower-triangular index `(i, j)`, `j ≤ i`, to `S i j`; for a symmetric `S` these are its nonredundant
entries. -/
def vech {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ) : VechIndex k → ℝ :=
  fun ij => S ij.val.1 ij.val.2

/-- Multivariable LD-score output for the regular inverse-weighted fitting instance.
The diagonal of `S` contains SNP heritabilities, already on liability scales for case-control
traits; its off-diagonal entries are coheritabilities. `VS` is the sampling covariance of
`vech S`: its diagonal contains squared standard errors, and its off-diagonal dependencies
include overlap between the contributing GWAS. Positive definiteness is a regularity condition
for inverse-covariance weighting, not a property of every sampling covariance matrix. -/
structure LDSCInput (k : ℕ) where
  S : Matrix (Fin k) (Fin k) ℝ
  VS : Matrix (VechIndex k) (VechIndex k) ℝ
  symmetric : S.IsSymm
  positiveDefinite : VS.PosDef

/-- The generalized weighted least-squares discrepancy between the estimate `D.S` and a model
covariance `Σ`: `(vech D.S - vech Σ)ᵀ D.VS⁻¹ (vech D.S - vech Σ)`. -/
noncomputable def discrepancy {k : ℕ} (D : LDSCInput k)
    (modelCov : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  let d := vech D.S - vech modelCov
  d ⬝ᵥ (D.VS⁻¹ *ᵥ d)

/-- Exploratory selection and confirmatory fitting on disjoint chromosome halves.
The fitted loading matrix satisfies the selected zero restrictions; permitted loadings
may still be zero. -/
structure ChromosomeFit (k q c : ℕ) (T : Type*) where
  summary : Finset (Fin (2 * c)) → LDSCInput k
  exploratory : LDSCInput k → Finset (Fin k × Fin q)
  training : Finset (Fin (2 * c))
  confirmation : Finset (Fin (2 * c))
  disjoint : Disjoint training confirmation
  cover : training ∪ confirmation = Finset.univ
  trainingCard : training.card = c
  confirmationCard : confirmation.card = c
  loading : T → Matrix (Fin k) (Fin q) ℝ
  factorCovariance : T → Matrix (Fin q) (Fin q) ℝ
  residualVariance : T → Fin k → ℝ
  estimate : T
  estimateMem : ∀ i f, (i, f) ∉ exploratory (summary training) → loading estimate i f = 0
  fit : IsMinOn
    (fun θ => discrepancy (summary confirmation)
      (factorModelCov (loading θ) (factorCovariance θ) (diagonal (residualVariance θ))))
    {θ | ∀ i f, (i, f) ∉ exploratory (summary training) → loading θ i f = 0} estimate

/-- A chi-square null law, with the zero-restriction case interpreted as a point mass at zero. -/
noncomputable def chiSquareNull (r : ℕ) : ProbabilityMeasure ℝ :=
  if h : r = 0 then ⟨Measure.dirac 0, inferInstance⟩
  else ⟨chiSquareMeasure r, isProbabilityMeasure_chiSquareMeasure (Nat.pos_of_ne_zero h)⟩

/-- A regular SNP comparison for a fixed fitted factor loading column. Marginal effects are
standardized, and their full sampling covariance can contain cross-trait dependencies.
The common pathway fits the SNP-to-indicator effects to `β • l`, so `β` is the exogenous SNP's
path to the latent factor. The independent paths saturate the SNP-to-indicator effects;
both models retain the same remaining fit statistic. -/
structure SNPFit (k m : ℕ) (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (l : Fin k → ℝ) where
  samplingCovariance : Fin m → Matrix (Fin k) (Fin k) ℝ
  positiveDefinite : ∀ j, (samplingCovariance j).PosDef
  marginalEffect : Fin m → ℕ → Ω → Fin k → ℝ
  trueFactorEffect : Fin m → ℝ
  trueMarginalEffect : Fin m → Fin k → ℝ
  factorEffect : Fin m → ℕ → Ω → ℝ
  baselineChiSquare : Fin m → ℕ → Ω → ℝ
  commonChiSquare : Fin m → ℕ → Ω → ℝ
  independentChiSquare : Fin m → ℕ → Ω → ℝ
  marginalMeasurable : ∀ j n, Measurable (marginalEffect j n)
  factorMeasurable : ∀ j n, Measurable (factorEffect j n)
  commonMeasurable : ∀ j n, Measurable (commonChiSquare j n)
  independentMeasurable : ∀ j n, Measurable (independentChiSquare j n)
  commonFit : ∀ j n ω, IsMinOn
    (fun β : ℝ =>
      let d := marginalEffect j n ω - β • l
      d ⬝ᵥ ((samplingCovariance j)⁻¹ *ᵥ d)) Set.univ (factorEffect j n ω)
  commonStatistic : ∀ j n ω, commonChiSquare j n ω = baselineChiSquare j n ω +
    (n : ℝ) *
      (let d := marginalEffect j n ω - factorEffect j n ω • l
       d ⬝ᵥ ((samplingCovariance j)⁻¹ *ᵥ d))
  independentStatistic : ∀ j n ω,
    independentChiSquare j n ω = baselineChiSquare j n ω
  samplingAsymptotics : ∀ j, TendstoInDistribution
    (fun (n : ℕ) ω => (WithLp.equiv 2 (Fin k → ℝ)).symm
      (Real.sqrt (n : ℝ) • (marginalEffect j n ω - trueMarginalEffect j)))
    atTop id (fun _ => P) (multivariateGaussian 0 (samplingCovariance j))

/-- The difference between common-pathway and independent-pathways model chi-squares. -/
def qSNP {k m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {l : Fin k → ℝ} (J : SNPFit k m Ω P l)
    (j : Fin m) (n : ℕ) (ω : Ω) : ℝ :=
  J.commonChiSquare j n ω - J.independentChiSquare j n ω

/-- The heterogeneity statistic `qSNP J j n ω` of SNP `j` strictly exceeds `threshold`: the
common-pathway model is rejected at that threshold. -/
def flagsHeterogeneity {k m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {l : Fin k → ℝ} (J : SNPFit k m Ω P l)
    (j : Fin m) (n : ℕ) (ω : Ω) (threshold : ℝ) : Prop :=
  threshold < qSNP J j n ω

open Module
open scoped MatrixOrder

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem factor_covariance {k q : ℕ} (Λ : Matrix (Fin k) (Fin q) ℝ)
    (Φ : Matrix (Fin q) (Fin q) ℝ) (Θ : Matrix (Fin k) (Fin k) ℝ)
    (G : Fin k → Ω → ℝ) (F : Fin q → Ω → ℝ) (E : Fin k → Ω → ℝ)
    (hF : ∀ f, MemLp (F f) 2 P) (hE : ∀ i, MemLp (E i) 2 P)
    (hG : ∀ i, G i =ᵐ[P] fun ω => ∑ f, Λ i f * F f ω + E i ω)
    (hΦ : ∀ f g, covariance (F f) (F g) P = Φ f g)
    (hΘ : ∀ i j, covariance (E i) (E j) P = Θ i j)
    (hcross : ∀ f i, covariance (F f) (E i) P = 0) :
    (fun i j => covariance (G i) (G j) P) = factorModelCov Λ Φ Θ := by
  let X (i : Fin k) (ω : Ω) := ∑ f, Λ i f * F f ω
  have hterm (i : Fin k) (f : Fin q) : MemLp (fun ω => Λ i f * F f ω) 2 P :=
    (hF f).const_mul _
  have hX (i) : MemLp (X i) 2 P := memLp_finsetSum _ fun f _ => hterm i f
  have hXE (i j) : covariance (X i) (E j) P = 0 := by
    unfold X
    rw [covariance_fun_sum_left (hterm i) (hE j)]
    simp [covariance_const_mul_left, hcross]
  funext i j
  have hi : G i =ᵐ[P] X i + E i := hG i
  have hj : G j =ᵐ[P] X j + E j := hG j
  calc
    _ = covariance (X i + E i) (X j + E j) P := by
      unfold covariance
      rw [integral_congr_ae hi, integral_congr_ae hj]
      apply integral_congr_ae
      filter_upwards [hi, hj] with ω h₁ h₂
      rw [h₁, h₂]
    _ = covariance (X i) (X j) P + Θ i j := by
      rw [covariance_add_left (hX i) (hE i) ((hX j).add (hE j)),
        covariance_add_right (hX i) (hX j) (hE j), covariance_add_right (hE i) (hX j) (hE j),
        covariance_comm (X := E i) (Y := X j), hXE, hXE, hΘ, add_zero, zero_add]
    _ = _ := by
      have h := EarthScience.covariance_linear_map (J := Λ) (X := fun ω f => F f ω) hF i j
      change covariance (X i) (X j) P = _ at h
      rw [h, factorModelCov, Matrix.add_apply, Matrix.mul_assoc]
      simp only [hΦ, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {p : ℕ}

-- Use the metric characterization of orthogonal projection on the whitened loading line.
private theorem fitted_projection (x v : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (h : ∀ a : ℝ, ‖x - b • v‖ ^ 2 ≤ ‖x - a • v‖ ^ 2) :
    (ℝ ∙ v).starProjection x = b • v := by
  have hb : b • v ∈ ℝ ∙ v := Submodule.mem_span_singleton.mpr ⟨b, rfl⟩
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hb
  apply ((ℝ ∙ v).norm_eq_iInf_iff_real_inner_eq_zero hb).mp
  symm
  apply IsLeast.csInf_eq
  refine ⟨⟨⟨_, hb⟩, rfl⟩, Set.forall_mem_range.mpr fun w => ?_⟩
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp w.property
  rw [← ha]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h a)

-- The zero-dimensional projection needs the Dirac law, not the gamma density at shape zero.
private theorem projected_limit {Z : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hZ : TendstoInDistribution Z atTop id (fun _ => P) (stdGaussian _))
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin p))) :
    TendstoInDistribution (fun n ω => ‖K.starProjection (Z n ω)‖ ^ 2) atTop id
      (fun _ => P) (chiSquareNull (finrank ℝ K)) := by
  have h := hZ.continuous_comp (g := fun z => ‖K.starProjection z‖ ^ 2) (by fun_prop)
  refine h.congr_hasLaw ⟨by fun_prop, ?_⟩ HasLaw.id
  rw [Function.comp_id]
  by_cases hK : finrank ℝ K = 0
  · rw [Submodule.finrank_eq_zero.mp hK]
    simp [chiSquareNull, Measure.map_const]
  · simpa [chiSquareNull, hK] using
      stdGaussian_map_norm_sq_starProjection K (Nat.pos_of_ne_zero hK)

-- An unscaled residual separating from zero makes the scaled statistic exceed any fixed cutoff.
private theorem residual_power {Y : ℕ → Ω → ℝ} {d : ℝ}
    (hY : TendstoInMeasure P Y atTop (fun _ => d)) (hd : 0 < d)
    (hm : ∀ n, Measurable (Y n)) (t : ℝ) :
    Tendsto (fun (n : ℕ) => P.real {ω | t < (n : ℝ) * Y n ω}) atTop (𝓝 1) := by
  have hbad := tendstoInMeasure_iff_measureReal_norm.mp hY (d / 2) (half_pos hd)
  have hlarge := (tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos hd)).eventually_gt_atTop t
  have hfail : Tendsto (fun (n : ℕ) => P.real {ω | (n : ℝ) * Y n ω ≤ t}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbad
      (.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [hlarge] with n hn
    refine measureReal_mono fun ω hω => ?_
    have hlt : Y n ω < d / 2 := lt_of_mul_lt_mul_left (lt_of_le_of_lt hω hn) (by positivity)
    change d / 2 ≤ ‖Y n ω - d‖
    rw [Real.norm_eq_abs]
    exact le_trans (by linarith) (neg_le_abs _)
  have h := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hfail
  rw [sub_zero] at h
  refine h.congr fun n => ?_
  have hs : MeasurableSet {ω | (n : ℝ) * Y n ω ≤ t} :=
    measurableSet_le (measurable_const.mul (hm n)) measurable_const
  rw [← probReal_compl_eq_one_sub hs]
  simp [Set.compl_ofPred]

-- The three limits are pointwise in the SNP; no joint law across the scan is needed.
private theorem snp_limits {m : ℕ} {l : Fin p → ℝ} (hl : l ≠ 0)
    (J : SNPFit p m Ω P l) (j : Fin m) :
    (J.trueMarginalEffect j = J.trueFactorEffect j • l → TendstoInDistribution
      (fun n ω => qSNP J j n ω) atTop id (fun _ => P) (chiSquareNull (p - 1))) ∧
    (J.trueMarginalEffect j = J.trueFactorEffect j • l → J.trueFactorEffect j = 0 →
      TendstoInDistribution (fun (n : ℕ) ω => (n : ℝ) * J.factorEffect j n ω ^ 2 *
        (l ⬝ᵥ ((J.samplingCovariance j)⁻¹ *ᵥ l))) atTop id (fun _ => P) (chiSquareNull 1)) ∧
    ((¬ ∃ β : ℝ, J.trueMarginalEffect j = β • l) → ∀ threshold : ℝ,
      Tendsto (fun n => P.real {ω | flagsHeterogeneity J j n ω threshold}) atTop (𝓝 1)) := by
  let V := J.samplingCovariance j
  have hV : V.PosDef := J.positiveDefinite j
  let R := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt V)⁻¹
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin p => ℝ)).symm
  let W := R.comp e.toContinuousLinearMap
  have hw (v : Fin p → ℝ) : ‖W v‖ ^ 2 = v ⬝ᵥ (V⁻¹ *ᵥ v) :=
    MetaMathlibExt.norm_sq_sqrt_inv_apply hV (e v)
  -- The Gaussian is the image under multiplication by √V, whose inverse is R.
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp
    ((CFC.isUnit_sqrt_iff V hV.posSemidef.nonneg).mpr hV.isUnit)
  let a := MetaMathlibExt.affineEquiv 0 (CFC.sqrt V) hunit
  have hinv : ⇑R = ⇑a.symm := by
    funext x
    change R x = R (x - 0)
    rw [sub_zero]
  have hinj : Function.Injective W := by
    have hR : Function.Injective R := hinv.symm ▸ a.symm.injective
    exact hR.comp e.injective
  let X (n : ℕ) (ω : Ω) := W (J.marginalEffect j n ω)
  let θ := W (J.trueMarginalEffect j)
  let Z (n : ℕ) (ω : Ω) := Real.sqrt (n : ℝ) • (X n ω - θ)
  have hZ : TendstoInDistribution Z atTop id (fun _ => P) (stdGaussian _) := by
    have hR : HasLaw R (stdGaussian _) (multivariateGaussian 0 V) := by
      refine ⟨R.continuous.measurable.aemeasurable, ?_⟩
      rw [hinv]
      exact a.map_symm_map
    have h := (J.samplingAsymptotics j).continuous_comp R.continuous
    refine (h.congr_hasLaw hR HasLaw.id).congr (fun n => ae_of_all _ fun ω => ?_) .rfl
    change W (Real.sqrt (n : ℝ) • (_ - _)) = _
    rw [map_smul, map_sub]
  let K := ℝ ∙ W l
  have hk : finrank ℝ K = 1 := finrank_span_singleton (show W l ≠ 0 from
    fun h => hl (hinj (h.trans (map_zero W).symm)))
  have hfit (n : ℕ) (ω : Ω) : K.starProjection (X n ω) = J.factorEffect j n ω • W l := by
    apply fitted_projection
    intro b
    simp only [X, ← map_smul, ← map_sub, hw]
    exact isMinOn_iff.mp (J.commonFit j n ω) b (Set.mem_univ _)
  have hq (n : ℕ) (ω : Ω) :
      qSNP J j n ω = (n : ℝ) * ‖Kᗮ.starProjection (X n ω)‖ ^ 2 := by
    rw [qSNP, J.commonStatistic, J.independentStatistic, add_sub_cancel_left,
      Submodule.starProjection_orthogonal_val, hfit]
    simp only [X, ← map_smul, ← map_sub, hw, V]
  refine ⟨?_, ?_, ?_⟩
  · intro hnull
    have hθ : Kᗮ.starProjection θ = 0 := by
      rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
      exact Submodule.mem_span_singleton.mpr ⟨J.trueFactorEffect j, by rw [← map_smul, ← hnull]⟩
    have hrank : finrank ℝ Kᗮ = p - 1 := by
      have h := K.finrank_add_finrank_orthogonal
      rw [hk, finrank_euclideanSpace, Fintype.card_fin] at h
      omega
    rw [← hrank]
    refine (projected_limit hZ Kᗮ).congr (fun n => ae_of_all _ fun ω => ?_) .rfl
    simp only [Z, map_smul, map_sub, hθ, sub_zero, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt (Nat.cast_nonneg _), hq]
  · intro hnull hzero
    have hθ : θ = 0 := by simp [θ, hnull, hzero]
    rw [← hk]
    refine (projected_limit hZ K).congr (fun n => ae_of_all _ fun ω => ?_) .rfl
    simp only [Z, hθ, sub_zero, map_smul, hfit, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt (Nat.cast_nonneg _), hw, mul_assoc, V]
  · intro halt t
    have hθ : Kᗮ.starProjection θ ≠ 0 := by
      rw [Ne, Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
      intro h
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp h
      exact halt ⟨b, hinj (hb.symm.trans (map_smul W b l).symm)⟩
    have hX : TendstoInMeasure P X atTop (fun _ => θ) :=
      hZ.tendstoInMeasure_of_smul_sub (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hcont : Continuous (fun y => ‖Kᗮ.starProjection y‖ ^ 2) := by fun_prop
    simp only [flagsHeterogeneity, hq]
    exact residual_power (hX.comp_const_of_continuousAt hcont.continuousAt)
      (pow_pos (norm_pos_iff.mpr hθ) 2)
      (fun n => hcont.measurable.comp (W.continuous.measurable.comp (J.marginalMeasurable j n))) t

end

/-- **Genomic SEM factor model and SNP tests**, in its regular generalized weighted-least-squares
form. Multivariable LD-score inputs follow the liability-scale and overlap conventions in
`LDSCInput`; positive definite `VS` makes inverse-covariance weighting nondegenerate.
`A` selects a loading pattern on one chromosome half and minimizes the weighted discrepancy
on the other, subject to the selected zero restrictions. Write `Λ` for the fitted loading
matrix, `Φ` for the fitted factor covariance and `Θ` for the diagonal matrix of fitted residual
variances. Assume that the genetic values satisfy `G = ΛF + E` almost surely under `P`, where
the factors `F` and residuals `E` are square-integrable, `Cov(F) = Φ`, `Cov(E) = Θ`, and every
factor is uncorrelated with every residual. Then `Cov(G) = ΛΦΛᵀ + Θ`. For any second-order
representation `Φ = ΓΦ₂Γᵀ + diag(ψ)` supplied, this gives
`Cov(G) = Λ(ΓΦ₂Γᵀ + diag(ψ))Λᵀ + Θ`; existence of such a representation is not asserted.

Both chromosome halves and the genome-wide SNP collection are nonempty. The `p` indicators
permitted by the selected factor's exploratory loading pattern are exactly those indexed by
`ind`; every omitted indicator has zero fitted loading. Let `l` be the fixed nonzero column
of `Λ` for this factor restricted to those indicators. For each standardized exogenous SNP,
`hIndicators` restricts its full `k`-trait marginal-effect estimate to these indicators. Write
`xₙ` for this restricted estimate, `u` for its true effect vector and `V` for the SNP's positive
definite sampling covariance. Assume `√n (xₙ - u)` converges in distribution to `N(0, V)`.
`J.commonFit` chooses the fitted factor effect `β̂ₙ` to minimize `(xₙ - βl)ᵀ V⁻¹ (xₙ - βl)`
over real `β`. The independent-pathways model allows separate effects on all `p` indicators.
`Q_SNP` is the common-pathway model chi-square minus the independent-pathways model chi-square.
Both include the same baseline, so `Q_SNP = n (xₙ - β̂ₙ l)ᵀ V⁻¹ (xₙ - β̂ₙ l)`.

The following limits are derived here for each SNP separately, not jointly for the scan.
No independence between traits or between SNPs is assumed.

* Under the common-pathway null `u = β₀ l`, with `β₀` the true factor effect, `Q_SNP` converges
  in distribution to chi-square with `p - 1` degrees of freedom (a point mass at zero if `p = 1`).
* Under the common-pathway null with `β₀ = 0`, the Wald statistic `n β̂ₙ² (lᵀ V⁻¹ l)`
  converges in distribution to chi-square with one degree of freedom.
* If `u` lies outside the span of `l`, then for every fixed real threshold `t` the rejection
  probability `P(Q_SNP > t)` tends to one.

Source: A. D. Grotzinger, J. Werme, W. J. Peyrot et al., "Mapping the genetic landscape across
14 psychiatric disorders", Nature (2025), Methods, "Genomic SEM": "Genome-wide models" and
"Multivariate GWAS", https://doi.org/10.1038/s41586-025-09820-3. The source does not prove the
generalized weighted-least-squares form, the `p - 1` degrees of freedom of the limiting law of
`Q_SNP`, the chi-square(1) limit of the factor-effect Wald statistic, or that the rejection
probability of the large-value rule tends to one. -/
public theorem genomicSEM_factorModel_and_snpTests
    (k q c m p : ℕ) (hc : 0 < c) (hm : 0 < m) (T Ω : Type*) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A : ChromosomeFit k q c T)
    (G : Fin k → Ω → ℝ) (F : Fin q → Ω → ℝ) (E : Fin k → Ω → ℝ)
    (hF : ∀ f, MemLp (F f) 2 P) (hE : ∀ i, MemLp (E i) 2 P)
    (hG : ∀ i, G i =ᵐ[P] fun ω => ∑ f, A.loading A.estimate i f * F f ω + E i ω)
    (hΦ : ∀ f g, covariance (F f) (F g) P = A.factorCovariance A.estimate f g)
    (hΘ : ∀ i j, covariance (E i) (E j) P = diagonal (A.residualVariance A.estimate) i j)
    (hcross : ∀ f i, covariance (F f) (E i) P = 0)
    (f : Fin q) (ind : Fin p ↪ Fin k)
    (hind : ∀ i, (i, f) ∈ A.exploratory (A.summary A.training) ↔ i ∈ Set.range ind)
    (hl : (fun i => A.loading A.estimate (ind i) f) ≠ 0)
    (J : SNPFit p m Ω P (fun i => A.loading A.estimate (ind i) f))
    (b : Fin m → ℕ → Ω → Fin k → ℝ)
    (hIndicators : ∀ j n ω i, J.marginalEffect j n ω i = b j n ω (ind i)) :
    (fun i j => covariance (G i) (G j) P) =
      factorModelCov (A.loading A.estimate) (A.factorCovariance A.estimate)
        (diagonal (A.residualVariance A.estimate)) ∧
    (∀ (r : ℕ) (Γ : Matrix (Fin q) (Fin r) ℝ)
      (Φ₂ : Matrix (Fin r) (Fin r) ℝ) (ψ : Fin q → ℝ),
      A.factorCovariance A.estimate = factorModelCov Γ Φ₂ (diagonal ψ) →
      (fun i j => covariance (G i) (G j) P) =
        factorModelCov (A.loading A.estimate) (factorModelCov Γ Φ₂ (diagonal ψ))
          (diagonal (A.residualVariance A.estimate))) ∧
    (∀ j, J.trueMarginalEffect j = J.trueFactorEffect j •
      (fun i => A.loading A.estimate (ind i) f) → TendstoInDistribution
      (fun n ω => qSNP J j n ω)
      atTop id (fun _ => P) (chiSquareNull (p - 1))) ∧
    (∀ j, J.trueMarginalEffect j = J.trueFactorEffect j •
      (fun i => A.loading A.estimate (ind i) f) → J.trueFactorEffect j = 0 →
      TendstoInDistribution
      (fun (n : ℕ) ω => (n : ℝ) * J.factorEffect j n ω ^ 2 *
        ((fun i => A.loading A.estimate (ind i) f) ⬝ᵥ
          ((J.samplingCovariance j)⁻¹ *ᵥ (fun i => A.loading A.estimate (ind i) f))))
      atTop id (fun _ => P) (chiSquareNull 1)) ∧
    (∀ j, (¬ ∃ β : ℝ, J.trueMarginalEffect j = β •
      (fun i => A.loading A.estimate (ind i) f)) → ∀ threshold : ℝ,
      Tendsto (fun n => P.real {ω | flagsHeterogeneity J j n ω threshold}) atTop (𝓝 1)) := by
  -- Check the study-design claims in the statement. The two results applied below are more
  -- general: the covariance identity needs no chromosome split, and the pointwise SNP limits
  -- need only the restricted vector, not how it was selected from the full scan.
  have _halves : A.training.Nonempty ∧ A.confirmation.Nonempty := by
    simpa only [← Finset.card_pos, A.trainingCard, A.confirmationCard, and_self] using hc
  have _scan : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have _omitted (i : Fin k) (hi : i ∉ Set.range ind) : A.loading A.estimate i f = 0 :=
    A.estimateMem i f (mt (hind i).mp hi)
  have _restricted (j n ω) : J.marginalEffect j n ω = b j n ω ∘ ind :=
    funext (hIndicators j n ω)
  have hcov := factor_covariance (A.loading A.estimate) (A.factorCovariance A.estimate)
    (diagonal (A.residualVariance A.estimate)) G F E hF hE hG hΦ hΘ hcross
  refine ⟨hcov, ?_, fun j => (snp_limits hl J j).1, fun j => (snp_limits hl J j).2.1,
    fun j => (snp_limits hl J j).2.2⟩
  intro r Γ Φ₂ ψ h
  rw [← h]
  exact hcov

end WantedExt.Biology.GenomicSEMWanted
