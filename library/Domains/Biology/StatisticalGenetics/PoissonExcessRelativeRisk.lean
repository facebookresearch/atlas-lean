/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.CovarianceMatrix
public import MathlibExt.Probability.Statistics.FisherInformation
public import MathlibExt.Probability.Statistics.MonotoneLikelihoodRatio
public import MathlibExt.Probability.Statistics.PCA
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Moments.Covariance
public import Domains.Biology.StatisticalGenetics.PoissonExcessRelativeRiskSumaCovarianceComputation

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# SUMA-corrected variance for the Poisson excess relative risk model

`WantedExt.Biology.PoissonExcessRelativeRiskWanted.poisson_err_suma_corrected_variance`
gives the Poisson likelihood, Fisher information, dose-error covariance correction,
first-order fit expansion, and dose sensitivity.
-/

@[expose] public section

namespace WantedExt.Biology.PoissonExcessRelativeRiskWanted

open MeasureTheory ProbabilityTheory Filter Matrix
open MathlibExt.Probability.Finance.PortfolioVariance (covMatrix)
open scoped BigOperators Topology

/-- Fixed person-year design: follow-up times, three background covariates, two effect
modifiers, and the known second exposure. -/
structure ERRDesign (n : ℕ) where
  time : Fin n → ℝ
  background : Fin 3 → Fin n → ℝ
  modifier : Fin 2 → Fin n → ℝ
  knownDose : Fin n → ℝ

/-- Background hazard $e^{a_0 + a_1 C_{1,i} + a_2 C_{2,i} + a_3 C_{3,i}}$ of person-year $i$, with
the parameter order $\theta = (a_0, a_1, a_2, a_3, b_1, a_4, a_5, b_2)$. -/
noncomputable def backgroundRate {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ)
    (i : Fin n) : ℝ :=
  Real.exp (θ 0 + θ 1 * d.background 0 i + θ 2 * d.background 1 i +
    θ 3 * d.background 2 i)

/-- Multiplicative effect modifier $e^{a_4 A_{1,i} + a_5 A_{2,i}}$ of the uncertain first dose
for person-year $i$. -/
noncomputable def effectModifier {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ)
    (i : Fin n) : ℝ :=
  Real.exp (θ 5 * d.modifier 0 i + θ 6 * d.modifier 1 i)

/-- Excess relative risk hazard of person-year $i$ at the first-exposure vector $x$:
the background rate $r_i$ (`backgroundRate`) times $1 + b_1 x_i m_i + b_2 X_{2,i}$, where
$m_i = e^{a_4 A_{1,i} + a_5 A_{2,i}}$ is the effect modifier and $X_{2,i}$ the known dose. -/
noncomputable def hazard {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ)
    (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  backgroundRate d θ i * (1 + θ 4 * x i * effectModifier d θ i + θ 7 * d.knownDose i)

/-- The Poisson mean $t_i h_i$ of person-year $i$: its follow-up time times its hazard. -/
noncomputable def countMean {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ)
    (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => d.time i * hazard d θ x i

/-- Independent Poisson event counts with means $t_i h_i$, conditional on a fixed dose vector;
a negative mean is read as $0$. -/
noncomputable def countLaw {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ)
    (x : Fin n → ℝ) : Measure (Fin n → ℕ) :=
  Measure.pi fun i => poissonMeasure (Real.toNNReal (countMean d θ x i))

/-- Product Poisson likelihood $\prod_i e^{-\mu_i} \mu_i^{y_i} / y_i!$ of the counts $y$, with means
$\mu_i = t_i h_i$. -/
noncomputable def likelihood {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ)
    (x : Fin n → ℝ) (y : Fin n → ℕ) : ℝ :=
  ∏ i, poissonLik (fun _ => countMean d θ x i) (y i) 0

/-- The piecewise-exponential survival likelihood $\prod_i h_i^{y_i}\, e^{-t_i h_i}$ of the counts
$y$, with hazards $h_i$ at the dose vector $x$ and follow-up times $t_i$. -/
noncomputable def survivalLikelihood {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ)
    (x : Fin n → ℝ) (y : Fin n → ℕ) : ℝ :=
  ∏ i, hazard d θ x i ^ y i * Real.exp (-countMean d θ x i)

/-- The SUMA dose-error relations under the law $P$ of the dose errors, given the Monte Carlo
mean vector $z$: the shared errors $\epsilon_{SM}, \epsilon_{SA}$ and the unshared errors
$\epsilon_{M,i}, \epsilon_{A,i}$ are integrable, with $E\epsilon_{SM} = E\epsilon_{M,i} = 1$ and
$E\epsilon_{SA} = E\epsilon_{A,i} = 0$; almost surely
$x_i = \epsilon_{SM}\,\epsilon_{M,i}\,z_i + \epsilon_{SA} + \epsilon_{A,i}$; and $E x_i = z_i$ (the
Berkson condition). -/
def IsSUMA {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    (x : Ω → Fin n → ℝ) (z : Fin n → ℝ) (sm sa : Ω → ℝ)
    (um ua : Fin n → Ω → ℝ) : Prop :=
  Integrable sm P ∧ Integrable sa P ∧
  (∀ i, Integrable (um i) P ∧ Integrable (ua i) P) ∧
  (∫ ω, sm ω ∂P) = 1 ∧ (∫ ω, sa ω ∂P) = 0 ∧
  (∀ i, (∫ ω, um i ω ∂P) = 1 ∧ (∫ ω, ua i ω ∂P) = 0) ∧
  (∀ᵐ ω ∂P, ∀ i, x ω i = sm ω * um i ω * z i + sa ω + ua i ω) ∧
  (∀ i, (∫ ω, x ω i ∂P) = z i)

/-- The law of the event counts averaged over the dose errors: the mixture under $P$ of the
independent Poisson laws at the doses $x(\omega)$. -/
noncomputable def mixtureLaw {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (d : ERRDesign n) (θ : Fin 8 → ℝ) (x : Ω → Fin n → ℝ) :
    Measure (Fin n → ℕ) :=
  P.bind fun ω => countLaw d θ (x ω)

/-- The $8 \times n$ matrix $Q$ with $Q_{ji} = \partial_{\theta_j} \log h_i(z)$: the derivative of
the log hazard of person-year $i$ at the mean doses $z$ in the parameter $\theta_j$. -/
noncomputable def logRateDerivatives {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ)
    (z : Fin n → ℝ) : Matrix (Fin 8) (Fin n) ℝ :=
  fun j i => deriv (fun (s : ℝ) => Real.log (hazard d (θ + s • Pi.single j 1) z i)) 0

/-- The Poisson score $S(y) = Q\,(y - \mu)$ at the mean-dose fit, with $\mu_i = t_i h_i(z)$, for
real count vectors $y$. -/
noncomputable def score {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ)
    (z y : Fin n → ℝ) : Fin 8 → ℝ :=
  (logRateDerivatives d θ z).mulVec (y - countMean d θ z)

/-- The Fisher information of the Poisson model at the mean doses along the line $\theta + s v$, at
$s = 0$. -/
noncomputable def directionalInformation {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ)
    (z : Fin n → ℝ) (v : Fin 8 → ℝ) : ℝ :=
  MathlibExt.Probability.Statistics.FisherInformation.fisherInformation Measure.count
    (fun (s : ℝ) y => likelihood d (θ + s • v) z y) 0

/-- The Fisher information matrix with entries $I_{jl} = (I(e_j + e_l) - I(e_j - e_l)) / 4$,
where $I(v)$ is the directional Fisher information along $v$. -/
noncomputable def information {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ)
    (z : Fin n → ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  fun j l => (directionalInformation d θ z (Pi.single j 1 + Pi.single l 1) -
    directionalInformation d θ z (Pi.single j 1 - Pi.single l 1)) / 4

/-- The diagonal matrix $G = \operatorname{diag}(t_i\, r_i\, m_i)$, with the background rate
$r_i = e^{a_0 + a_1 C_{1,i} + a_2 C_{2,i} + a_3 C_{3,i}}$ and the effect modifier
$m_i = e^{a_4 A_{1,i} + a_5 A_{2,i}}$. The source prints it without the factor
$m_i$. -/
noncomputable def doseSensitivity {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i => d.time i * backgroundRate d θ i * effectModifier d θ i

/-- The first-order estimator $\theta + I^{-1} S(y)$. -/
noncomputable def linearizedEstimate {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ)
    (z y : Fin n → ℝ) : Fin 8 → ℝ :=
  θ + (information d θ z)⁻¹.mulVec (score d θ z y)

open scoped NNReal ENNReal

private lemma countLaw_probability {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ)
    (v : Fin n → ℝ) : IsProbabilityMeasure (countLaw d θ v) := by
  unfold countLaw
  infer_instance

private lemma likelihood_mass {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ) (v : Fin n → ℝ)
    (hv : ∀ i, 0 ≤ countMean d θ v i) (y : Fin n → ℕ) :
    (countLaw d θ v).real {y} = likelihood d θ v y := by
  rw [measureReal_def, countLaw, Measure.pi_singleton, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← measureReal_def, poissonMeasure_real_singleton, Real.coe_toNNReal _ (hv i)]
  rfl

private lemma survival_eq {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ) (v : Fin n → ℝ)
    (ht : ∀ i, 0 < d.time i) (y : Fin n → ℕ) :
    survivalLikelihood d θ v y =
      (∏ i, (y i).factorial / d.time i ^ y i) * likelihood d θ v y := by
  rw [survivalLikelihood, likelihood, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [poissonLik, countMean, mul_pow]
  have hf : (↑(y i).factorial : ℝ) ≠ 0 := by positivity
  have ht' : d.time i ^ y i ≠ 0 := pow_ne_zero _ (ht i).ne'
  field_simp

private lemma poisson_moments (r : ℝ≥0) :
    MemLp (fun k : ℕ => (k : ℝ)) 2 (poissonMeasure r) ∧
      (∫ k : ℕ, (k : ℝ) ∂poissonMeasure r) = r ∧
      (∫ k : ℕ, (k : ℝ) ^ 2 ∂poissonMeasure r) = (r : ℝ) ^ 2 + r := by
  let p (k : ℕ) : ℝ := Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / k.factorial
  have hmass : HasSum p 1 := hasSum_one_poissonMeasure r
  have hshift (k : ℕ) : p (k + 1) * (↑(k + 1) : ℝ) = (r : ℝ) * p k := by
    simp only [p, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    field_simp
  have hfirst : HasSum (fun k : ℕ => p k * (k : ℝ)) (r : ℝ) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, sub_zero]
    convert (hmass.mul_left (r : ℝ)) using 1
    · exact funext hshift
    · simp
  have hfact : HasSum (fun k : ℕ => p k * (k : ℝ) * ((k : ℝ) - 1)) ((r : ℝ) ^ 2) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_mul, sub_zero]
    rw [pow_two]
    convert (hfirst.mul_left (r : ℝ)) using 1
    funext k
    rw [hshift, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, mul_assoc]
  have hsecond : HasSum (fun k : ℕ => p k * (k : ℝ) ^ 2) ((r : ℝ) ^ 2 + r) := by
    convert hfact.add hfirst using 1
    funext k
    ring
  have hLp : MemLp (fun k : ℕ => (k : ℝ)) 2 (poissonMeasure r) := by
    apply (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).2
    apply integrable_poissonMeasure_iff.mpr
    simpa only [p, Real.norm_eq_abs, abs_sq] using hsecond.summable
  refine ⟨hLp, ?_, ?_⟩
  · rw [integral_poissonMeasure]
    exact hfirst.tsum_eq
  · rw [integral_poissonMeasure]
    exact hsecond.tsum_eq

private lemma countLaw_moments {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ) (v : Fin n → ℝ)
    (hv : ∀ i, 0 ≤ countMean d θ v i) :
    let Y := fun (i : Fin n) (y : Fin n → ℕ) => (y i : ℝ)
    let K := countLaw d θ v
    (∀ i, MemLp (Y i) 2 K) ∧
    (∀ i, (∫ y, Y i y ∂K) = countMean d θ v i) ∧
    covMatrix K Y = Matrix.diagonal (countMean d θ v) := by
  intro Y K
  let := countLaw_probability d θ v
  let rate := fun i => Real.toNNReal (countMean d θ v i)
  have hcoe (i : Fin n) : (rate i : ℝ) = countMean d θ v i := Real.coe_toNNReal _ (hv i)
  have hlp (i : Fin n) : MemLp (Y i) 2 K :=
    (poisson_moments (rate i)).1.comp_measurePreserving
      (measurePreserving_eval (fun j => poissonMeasure (rate j)) i)
  have hmean (i : Fin n) : (∫ y, Y i y ∂K) = countMean d θ v i := by
    change (∫ y, (y i : ℝ) ∂Measure.pi (fun j => poissonMeasure (rate j))) = _
    rw [integral_comp_eval (μ := fun (j : Fin n) => poissonMeasure (rate j))
      (i := i) (f := fun k : ℕ => (k : ℝ))
      Measurable.of_discrete.aestronglyMeasurable, (poisson_moments (rate i)).2.1, hcoe]
  have hsq (i : Fin n) : (∫ y, Y i y ^ 2 ∂K) =
      (countMean d θ v i) ^ 2 + countMean d θ v i := by
    change (∫ y, (y i : ℝ) ^ 2 ∂Measure.pi (fun j => poissonMeasure (rate j))) = _
    rw [integral_comp_eval (μ := fun (j : Fin n) => poissonMeasure (rate j))
      (i := i) (f := fun k : ℕ => (k : ℝ) ^ 2)
      Measurable.of_discrete.aestronglyMeasurable, (poisson_moments (rate i)).2.2, hcoe]
  refine ⟨hlp, hmean, ?_⟩
  ext i j
  change covariance (Y i) (Y j) K = _
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq, covariance_eq_sub (hlp i) (hlp i), hmean]
    simp only [Pi.mul_apply, ← pow_two, hsq]
    ring
  · rw [Matrix.diagonal_apply_ne _ hij]
    have hind : iIndepFun Y K :=
      iIndepFun_pi (μ := fun j => poissonMeasure (rate j))
        (X := fun _ (k : ℕ) => (k : ℝ)) (fun _ => Measurable.of_discrete.aemeasurable)
    exact (hind.indepFun hij).covariance_eq_zero (hlp i) (hlp j)

private lemma covMatrix_mulVec {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ι → Ω → ℝ}
    (hX : ∀ i, MemLp (X i) 2 P) (A : Matrix κ ι ℝ) :
    covMatrix P (fun j ω => A.mulVec (fun i => X i ω) j) = A * covMatrix P X * Aᵀ := by
  ext j k
  simp only [covMatrix, Matrix.of_apply, Matrix.mulVec, dotProduct]
  rw [covariance_fun_sum_fun_sum (fun i => (hX i).const_mul (A j i))
    (fun i => (hX i).const_mul (A k i))]
  simp only [covariance_const_mul_left, covariance_const_mul_right, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  ring

private lemma dose_affine {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ) (z v : Fin n → ℝ)
    (i : Fin n) :
    countMean d θ v i = countMean d θ z i + θ 4 * doseSensitivity d θ i i * (v i - z i) := by
  simp only [countMean, hazard, doseSensitivity, Matrix.diagonal_apply_eq]
  ring

private lemma dose_derivative {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ) (z : Fin n → ℝ)
    (i : Fin n) :
    deriv (fun u => countMean d θ (Function.update z i u) i) (z i) =
      θ 4 * doseSensitivity d θ i i := by
  have hd := (((hasDerivAt_id' (x := z i)).sub_const (z i)).const_mul
    (θ 4 * doseSensitivity d θ i i)).const_add (countMean d θ z i)
  apply HasDerivAt.deriv
  simpa only [dose_affine d θ z (Function.update z i _), Function.update_self, sub_zero,
    mul_one] using hd

private lemma integral_mixture {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : Kernel Ω Y} [IsMarkovKernel K]
    {f : Y → ℝ} (hf : Integrable f (K ∘ₘ P)) :
    (∫ y, f y ∂(K ∘ₘ P)) = ∫ ω, ∫ y, f y ∂K ω ∂P := by
  rw [Measure.comp_eq_comp_const_apply] at hf ⊢
  exact Kernel.integral_comp hf

private lemma mixture_moments {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (d : ERRDesign n)
    (θ : Fin 8 → ℝ) (z : Fin n → ℝ) (x : Ω → Fin n → ℝ)
    (hx : Measurable x) (hx₂ : ∀ i, MemLp (fun ω => x ω i) 2 P)
    (hmean : ∀ ω i, 0 ≤ countMean d θ (x ω) i)
    (hz : ∀ i, (∫ ω, x ω i ∂P) = z i)
    (hkernel : Measurable (fun ω => countLaw d θ (x ω))) :
    let Y := fun (i : Fin n) (y : Fin n → ℕ) => (y i : ℝ)
    let N := mixtureLaw P d θ x
    let G := doseSensitivity d θ
    let V := covMatrix P (fun i ω => x ω i)
    (∀ i, MemLp (Y i) 2 N) ∧
      covMatrix N Y = Matrix.diagonal (countMean d θ z) + θ 4 ^ 2 • (G * V * Gᵀ) := by
  intro Y N G V
  let K : Kernel Ω (Fin n → ℕ) := ⟨_, hkernel⟩
  let : IsMarkovKernel K := ⟨fun ω => countLaw_probability d θ (x ω)⟩
  change (∀ i, MemLp (Y i) 2 (K ∘ₘ P)) ∧ covMatrix (K ∘ₘ P) Y = _
  let rate (i : Fin n) (ω : Ω) := countMean d θ (x ω) i
  have hrate (i : Fin n) :
      rate i = fun ω => θ 4 * G i i * x ω i + (countMean d θ z i - θ 4 * G i i * z i) := by
    funext ω
    rw [show rate i ω = countMean d θ (x ω) i from rfl, dose_affine d θ z]
    dsimp [G]
    ring
  have hlp (i : Fin n) : MemLp (rate i) 2 P := by
    rw [hrate]
    exact ((hx₂ i).const_mul _).add (memLp_const _)
  have hμ (i : Fin n) : (∫ ω, rate i ω ∂P) = countMean d θ z i := by
    have hxi : Integrable (fun ω => x ω i) P :=
      ⟨((measurable_pi_apply i).comp hx).aestronglyMeasurable,
        ((hx₂ i).integrable (by norm_num)).hasFiniteIntegral⟩
    rw [hrate, integral_add (hxi.const_mul _) (integrable_const _),
      integral_const_mul, hz, integral_const]
    simp
  have hconditional (ω : Ω) := countLaw_moments d θ (x ω) (hmean ω)
  have hprod (ω : Ω) (i j : Fin n) :
      (∫ y, Y i y * Y j y ∂K ω) =
        Matrix.diagonal (fun k => rate k ω) i j + rate i ω * rate j ω := by
    let := countLaw_probability d θ (x ω)
    have hc := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A i j) (hconditional ω).2.2
    change covariance (Y i) (Y j) (countLaw d θ (x ω)) = _ at hc
    rw [covariance_eq_sub ((hconditional ω).1 i) ((hconditional ω).1 j)] at hc
    simp only [Pi.mul_apply, (hconditional ω).2.1] at hc
    change (∫ y, Y i y * Y j y ∂countLaw d θ (x ω)) =
      Matrix.diagonal (countMean d θ (x ω)) i j + rate i ω * rate j ω
    dsimp [rate]
    linarith
  have hy (i : Fin n) : MemLp (Y i) 2 (K ∘ₘ P) := by
    apply (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).2
    apply (Measure.integrable_comp_iff Measurable.of_discrete.aestronglyMeasurable).2
    refine ⟨ae_of_all _ fun ω =>
      (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).1
        ((hconditional ω).1 i), ?_⟩
    simp_rw [Real.norm_eq_abs, abs_sq, pow_two, hprod, Matrix.diagonal_apply_eq]
    exact ((hlp i).integrable (by norm_num)).add ((hlp i).integrable_mul (hlp i))
  have hymean (i : Fin n) : (∫ y, Y i y ∂(K ∘ₘ P)) = ∫ ω, rate i ω ∂P := by
    rw [integral_mixture ((hy i).integrable (by norm_num))]
    exact integral_congr_ae (ae_of_all _ fun ω => (hconditional ω).2.1 i)
  refine ⟨hy, ?_⟩
  have hs (i j : Fin n) : (∫ ω, Matrix.diagonal (fun k => rate k ω) i j ∂P) =
      Matrix.diagonal (countMean d θ z) i j := by
    by_cases hij : i = j
    · subst j
      simpa only [Matrix.diagonal_apply_eq] using hμ i
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hsint (i j : Fin n) : Integrable (fun ω => Matrix.diagonal (fun k => rate k ω) i j) P := by
    by_cases hij : i = j
    · subst j
      simpa only [Matrix.diagonal_apply_eq] using (hlp i).integrable (by norm_num)
    · simpa only [Matrix.diagonal_apply_ne _ hij] using (integrable_const (0 : ℝ) (μ := P))
  have hc (i j : Fin n) :
      covariance (Y i) (Y j) (K ∘ₘ P) =
        Matrix.diagonal (countMean d θ z) i j + covariance (rate i) (rate j) P := by
    rw [covariance_eq_sub (hy i) (hy j), covariance_eq_sub (hlp i) (hlp j),
      integral_mixture ((hy i).integrable_mul (hy j)), hymean, hymean]
    simp_rw [Pi.mul_apply, hprod]
    have hmul : Integrable (fun ω => rate i ω * rate j ω) P := (hlp i).integrable_mul (hlp j)
    rw [integral_add (hsint i j) hmul, hs]
    ring
  ext i j
  change covariance (Y i) (Y j) (K ∘ₘ P) = _
  rw [hc, Matrix.add_apply]
  congr 1
  rw [hrate, hrate, covariance_add_const_left (((hx₂ i).const_mul _).integrable (by norm_num)),
    covariance_add_const_right (((hx₂ j).const_mul _).integrable (by norm_num)),
    covariance_const_mul_left, covariance_const_mul_right]
  simp only [G, doseSensitivity, Matrix.diagonal_transpose, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq, V, covMatrix,
    Matrix.of_apply]
  ring

private lemma hazard_smooth {n : ℕ} (d : ERRDesign n) (z : Fin n → ℝ) (i : Fin n) :
    ContDiff ℝ 2 (fun θ => hazard d θ z i) := by
  unfold hazard backgroundRate effectModifier
  fun_prop

private lemma parameterLine_derivative {m : ℕ} (θ v : Fin m → ℝ) :
    HasDerivAt (fun s : ℝ => θ + s • v) v 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (x := (0 : ℝ))).smul_const v).const_add θ

private lemma logRateDerivatives_eq {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ) (z : Fin n → ℝ)
    (j : Fin 8) (i : Fin n) (hz : hazard d θ z i ≠ 0) :
    logRateDerivatives d θ z j i =
      fderiv ℝ (fun t => hazard d t z i) θ (Pi.single j 1) / hazard d θ z i := by
  have hd := (hazard_smooth d z i).differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)
  have h := (hd θ).hasFDerivAt.comp_hasDerivAt_of_eq (x := 0)
    (parameterLine_derivative θ (Pi.single j 1)) (by simp)
  have h0 : hazard d (θ + (0 : ℝ) • Pi.single j 1) z i ≠ 0 := by simpa using hz
  simpa only [logRateDerivatives, Function.comp_def, zero_smul, add_zero] using (h.log h0).deriv

private lemma mean_hasFDerivAt {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ) (z : Fin n → ℝ)
    (i : Fin n) :
    HasFDerivAt (fun t => countMean d t z i)
      (d.time i • fderiv ℝ (fun t => hazard d t z i) θ) θ :=
  (((hazard_smooth d z i).differentiable (by decide) θ).hasFDerivAt).const_mul _

private lemma mean_derivative_apply {n : ℕ} (d : ERRDesign n) (θ v : Fin 8 → ℝ) (z : Fin n → ℝ)
    (i : Fin n) (hz : hazard d θ z i ≠ 0) :
    (d.time i • fderiv ℝ (fun t => hazard d t z i) θ) v =
      countMean d θ z i * (logRateDerivatives d θ z)ᵀ.mulVec v i := by
  have hv : (∑ j : Fin 8, v j • Pi.single j (1 : ℝ)) = v := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [← hv]
  simp only [smul_apply, smul_eq_mul, map_sum, map_smul,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, countMean, Finset.mul_sum,
    logRateDerivatives_eq d θ z _ i hz]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

private lemma poissonLik_derivative {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0)
    (hpos : 0 < f 0) (k : ℕ) :
    HasDerivAt (poissonLik f k)
      (poissonLik f k 0 * ((k : ℝ) - f 0) * (f' / f 0)) 0 := by
  have h := ((hf.neg.exp.mul (hf.pow k)).div_const (k.factorial : ℝ))
  refine h.congr_deriv ?_
  change (Real.exp (-f 0) * -f' * f 0 ^ k +
    Real.exp (-f 0) * ((k : ℝ) * f 0 ^ (k - 1) * f')) / k.factorial = _
  cases k with
  | zero =>
    simp [poissonLik]
    field_simp
  | succ k =>
    simp only [poissonLik, Nat.succ_sub_one, pow_succ]
    field_simp
    ring

private lemma likelihood_derivative {n : ℕ} (d : ERRDesign n) (θ v : Fin 8 → ℝ)
    (z : Fin n → ℝ) (ht : ∀ i, 0 < d.time i) (hz : ∀ i, 0 < hazard d θ z i)
    (y : Fin n → ℕ) :
    deriv (fun s : ℝ => likelihood d (θ + s • v) z y) 0 =
      likelihood d θ z y *
        ∑ i, (logRateDerivatives d θ z)ᵀ.mulVec v i * ((y i : ℝ) - countMean d θ z i) := by
  let f (i : Fin n) (s : ℝ) := countMean d (θ + s • v) z i
  let w := (logRateDerivatives d θ z)ᵀ.mulVec v
  have h0 (i : Fin n) : f i 0 = countMean d θ z i := by simp [f]
  have hp (i : Fin n) : 0 < f i 0 := by
    rw [h0]
    exact mul_pos (ht i) (hz i)
  have hd (i : Fin n) : HasDerivAt (f i) (f i 0 * w i) 0 := by
    rw [h0, ← mean_derivative_apply d θ v z i (hz i).ne']
    exact (mean_hasFDerivAt d θ z i).comp_hasDerivAt_of_eq (x := 0) (parameterLine_derivative θ v)
      (by simp)
  have hp' (i : Fin n) : HasDerivAt (poissonLik (f i) (y i))
      (poissonLik (f i) (y i) 0 * ((y i : ℝ) - f i 0) * w i) 0 := by
    simpa only [mul_div_cancel_left₀ _ (hp i).ne'] using poissonLik_derivative (hd i) (hp i) (y i)
  have h := (HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ => hp' i).deriv
  change deriv (fun s => ∏ i, poissonLik (f i) (y i) s) 0 = _
  rw [h, Finset.mul_sum]
  have hlik (i : Fin n) : poissonLik (f i) (y i) 0 =
      poissonLik (fun _ => countMean d θ z i) (y i) 0 := by simp only [poissonLik, h0]
  simp only [likelihood, ← hlik, smul_eq_mul]
  simp only [← h0]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.prod_erase_mul _ (fun j => poissonLik (f j) (y j) 0) hi]
  ring

private lemma directionalInformation_eq {n : ℕ} (d : ERRDesign n) (θ v : Fin 8 → ℝ)
    (z : Fin n → ℝ) (ht : ∀ i, 0 < d.time i) (hz : ∀ i, 0 < hazard d θ z i) :
    directionalInformation d θ z v =
      ∑ i, ((logRateDerivatives d θ z)ᵀ.mulVec v i) ^ 2 * countMean d θ z i := by
  let K := countLaw d θ z
  let p := likelihood d θ z
  let w := (logRateDerivatives d θ z)ᵀ.mulVec v
  let Y (i : Fin n) (y : Fin n → ℕ) : ℝ := (y i : ℝ) - countMean d θ z i
  let U (y : Fin n → ℕ) : ℝ := ∑ i, w i * Y i y
  let := countLaw_probability d θ z
  have hμ (i : Fin n) : 0 < countMean d θ z i := mul_pos (ht i) (hz i)
  have hp (y : Fin n → ℕ) : 0 < p y := by
    simp only [p, likelihood, poissonLik]
    exact Finset.prod_pos fun i _ => by have := hμ i; positivity
  have hK : K = Measure.count.withDensity (fun y => ENNReal.ofReal (p y)) := by
    apply Measure.ext_of_singleton
    intro y
    rw [withDensity_apply _ (measurableSet_singleton y), lintegral_singleton]
    simp only [Measure.count_singleton, mul_one]
    change countLaw d θ z {y} = ENNReal.ofReal (likelihood d θ z y)
    rw [← likelihood_mass d θ z (fun i => (hμ i).le) y, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top K _)]
  have hinfo : directionalInformation d θ z v = ∫ y, U y ^ 2 ∂K := by
    rw [hK, integral_withDensity_eq_integral_toReal_smul Measurable.of_discrete
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) (fun y => U y ^ 2)]
    unfold directionalInformation
      MathlibExt.Probability.Statistics.FisherInformation.fisherInformation
    apply integral_congr_ae
    refine ae_of_all _ fun y => ?_
    simp only [zero_smul, add_zero]
    rw [likelihood_derivative d θ v z ht hz]
    change (p y * U y) ^ 2 / p y = (ENNReal.ofReal (p y)).toReal * U y ^ 2
    rw [ENNReal.toReal_ofReal (hp y).le]
    field_simp
  have hmom := countLaw_moments d θ z (fun i => (hμ i).le)
  have hy (i : Fin n) : MemLp (Y i) 2 K := (hmom.1 i).sub (memLp_const _)
  have hu : MemLp U 2 K := memLp_finsetSum _ fun i _ => (hy i).const_mul (w i)
  have hEY (i : Fin n) : (∫ y, Y i y ∂K) = 0 := by
    rw [show Y i = fun y => (y i : ℝ) - countMean d θ z i from rfl,
      integral_sub ((hmom.1 i).integrable (by norm_num)) (integrable_const _), hmom.2.1]
    simp
  have hEU : (∫ y, U y ∂K) = 0 := by
    unfold U
    rw [integral_finsetSum _ (fun i _ => ((hy i).const_mul _).integrable (by norm_num))]
    simp [integral_const_mul, hEY]
  have hcov (i j : Fin n) : covariance (Y i) (Y j) K = Matrix.diagonal (countMean d θ z) i j := by
    have h := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A i j) hmom.2.2
    change covariance (fun y : Fin n → ℕ => (y i : ℝ)) (fun y => (y j : ℝ)) K = _ at h
    dsimp only [Y]
    rw [covariance_sub_const_left ((hmom.1 i).integrable (by norm_num)),
      covariance_sub_const_right ((hmom.1 j).integrable (by norm_num))]
    exact h
  rw [hinfo, ← show covariance U U K = ∫ y, U y ^ 2 ∂K by
    rw [covariance_eq_sub hu hu, hEU, zero_mul, sub_zero]
    simp only [Pi.mul_apply, pow_two]]
  unfold U
  rw [covariance_fun_sum_fun_sum (fun i => (hy i).const_mul (w i))
    (fun i => (hy i).const_mul (w i))]
  simp only [covariance_const_mul_left, covariance_const_mul_right, hcov]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [Matrix.diagonal_apply_eq]
    ring
  · intro j _ hji
    simp [Matrix.diagonal_apply_ne _ (Ne.symm hji)]
  · simp

private lemma information_eq {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ) (z : Fin n → ℝ)
    (ht : ∀ i, 0 < d.time i) (hz : ∀ i, 0 < hazard d θ z i) :
    information d θ z = logRateDerivatives d θ z * Matrix.diagonal (countMean d θ z) *
      (logRateDerivatives d θ z)ᵀ := by
  ext j k
  simp only [information, directionalInformation_eq d θ _ z ht hz, Matrix.mul_apply
    (M := logRateDerivatives d θ z * Matrix.diagonal (countMean d θ z)),
    Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.mulVec_add, Matrix.mulVec_sub,
    Matrix.mulVec_single_one, Matrix.col_apply, Pi.add_apply, Pi.sub_apply]
  rw [← Finset.sum_sub_distrib]
  simp only [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma logRateDerivatives_differentiable {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ)
    (z : Fin n → ℝ) (j : Fin 8) (i : Fin n) (hz : hazard d θ z i ≠ 0) :
    DifferentiableAt ℝ (fun t => logRateDerivatives d t z j i) θ := by
  have hs := hazard_smooth d z i
  have hd := hs.differentiable (by decide)
  have hdf := (hs.fderiv_right (m := 1) (by decide)).differentiable (by decide) θ
  have he : DifferentiableAt ℝ
      (fun t => fderiv ℝ (fun q => hazard d q z i) t (Pi.single j 1)) θ :=
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1 : Fin 8 → ℝ)).differentiableAt.comp θ hdf
  have hdθ : DifferentiableAt ℝ (fun t : Fin 8 → ℝ => hazard d t z i) θ := hd θ
  have hne : (fun t : Fin 8 → ℝ => hazard d t z i) θ ≠ 0 := hz
  apply (he.mul (hdθ.inv hne)).congr_of_eventuallyEq
  filter_upwards [hdθ.continuousAt.eventually_ne hne] with t ht
  change logRateDerivatives d t z j i =
    fderiv ℝ (fun q => hazard d q z i) t (Pi.single j 1) * (hazard d t z i)⁻¹
  rw [← div_eq_mul_inv]
  exact logRateDerivatives_eq d t z j i ht

private lemma fit_expansion {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ) (z : Fin n → ℝ)
    (hz : ∀ i, 0 < hazard d θ z i) {I : Matrix (Fin 8) (Fin 8) ℝ}
    (hI : I = logRateDerivatives d θ z * Matrix.diagonal (countMean d θ z) *
      (logRateDerivatives d θ z)ᵀ) (hinv : IsUnit I.det)
    (fit : (Fin n → ℝ) → (Fin 8 → ℝ)) (hfit : fit (countMean d θ z) = θ)
    (hd : DifferentiableAt ℝ fit (countMean d θ z))
    (hs : ∀ᶠ y in 𝓝 (countMean d θ z), score d (fit y) z y = 0) :
    (fun y => fit y - θ - I⁻¹.mulVec (score d θ z y)) =o[𝓝 (countMean d θ z)]
      (fun y => y - countMean d θ z) := by
  let μ := countMean d θ z
  let Q := logRateDerivatives d θ z
  let B := Matrix.diagonal μ * Qᵀ
  let L := fderiv ℝ fit μ
  have hIB : I = Q * B := hI.trans (Matrix.mul_assoc _ _ _)
  have hL (v : Fin n → ℝ) : L v = I⁻¹.mulVec (Q.mulVec v) := by
    let y (s : ℝ) := μ + s • v
    have hy := parameterLine_derivative μ v
    have hy0 : y 0 = μ := by simp [y]
    have hfit0 : fit (y 0) = θ := hy0 ▸ hfit
    have hf : HasDerivAt (fun s => fit (y s)) (L v) 0 :=
      hd.hasFDerivAt.comp_hasDerivAt_of_eq (x := 0) hy hy0.symm
    have hr (i : Fin n) : HasDerivAt (fun s => y s i - countMean d (fit (y s)) z i)
        (v i - B.mulVec (L v) i) 0 := by
      have hm := (mean_hasFDerivAt d θ z i).comp_hasDerivAt_of_eq (x := 0) hf hfit0.symm
      rw [mean_derivative_apply d θ (L v) z i (hz i).ne'] at hm
      simpa only [B, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Pi.mul_apply,
        Pi.sub_apply, Function.comp_apply, μ, Q, y] using!
        ((hasDerivAt_pi.1 hy) i).sub hm
    have hq (j : Fin 8) (i : Fin n) :
        DifferentiableAt ℝ (fun s => logRateDerivatives d (fit (y s)) z j i) 0 := by
      have hh := logRateDerivatives_differentiable d θ z j i (hz i).ne'
      rw [← hfit0] at hh
      exact hh.comp 0 hf.differentiableAt
    have hterm (j : Fin 8) (i : Fin n) :
        HasDerivAt (fun s => logRateDerivatives d (fit (y s)) z j i *
          (y s i - countMean d (fit (y s)) z i))
          (Q j i * (v i - B.mulVec (L v) i)) 0 := by
      simpa only [Pi.mul_apply, hy0, μ, hfit, Q, sub_self, mul_zero, zero_add] using!
        (hq j i).hasDerivAt.mul (hr i)
    have hevent : ∀ᶠ s in 𝓝 (0 : ℝ), score d (fit (y s)) z (y s) = 0 :=
      (show Tendsto y (𝓝 0) (𝓝 μ) from hy0 ▸ hy.continuousAt).eventually hs
    have hzero : Q.mulVec (v - B.mulVec (L v)) = 0 := by
      ext j
      have h := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hterm j i).deriv
      change deriv (fun s => score d (fit (y s)) z (y s) j) 0 = _ at h
      have heq : (fun s => score d (fit (y s)) z (y s) j) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
        filter_upwards [hevent] with s hh
        rw [hh]
        rfl
      rw [heq.deriv_eq, deriv_const] at h
      exact h.symm
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← hIB, sub_eq_zero] at hzero
    rw [hzero, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul I hinv, Matrix.one_mulVec]
  exact hd.hasFDerivAt.isLittleO.congr_left fun y => by
    rw [hfit, hL]
    rfl

/-- **SUMA-corrected variance for the Poisson excess relative risk model.**
Let the follow-up times $t_i$ and the fitted hazards $h_i(z)$ at the Monte Carlo mean doses $z$
be positive, the count means $t_i h_i(x)$ be nonnegative at every dose vector $x(\omega)$, the
doses be measurable and square-integrable and satisfy the SUMA and Berkson relations under $P$,
and the fitted Fisher information $I$ be nonsingular, and let the map from doses to count laws
be measurable, with $\mu_i = t_i h_i(z)$, $Q$ the matrix of
log-rate derivatives and $G$ the dose sensitivity. Then:

* at every dose vector $v$ with $t_i h_i(v) \ge 0$ for all $i$, the independent Poisson counts
  have the product Poisson likelihood, which equals the piecewise-exponential survival
  likelihood up to the factor $\prod_i y_i! / t_i^{y_i}$;
* $I = Q \operatorname{diag}(\mu) Q^{\mathsf T}$ (the source's S1 File);
* under the count law averaged over the dose errors, the score has covariance
  $I + b_1^2 M \operatorname{Cov}(X_1 \mid Z_1) M^{\mathsf T}$ with $M = Q G$, and the first-order
  estimator $\theta + I^{-1} S$ has covariance
  $I^{-1} + b_1^2 I^{-1} M \operatorname{Cov}(X_1 \mid Z_1) M^{\mathsf T} I^{-1}$;
* any score-solving fit through the mean counts, differentiable there, differs from
  $\theta + I^{-1} S$ by $o(\lVert y - \mu \rVert)$;
* the derivative of $t_i h_i$ in the first dose $x_i$ at $z$ is $b_1 G_{ii}$, and $G$ is the
  source's background-only matrix $\operatorname{diag}(t_i r_i)$, with background rates
  $r_i = e^{a_0 + a_1 C_{1,i} + a_2 C_{2,i} + a_3 C_{3,i}}$, when every modifier exponent
  $a_4 A_{1,i} + a_5 A_{2,i}$ is zero.

The source prints $G$ without the factor $e^{a_4 A_{1,i} + a_5 A_{2,i}}$. Its
approximation $\hat\theta - \theta \approx I^{-1} S$ is read here as the first-order expansion
above; no exact covariance identity for the nonlinear fit is asserted.

Source: Z. Zhang et al., "Correction of confidence intervals in excess relative risk
models using Monte Carlo dosimetry systems with shared errors", PLoS ONE 12(4) (2017),
e0174641, Data and methods, Eq (1), the SUMA model and Eq (2), and S1 File,
https://doi.org/10.1371/journal.pone.0174641. -/
public theorem poisson_err_suma_corrected_variance {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ) (d : ERRDesign n)
    (θ : Fin 8 → ℝ) (z : Fin n → ℝ) (x : Ω → Fin n → ℝ)
    (sm sa : Ω → ℝ) (um ua : Fin n → Ω → ℝ)
    (ht : ∀ i, 0 < d.time i) (hz : ∀ i, 0 < hazard d θ z i)
    (hx : Measurable x) (hx₂ : ∀ i, MemLp (fun ω => x ω i) 2 P)
    (hmean : ∀ ω i, 0 ≤ countMean d θ (x ω) i)
    (hsuma : IsSUMA P x z sm sa um ua)
    (hI : (information d θ z).det ≠ 0)
    (hkernel : Measurable (fun ω => countLaw d θ (x ω))) :
    let μ := countMean d θ z
    let Q := logRateDerivatives d θ z
    let I := information d θ z
    let G := doseSensitivity d θ
    let M := Q * G
    let V := covMatrix P (fun i ω => x ω i)
    let N := mixtureLaw P d θ x
    (∀ (v : Fin n → ℝ), (∀ i, 0 ≤ countMean d θ v i) → ∀ y : Fin n → ℕ,
      (countLaw d θ v).real {y} = likelihood d θ v y ∧
      survivalLikelihood d θ v y =
        (∏ i, (y i).factorial / d.time i ^ y i) * likelihood d θ v y) ∧
    I = Q * Matrix.diagonal μ * Qᵀ ∧
    covMatrix N (fun j y => score d θ z (fun i => (y i : ℝ)) j) =
      I + (θ 4 ^ 2) • (M * V * Mᵀ) ∧
    covMatrix N (fun j y => linearizedEstimate d θ z (fun i => (y i : ℝ)) j) =
      I⁻¹ + (θ 4 ^ 2) • (I⁻¹ * M * V * Mᵀ * I⁻¹) ∧
    (∀ fit : (Fin n → ℝ) → (Fin 8 → ℝ), fit μ = θ →
      DifferentiableAt ℝ fit μ →
      (∀ᶠ y in 𝓝 μ, score d (fit y) z y = 0) →
      (fun y => fit y - θ - I⁻¹.mulVec (score d θ z y)) =o[𝓝 μ] (fun y => y - μ)) ∧
    (∀ i, deriv (fun u => countMean d θ (Function.update z i u) i) (z i) =
      θ 4 * G i i) ∧
    ((∀ i, θ 5 * d.modifier 0 i + θ 6 * d.modifier 1 i = 0) →
      G = Matrix.diagonal (fun i => d.time i * backgroundRate d θ i))
    := by
  intro μ Q I G M V N
  have hinfo : I = Q * Matrix.diagonal μ * Qᵀ := information_eq d θ z ht hz
  have hinv : IsUnit I.det := isUnit_iff_ne_zero.mpr hI
  let K : Kernel Ω (Fin n → ℕ) := ⟨_, hkernel⟩
  let : IsMarkovKernel K := ⟨fun ω => countLaw_probability d θ (x ω)⟩
  let : IsProbabilityMeasure N := (inferInstance : IsProbabilityMeasure (K ∘ₘ P))
  have hmom := mixture_moments P d θ z x hx hx₂ hmean hsuma.2.2.2.2.2.2.2 hkernel
  let Y (i : Fin n) (y : Fin n → ℕ) : ℝ := (y i : ℝ) - μ i
  have hY (i : Fin n) : MemLp (Y i) 2 N := (hmom.1 i).sub (memLp_const _)
  have hcovY : covMatrix N Y = Matrix.diagonal μ + θ 4 ^ 2 • (G * V * Gᵀ) := by
    rw [← hmom.2]
    ext i j
    change covariance (fun y => (y i : ℝ) - μ i) (fun y => (y j : ℝ) - μ j) N = _
    rw [covariance_sub_const_left ((hmom.1 i).integrable (by norm_num)),
      covariance_sub_const_right ((hmom.1 j).integrable (by norm_num))]
    rfl
  let S (j : Fin 8) (y : Fin n → ℕ) := score d θ z (fun i => (y i : ℝ)) j
  have hS (j : Fin 8) : MemLp (S j) 2 N := by
    change MemLp (fun y => ∑ i, Q j i * Y i y) 2 N
    exact memLp_finsetSum _ (f := fun i y => Q j i * Y i y)
      fun i _ => (hY i).const_mul (Q j i)
  have hcovS : covMatrix N S = I + θ 4 ^ 2 • (M * V * Mᵀ) := by
    change covMatrix N (fun j y => Q.mulVec (fun i => Y i y) j) = _
    rw [covMatrix_mulVec hY, hcovY, Matrix.mul_add, Matrix.add_mul, ← hinfo]
    simp only [M, Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  refine ⟨fun v hv y => ⟨likelihood_mass d θ v hv y, survival_eq d θ v ht y⟩,
    hinfo, hcovS, ?_, fit_expansion d θ z hz hinfo hinv, dose_derivative d θ z, ?_⟩
  · let T (j : Fin 8) (y : Fin n → ℕ) := I⁻¹.mulVec (fun i => S i y) j
    have hT (j : Fin 8) : MemLp (T j) 2 N := by
      change MemLp (fun y => ∑ i, I⁻¹ j i * S i y) 2 N
      exact memLp_finsetSum _ (f := fun i y => I⁻¹ j i * S i y)
        fun i _ => (hS i).const_mul (I⁻¹ j i)
    have hcov : covMatrix N (fun j y => linearizedEstimate d θ z (fun i => (y i : ℝ)) j) =
        covMatrix N T := by
      ext i j
      change covariance (fun y => θ i + T i y) (fun y => θ j + T j y) N = _
      rw [covariance_const_add_left ((hT i).integrable (by norm_num)),
        covariance_const_add_right ((hT j).integrable (by norm_num))]
      rfl
    have hsymm : Iᵀ = I := by
      rw [hinfo, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose, Matrix.mul_assoc]
    rw [hcov, covMatrix_mulVec hS I⁻¹, hcovS, transpose_nonsing_inv, hsymm,
      Matrix.mul_add, Matrix.add_mul, Matrix.nonsing_inv_mul I hinv, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
  · intro h
    simp only [G, doseSensitivity, effectModifier, h, Real.exp_zero, mul_one]

end WantedExt.Biology.PoissonExcessRelativeRiskWanted
