/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Topology.Order.IntermediateValue
import MathlibExt.LinearAlgebra.Matrix.SpectralRadiusVecMulVec

/-!
# Degree-based SIR model with distributed infectivity delay

The degree-based SIR model on an uncorrelated contact network with an infectivity kernel, its
basic reproduction number and its equilibria.

## Main results

* For every degree distribution, positive rates and nonnegative integrable kernel, the
  disease-free state is an equilibrium, and the basic reproduction number is the spectral radius
  of the next-generation matrix at the disease-free state.
* If the basic reproduction number is at most $1$, the disease-free state is the only
  equilibrium with nonnegative infected fractions; if it exceeds $1$, there is exactly one other
  such equilibrium, whose infected fractions are all positive.
* At that endemic equilibrium the infected fraction increases strictly with the degree.
-/

public section

open Matrix Set Filter Topology MeasureTheory

namespace Domains.Biology.Epidemiology.DegreeSIRDistributedDelay

open MathlibExt.Biology.Epidemiology

-- `Domains.Biology.Epidemiology.HeterogeneousSISMedia` has degree-based parameters, but they
-- bundle media coverage and carry no ranges, so they are not reused. Main's linear
-- distributed-delay results (`MathlibExt.Analysis.ODE.DistributedDelayLinear`) concern kernels on
-- a bounded interval and are not needed for the equilibria. The reproduction number is main's
-- next-generation value `MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0`.

/-- **Parameters of the degree-based SIR model with distributed infectivity delay.** On an
uncorrelated contact network whose nodes have the degrees $1, \dots, n$, the parameters are the
degree distribution $P(k) \ge 0$ with $\sum_k P(k) = 1$, the transmission rate $\beta > 0$, the
birth and death rate $\mu > 0$, the removal rate $\gamma > 0$, and the infectivity kernel $f \ge 0$
on $[0, \infty)$ with $\int_0^\infty f < \infty$.

Indexing the degree classes by $0, \dots, n - 1$, with class $i$ of degree $i + 1$, and building the
ranges of the parameters into the type are introduced here.

Source: as defined on the repository page
[Threshold of the degree-based SIR model with distributed infectivity delay](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/mean-field-and-pair-approximations/degree-based-sir-model-with-distributed-delay/threshold-of-the-degree-based-sir-model-with-distributed-infectivity-delay.md),
which credits [C. Huang, J. Cao, F. Wen and X. Yang, *Stability Analysis of SIR Model with
Distributed Delay on Complex Networks* (model (3), Eq. (6), Theorems 1–2, Remark
5)][huang2016stability] (not read; unverified). -/
structure Parameters (n : ℕ) where
  /-- The degree distribution: the fraction of nodes in each degree class. -/
  P : Fin n → ℝ
  /-- The degree distribution is nonnegative. -/
  P_nonneg : ∀ k, 0 ≤ P k
  /-- The degree distribution sums to $1$. -/
  sum_P : ∑ k, P k = 1
  /-- The transmission rate $\beta$. -/
  β : ℝ
  /-- The birth and death rate $\mu$. -/
  μ : ℝ
  /-- The removal rate $\gamma$. -/
  γ : ℝ
  /-- The transmission rate is positive. -/
  β_pos : 0 < β
  /-- The birth and death rate is positive. -/
  μ_pos : 0 < μ
  /-- The removal rate is positive. -/
  γ_pos : 0 < γ
  /-- The infectivity kernel $f$. -/
  f : ℝ → ℝ
  /-- The kernel is nonnegative on $[0, \infty)$. -/
  f_nonneg : ∀ τ, 0 ≤ τ → 0 ≤ f τ
  /-- The kernel is integrable on $[0, \infty)$. -/
  integrableOn_f : IntegrableOn f (Ici 0)

variable {n : ℕ}

-- The degree `i + 1` of the class `i`.
@[nolint docBlame]
def degree (k : Fin n) : ℝ := (k : ℕ) + 1

-- The disease-free state `E₀`: `S_k = 1` and `I_k = 0` in every class.
@[nolint docBlame]
def diseaseFreeState : (Fin n → ℝ) × (Fin n → ℝ) := (fun _ => 1, fun _ => 0)

theorem degree_def (k : Fin n) : degree k = (k : ℕ) + 1 := by
  rw [degree]

theorem diseaseFreeState_def :
    (diseaseFreeState : (Fin n → ℝ) × (Fin n → ℝ)) = (fun _ => 1, fun _ => 0) := by
  rw [diseaseFreeState]

theorem one_le_degree (k : Fin n) : 1 ≤ degree k := by
  rw [degree_def]
  have : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
  linarith

theorem degree_strictMono : StrictMono (degree : Fin n → ℝ) := fun j k hjk => by
  rw [degree_def, degree_def]
  have : ((j : ℕ) : ℝ) < (k : ℕ) := Nat.cast_lt.2 hjk
  linarith

namespace Parameters

variable (p : Parameters n)

-- The mean degree `⟨k⟩ = ∑ₖ k P(k)`.
@[nolint docBlame]
def meanDegree : ℝ := ∑ k, degree k * p.P k

-- The second moment `⟨k²⟩ = ∑ₖ k² P(k)` of the degree distribution.
@[nolint docBlame]
def secondMoment : ℝ := ∑ k, degree k ^ 2 * p.P k

-- The weight `a_k = k P(k) / ⟨k⟩` of the class `k`: the probability that a random edge points to
-- a node of that class.
@[nolint docBlame]
noncomputable def edgeWeight (k : Fin n) : ℝ := degree k * p.P k / p.meanDegree

-- The probability `θ = ∑ₖ a_k I_k` that a random edge points to an infected node.
@[nolint docBlame]
noncomputable def theta (I : Fin n → ℝ) : ℝ := ∑ k, p.edgeWeight k * I k

-- The weight `f̂ = ∫₀^∞ f(τ) e^{-(μ+γ)τ} dτ` of the kernel.
@[nolint docBlame]
noncomputable def kernelWeight : ℝ := ∫ τ in Ici 0, p.f τ * Real.exp (-((p.μ + p.γ) * τ))

-- The delay integral `∫₀^∞ f(τ) e^{-(μ+γ)τ} θ(t - τ) dτ` along a path `x = (S, I)`.
@[nolint docBlame]
noncomputable def delayIntegral (x : ℝ → (Fin n → ℝ) × (Fin n → ℝ)) (t : ℝ) : ℝ :=
  ∫ τ in Ici 0, p.f τ * Real.exp (-((p.μ + p.γ) * τ)) * p.theta (x (t - τ)).2

/-- **Solutions of the degree-based SIR model with distributed infectivity delay.** For parameters
as in the model (a degree distribution $P$ on the degrees $1, \dots, n$, rates
$\beta, \mu, \gamma > 0$ and a kernel $f \ge 0$ integrable on $[0, \infty)$), let
$\langle k \rangle = \sum_k k P(k)$, $a_k = k P(k) / \langle k \rangle$ and
$\theta = \sum_k a_k I_k$. A path $t \mapsto (S(t), I(t))$ of the susceptible and infected fractions
of the degree classes is a solution if, for every $t \ge 0$, the function
$\tau \mapsto f(\tau) e^{-(\mu + \gamma) \tau} \theta(t - \tau)$ is integrable on $[0, \infty)$ and,
for every degree $k$, at $t$

$$\dot S_k = \mu - \mu S_k - \beta k S_k \int_0^\infty f(\tau) e^{-(\mu+\gamma)\tau}\,
\theta(t-\tau)\, d\tau, \qquad \dot I_k = \beta k S_k \int_0^\infty f(\tau)
e^{-(\mu+\gamma)\tau}\, \theta(t-\tau)\, d\tau - (\mu + \gamma) I_k.$$

The values of the path at negative times are its history. The removed fractions
$R_k = 1 - S_k - I_k$ do not enter the equations.

Requiring the derivatives at every $t \ge 0$, two-sided at $t = 0$, and the integrability of the
delay integrand are introduced here.

Source: as defined on the repository page
[Threshold of the degree-based SIR model with distributed infectivity delay](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/mean-field-and-pair-approximations/degree-based-sir-model-with-distributed-delay/threshold-of-the-degree-based-sir-model-with-distributed-infectivity-delay.md),
which credits [C. Huang, J. Cao, F. Wen and X. Yang, *Stability Analysis of SIR Model with
Distributed Delay on Complex Networks* (model (3), Eq. (6), Theorems 1–2, Remark
5)][huang2016stability] (not read; unverified). -/
def IsSolution (x : ℝ → (Fin n → ℝ) × (Fin n → ℝ)) : Prop :=
  ∀ t, 0 ≤ t →
    IntegrableOn (fun τ => p.f τ * Real.exp (-((p.μ + p.γ) * τ)) * p.theta (x (t - τ)).2)
      (Ici 0) ∧
    ∀ k, HasDerivAt (fun s => (x s).1 k)
        (p.μ - p.μ * (x t).1 k - p.β * degree k * (x t).1 k * p.delayIntegral x t) t ∧
      HasDerivAt (fun s => (x s).2 k)
        (p.β * degree k * (x t).1 k * p.delayIntegral x t - (p.μ + p.γ) * (x t).2 k) t

/-- **Basic reproduction number of the degree-based SIR model with distributed infectivity delay.**
For parameters as in the model (a degree distribution $P$ on the degrees $1, \dots, n$, rates
$\beta, \mu, \gamma > 0$ and a kernel $f \ge 0$ integrable on $[0, \infty)$), let
$\langle k \rangle = \sum_k k P(k)$ and $\langle k^2 \rangle = \sum_k k^2 P(k)$ be the mean degree
and the second moment, and let $\hat f = \int_0^\infty f(\tau) e^{-(\mu+\gamma)\tau}\, d\tau$. The
basic reproduction number is

$$\mathcal R_0 = \frac{\beta \hat f}{\mu + \gamma} \frac{\langle k^2 \rangle}{\langle k \rangle}.$$

Source: as defined on the repository page
[Threshold of the degree-based SIR model with distributed infectivity delay](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/mean-field-and-pair-approximations/degree-based-sir-model-with-distributed-delay/threshold-of-the-degree-based-sir-model-with-distributed-infectivity-delay.md),
which credits [C. Huang, J. Cao, F. Wen and X. Yang, *Stability Analysis of SIR Model with
Distributed Delay on Complex Networks* (model (3), Eq. (6), Theorems 1–2, Remark
5)][huang2016stability] (not read; unverified). -/
noncomputable def reproductionNumber : ℝ :=
  p.β * p.kernelWeight / (p.μ + p.γ) * (p.secondMoment / p.meanDegree)

-- The right-hand side `(μ - μ S_k - β k S_k f̂ θ, β k S_k f̂ θ - (μ + γ) I_k)` of the model along a
-- constant history, where the delay integral is `f̂ θ`.
@[nolint docBlame]
noncomputable def equilibriumField (x : (Fin n → ℝ) × (Fin n → ℝ)) :
    (Fin n → ℝ) × (Fin n → ℝ) :=
  (fun k => p.μ - p.μ * x.1 k - p.β * degree k * x.1 k * (p.kernelWeight * p.theta x.2),
    fun k => p.β * degree k * x.1 k * (p.kernelWeight * p.theta x.2) - (p.μ + p.γ) * x.2 k)

-- The map `g(x) = μ / (μ + γ) ∑ₖ a_k β k f̂ x / (β k f̂ x + μ)` whose positive fixed points give
-- the endemic equilibria.
@[nolint docBlame]
noncomputable def fixedPointMap (x : ℝ) : ℝ :=
  p.μ / (p.μ + p.γ) * ∑ k, p.edgeWeight k *
    (p.β * degree k * p.kernelWeight * x / (p.β * degree k * p.kernelWeight * x + p.μ))

-- The state with `S_k = μ / (β k f̂ θ + μ)` and `I_k = μ β k f̂ θ / ((μ + γ) (β k f̂ θ + μ))`.
@[nolint docBlame]
noncomputable def endemicState (θ : ℝ) : (Fin n → ℝ) × (Fin n → ℝ) :=
  (fun k => p.μ / (p.β * degree k * p.kernelWeight * θ + p.μ),
    fun k => p.μ * (p.β * degree k * p.kernelWeight * θ) /
      ((p.μ + p.γ) * (p.β * degree k * p.kernelWeight * θ + p.μ)))

-- The new-infection matrix `F = (β f̂ k a_j)_{k j}` at the disease-free state.
@[nolint docBlame]
noncomputable def newInfectionMatrix : Matrix (Fin n) (Fin n) ℝ :=
  fun k j => p.β * p.kernelWeight * degree k * p.edgeWeight j

theorem meanDegree_def : p.meanDegree = ∑ k, degree k * p.P k := by
  rw [meanDegree]

theorem secondMoment_def : p.secondMoment = ∑ k, degree k ^ 2 * p.P k := by
  rw [secondMoment]

theorem edgeWeight_def (k : Fin n) : p.edgeWeight k = degree k * p.P k / p.meanDegree := by
  rw [edgeWeight]

theorem theta_def (I : Fin n → ℝ) : p.theta I = ∑ k, p.edgeWeight k * I k := by
  rw [theta]

theorem kernelWeight_def :
    p.kernelWeight = ∫ τ in Ici 0, p.f τ * Real.exp (-((p.μ + p.γ) * τ)) := by
  rw [kernelWeight]

theorem delayIntegral_def (x : ℝ → (Fin n → ℝ) × (Fin n → ℝ)) (t : ℝ) :
    p.delayIntegral x t =
      ∫ τ in Ici 0, p.f τ * Real.exp (-((p.μ + p.γ) * τ)) * p.theta (x (t - τ)).2 := by
  rw [delayIntegral]

theorem isSolution_def (x : ℝ → (Fin n → ℝ) × (Fin n → ℝ)) :
    p.IsSolution x ↔ ∀ t, 0 ≤ t →
      IntegrableOn (fun τ => p.f τ * Real.exp (-((p.μ + p.γ) * τ)) * p.theta (x (t - τ)).2)
        (Ici 0) ∧
      ∀ k, HasDerivAt (fun s => (x s).1 k)
          (p.μ - p.μ * (x t).1 k - p.β * degree k * (x t).1 k * p.delayIntegral x t) t ∧
        HasDerivAt (fun s => (x s).2 k)
          (p.β * degree k * (x t).1 k * p.delayIntegral x t - (p.μ + p.γ) * (x t).2 k) t := by
  rw [IsSolution]

theorem reproductionNumber_def :
    p.reproductionNumber = p.β * p.kernelWeight / (p.μ + p.γ) * (p.secondMoment / p.meanDegree) :=
  by rw [reproductionNumber]

theorem equilibriumField_def (x : (Fin n → ℝ) × (Fin n → ℝ)) :
    p.equilibriumField x =
      (fun k => p.μ - p.μ * x.1 k - p.β * degree k * x.1 k * (p.kernelWeight * p.theta x.2),
        fun k => p.β * degree k * x.1 k * (p.kernelWeight * p.theta x.2) - (p.μ + p.γ) * x.2 k) :=
  by rw [equilibriumField]

theorem fixedPointMap_def (x : ℝ) :
    p.fixedPointMap x = p.μ / (p.μ + p.γ) * ∑ k, p.edgeWeight k *
      (p.β * degree k * p.kernelWeight * x / (p.β * degree k * p.kernelWeight * x + p.μ)) := by
  rw [fixedPointMap]

theorem endemicState_def (θ : ℝ) :
    p.endemicState θ =
      (fun k => p.μ / (p.β * degree k * p.kernelWeight * θ + p.μ),
        fun k => p.μ * (p.β * degree k * p.kernelWeight * θ) /
          ((p.μ + p.γ) * (p.β * degree k * p.kernelWeight * θ + p.μ))) := by
  rw [endemicState]

theorem newInfectionMatrix_def :
    p.newInfectionMatrix = fun k j => p.β * p.kernelWeight * degree k * p.edgeWeight j := by
  funext k j
  rw [newInfectionMatrix]

/-! ### The degree distribution and the kernel -/

theorem meanDegree_pos : 0 < p.meanDegree := by
  have h : 1 ≤ p.meanDegree := by
    rw [meanDegree_def, ← p.sum_P]
    exact Finset.sum_le_sum fun k _ => le_mul_of_one_le_left (p.P_nonneg k) (one_le_degree k)
  linarith

theorem edgeWeight_nonneg (k : Fin n) : 0 ≤ p.edgeWeight k := by
  rw [edgeWeight_def]
  exact div_nonneg (mul_nonneg (zero_le_one.trans (one_le_degree k)) (p.P_nonneg k))
    p.meanDegree_pos.le

theorem sum_edgeWeight : ∑ k, p.edgeWeight k = 1 := by
  simp only [edgeWeight_def, ← Finset.sum_div, ← meanDegree_def]
  exact div_self p.meanDegree_pos.ne'

theorem sum_edgeWeight_mul_degree :
    ∑ k, p.edgeWeight k * degree k = p.secondMoment / p.meanDegree := by
  rw [secondMoment_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [edgeWeight_def]
  ring

theorem exists_edgeWeight_pos : ∃ k, 0 < p.edgeWeight k := by
  by_contra! h
  have h1 := p.sum_edgeWeight
  have h2 : ∑ k, p.edgeWeight k ≤ 0 := Finset.sum_nonpos fun k _ => h k
  linarith

theorem integrableOn_kernel :
    IntegrableOn (fun τ => p.f τ * Real.exp (-((p.μ + p.γ) * τ))) (Ici 0) := by
  refine Integrable.mul_bdd (c := 1) p.integrableOn_f
    (by fun_prop : Continuous fun τ : ℝ => Real.exp (-((p.μ + p.γ) * τ))).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ici).2 (Eventually.of_forall fun τ hτ => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
  exact mul_nonneg (by linarith [p.μ_pos, p.γ_pos]) hτ

theorem kernelWeight_nonneg : 0 ≤ p.kernelWeight := by
  rw [kernelWeight_def]
  exact setIntegral_nonneg measurableSet_Ici fun τ hτ =>
    mul_nonneg (p.f_nonneg τ hτ) (Real.exp_pos _).le

theorem reproductionNumber_nonneg : 0 ≤ p.reproductionNumber := by
  have hf := p.kernelWeight_nonneg
  have hβ := p.β_pos
  have hμ := p.μ_pos
  have hγ := p.γ_pos
  have hm := p.meanDegree_pos
  have hs : 0 ≤ p.secondMoment := by
    rw [secondMoment_def]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (p.P_nonneg k)
  rw [reproductionNumber_def]
  positivity

/-! ### Equilibria are the constant solutions -/

theorem delayIntegral_const (x : (Fin n → ℝ) × (Fin n → ℝ)) (t : ℝ) :
    p.delayIntegral (fun _ => x) t = p.kernelWeight * p.theta x.2 := by
  rw [delayIntegral_def, kernelWeight_def, integral_mul_const]

theorem isSolution_const_iff (x : (Fin n → ℝ) × (Fin n → ℝ)) :
    p.IsSolution (fun _ => x) ↔ p.equilibriumField x = 0 := by
  simp only [isSolution_def, delayIntegral_const]
  constructor
  · intro h
    obtain ⟨-, hd⟩ := h 0 le_rfl
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
    · simp only [equilibriumField_def, Prod.fst_zero, Pi.zero_apply]
      exact (hd k).1.unique (hasDerivAt_const 0 _)
    · simp only [equilibriumField_def, Prod.snd_zero, Pi.zero_apply]
      exact (hd k).2.unique (hasDerivAt_const 0 _)
  · intro h t _
    refine ⟨p.integrableOn_kernel.mul_const _, fun k => ⟨?_, ?_⟩⟩
    · have hk := congrFun (congrArg Prod.fst h) k
      simp only [equilibriumField_def, Prod.fst_zero, Pi.zero_apply] at hk
      rw [hk]
      exact hasDerivAt_const t _
    · have hk := congrFun (congrArg Prod.snd h) k
      simp only [equilibriumField_def, Prod.snd_zero, Pi.zero_apply] at hk
      rw [hk]
      exact hasDerivAt_const t _

/-! ### The equilibrium equations -/

theorem theta_nonneg {I : Fin n → ℝ} (hI : ∀ k, 0 ≤ I k) : 0 ≤ p.theta I := by
  rw [theta_def]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (p.edgeWeight_nonneg k) (hI k)

theorem denom_pos {θ : ℝ} (hθ : 0 ≤ θ) (k : Fin n) :
    0 < p.β * degree k * p.kernelWeight * θ + p.μ := by
  have hc : 0 ≤ p.β * degree k * p.kernelWeight :=
    mul_nonneg (mul_nonneg p.β_pos.le (zero_le_one.trans (one_le_degree k))) p.kernelWeight_nonneg
  have := mul_nonneg hc hθ
  linarith [p.μ_pos]

theorem theta_endemicState {θ : ℝ} (hθ : 0 ≤ θ) :
    p.theta (p.endemicState θ).2 = p.fixedPointMap θ := by
  rw [theta_def, fixedPointMap_def, endemicState_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 := (p.denom_pos hθ k).ne'
  have h2 : p.μ + p.γ ≠ 0 := by linarith [p.μ_pos, p.γ_pos]
  field_simp

theorem endemicState_zero : p.endemicState 0 = diseaseFreeState := by
  have hμ := p.μ_pos.ne'
  rw [endemicState_def, diseaseFreeState_def]
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · simp [hμ]
  · simp

theorem equilibriumField_endemicState {θ : ℝ} (hθ : 0 ≤ θ) (hfix : p.fixedPointMap θ = θ) :
    p.equilibriumField (p.endemicState θ) = 0 := by
  rw [equilibriumField_def, theta_endemicState p hθ, hfix]
  have h2 : p.μ + p.γ ≠ 0 := by linarith [p.μ_pos, p.γ_pos]
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · have h1 := (p.denom_pos hθ k).ne'
    simp only [endemicState_def, Prod.fst_zero, Pi.zero_apply]
    field_simp
    ring
  · have h1 := (p.denom_pos hθ k).ne'
    simp only [endemicState_def, Prod.snd_zero, Pi.zero_apply]
    field_simp
    ring

theorem eq_endemicState_of_equilibriumField {x : (Fin n → ℝ) × (Fin n → ℝ)}
    (hx : p.equilibriumField x = 0) (hI : ∀ k, 0 ≤ x.2 k) :
    x = p.endemicState (p.theta x.2) := by
  set θ := p.theta x.2 with hθdef
  have hθ : 0 ≤ θ := p.theta_nonneg hI
  have h1 : ∀ k, p.μ - p.μ * x.1 k - p.β * degree k * x.1 k * (p.kernelWeight * θ) = 0 :=
    fun k => by
      have hk := congrFun (congrArg Prod.fst hx) k
      simpa only [equilibriumField_def, Prod.fst_zero, Pi.zero_apply] using hk
  have h2 : ∀ k, p.β * degree k * x.1 k * (p.kernelWeight * θ) - (p.μ + p.γ) * x.2 k = 0 :=
    fun k => by
      have hk := congrFun (congrArg Prod.snd hx) k
      simpa only [equilibriumField_def, Prod.snd_zero, Pi.zero_apply] using hk
  have hS : ∀ k, x.1 k * (p.β * degree k * p.kernelWeight * θ + p.μ) = p.μ := fun k => by
    linear_combination -(h1 k)
  have h3 : p.μ + p.γ ≠ 0 := by linarith [p.μ_pos, p.γ_pos]
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · rw [endemicState_def, eq_div_iff (p.denom_pos hθ k).ne']
    exact hS k
  · rw [endemicState_def, eq_div_iff (mul_ne_zero h3 (p.denom_pos hθ k).ne')]
    linear_combination (-(p.β * degree k * p.kernelWeight * θ + p.μ)) * h2 k +
      (p.β * degree k * p.kernelWeight * θ) * hS k

theorem fixedPointMap_theta_of_equilibriumField {x : (Fin n → ℝ) × (Fin n → ℝ)}
    (hx : p.equilibriumField x = 0) (hI : ∀ k, 0 ≤ x.2 k) :
    p.fixedPointMap (p.theta x.2) = p.theta x.2 := by
  have h := congrArg (fun y => p.theta y.2) (p.eq_endemicState_of_equilibriumField hx hI)
  rw [theta_endemicState p (p.theta_nonneg hI)] at h
  exact h.symm

/-! ### The positive fixed point -/

-- The ratio `g(x) / x = μ / (μ + γ) ∑ₖ a_k β k f̂ / (β k f̂ x + μ)`.
private noncomputable def ratioMap (p : Parameters n) (x : ℝ) : ℝ :=
  p.μ / (p.μ + p.γ) * ∑ k, p.edgeWeight k *
    (p.β * degree k * p.kernelWeight / (p.β * degree k * p.kernelWeight * x + p.μ))

private theorem fixedPointMap_eq_mul_ratioMap (x : ℝ) :
    p.fixedPointMap x = x * p.ratioMap x := by
  rw [fixedPointMap_def, ratioMap, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem ratioMap_zero : p.ratioMap 0 = p.reproductionNumber := by
  have hμ := p.μ_pos.ne'
  have hμγ : p.μ + p.γ ≠ 0 := by linarith [p.μ_pos, p.γ_pos]
  rw [ratioMap, reproductionNumber_def, ← p.sum_edgeWeight_mul_degree]
  simp only [mul_zero, zero_add]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp

private theorem continuousOn_ratioMap : ContinuousOn p.ratioMap (Ici 0) := by
  have h : ∀ k, ContinuousOn (fun x : ℝ => p.β * degree k * p.kernelWeight /
      (p.β * degree k * p.kernelWeight * x + p.μ)) (Ici 0) := fun k =>
    continuousOn_const.div ((continuousOn_const.mul continuousOn_id).add continuousOn_const)
      fun x hx => (p.denom_pos hx k).ne'
  exact continuousOn_const.mul (continuousOn_finsetSum _ fun k _ => continuousOn_const.mul (h k))

private theorem ratioMap_strictAntiOn (hf : 0 < p.kernelWeight) :
    StrictAntiOn p.ratioMap (Ici 0) := by
  intro x hx y hy hxy
  obtain ⟨j, hj⟩ := p.exists_edgeWeight_pos
  have hc : ∀ k : Fin n, 0 < p.β * degree k * p.kernelWeight := fun k =>
    mul_pos (mul_pos p.β_pos (zero_lt_one.trans_le (one_le_degree k))) hf
  have hterm : ∀ k : Fin n, p.β * degree k * p.kernelWeight /
      (p.β * degree k * p.kernelWeight * y + p.μ) <
      p.β * degree k * p.kernelWeight / (p.β * degree k * p.kernelWeight * x + p.μ) := fun k =>
    div_lt_div_of_pos_left (hc k) (p.denom_pos hx k)
      (by nlinarith [hc k, mul_lt_mul_of_pos_left hxy (hc k)])
  have hsum : ∑ k, p.edgeWeight k * (p.β * degree k * p.kernelWeight /
      (p.β * degree k * p.kernelWeight * y + p.μ)) <
      ∑ k, p.edgeWeight k * (p.β * degree k * p.kernelWeight /
        (p.β * degree k * p.kernelWeight * x + p.μ)) :=
    Finset.sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (hterm k).le (p.edgeWeight_nonneg k))
      ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left (hterm j) hj⟩
  have hq : 0 < p.μ / (p.μ + p.γ) := div_pos p.μ_pos (by linarith [p.μ_pos, p.γ_pos])
  rw [ratioMap, ratioMap]
  exact mul_lt_mul_of_pos_left hsum hq

private theorem ratioMap_one_lt : p.ratioMap 1 < 1 := by
  have hle : ∑ k, p.edgeWeight k * (p.β * degree k * p.kernelWeight /
      (p.β * degree k * p.kernelWeight * 1 + p.μ)) ≤ 1 := by
    calc ∑ k, p.edgeWeight k * (p.β * degree k * p.kernelWeight /
          (p.β * degree k * p.kernelWeight * 1 + p.μ))
        ≤ ∑ k, p.edgeWeight k := Finset.sum_le_sum fun k _ =>
          mul_le_of_le_one_right (p.edgeWeight_nonneg k)
            (div_le_one_of_le₀ (by linarith [p.μ_pos]) (p.denom_pos zero_le_one k).le)
      _ = 1 := p.sum_edgeWeight
  have hq : p.μ / (p.μ + p.γ) < 1 := (div_lt_one (by linarith [p.μ_pos, p.γ_pos])).2
    (by linarith [p.γ_pos])
  have hq0 : 0 ≤ p.μ / (p.μ + p.γ) := div_nonneg p.μ_pos.le (by linarith [p.μ_pos, p.γ_pos])
  calc p.ratioMap 1 ≤ p.μ / (p.μ + p.γ) * 1 := mul_le_mul_of_nonneg_left hle hq0
    _ < 1 := by rw [mul_one]; exact hq

theorem kernelWeight_pos_of_one_lt (h : 1 < p.reproductionNumber) : 0 < p.kernelWeight := by
  rcases p.kernelWeight_nonneg.eq_or_lt with h0 | h0
  · rw [reproductionNumber_def, ← h0] at h
    simp at h
    linarith
  · exact h0

theorem kernelWeight_pos_of_fixedPoint {θ : ℝ} (hθ : 0 < θ) (hfix : p.fixedPointMap θ = θ) :
    0 < p.kernelWeight := by
  rcases p.kernelWeight_nonneg.eq_or_lt with h0 | h0
  · rw [fixedPointMap_def, ← h0] at hfix
    simp only [mul_zero, zero_mul, zero_div, Finset.sum_const_zero] at hfix
    linarith
  · exact h0

theorem existsUnique_fixedPoint (h : 1 < p.reproductionNumber) :
    ∃! θ, 0 < θ ∧ p.fixedPointMap θ = θ := by
  have hanti := p.ratioMap_strictAntiOn (p.kernelWeight_pos_of_one_lt h)
  obtain ⟨θ, hθmem, hθ⟩ : ∃ θ ∈ Icc (0 : ℝ) 1, p.ratioMap θ = 1 :=
    intermediate_value_Icc' zero_le_one (p.continuousOn_ratioMap.mono Icc_subset_Ici_self)
      ⟨p.ratioMap_one_lt.le, by rw [p.ratioMap_zero]; exact h.le⟩
  have hθ0 : 0 < θ := by
    rcases hθmem.1.eq_or_lt with h0 | h0
    · rw [← h0, p.ratioMap_zero] at hθ
      linarith
    · exact h0
  refine ⟨θ, ⟨hθ0, by rw [p.fixedPointMap_eq_mul_ratioMap, hθ, mul_one]⟩, ?_⟩
  rintro θ' ⟨hθ'0, hθ'⟩
  rw [p.fixedPointMap_eq_mul_ratioMap, mul_eq_left₀ hθ'0.ne'] at hθ'
  exact hanti.injOn (mem_Ici.2 hθ'0.le) (mem_Ici.2 hθ0.le) (hθ'.trans hθ.symm)

theorem fixedPointMap_ne_of_le_one (h : p.reproductionNumber ≤ 1) {θ : ℝ} (hθ : 0 < θ) :
    p.fixedPointMap θ ≠ θ := by
  intro hfix
  have hf := p.kernelWeight_pos_of_fixedPoint hθ hfix
  rw [p.fixedPointMap_eq_mul_ratioMap, mul_eq_left₀ hθ.ne'] at hfix
  have hlt := p.ratioMap_strictAntiOn hf (mem_Ici.2 le_rfl) (mem_Ici.2 hθ.le) hθ
  rw [p.ratioMap_zero, hfix] at hlt
  linarith

theorem hasDerivAt_fixedPointMap_zero : HasDerivAt p.fixedPointMap p.reproductionNumber 0 := by
  have hμ := p.μ_pos.ne'
  have hterm : ∀ k : Fin n, HasDerivAt (fun x => p.β * degree k * p.kernelWeight * x /
      (p.β * degree k * p.kernelWeight * x + p.μ)) (p.β * degree k * p.kernelWeight / p.μ) 0 := by
    intro k
    have h1 : HasDerivAt (fun x => p.β * degree k * p.kernelWeight * x)
        (p.β * degree k * p.kernelWeight) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (p.β * degree k * p.kernelWeight)
    have h2 := h1.div (h1.add_const p.μ) (by simp [hμ])
    convert h2 using 1
    simp only [mul_zero, zero_add, zero_mul, sub_zero]
    field_simp
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    (hterm k).const_mul (p.edgeWeight k)
  convert hsum.const_mul (p.μ / (p.μ + p.γ)) using 1
  · funext x
    rw [fixedPointMap_def]
  · have hμγ : p.μ + p.γ ≠ 0 := by linarith [p.μ_pos, p.γ_pos]
    rw [reproductionNumber_def, ← p.sum_edgeWeight_mul_degree, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp

/-! ### The equilibria -/

/-- **Equilibria of the degree-based SIR model with distributed infectivity delay.** For parameters
as in the model (a degree distribution $P$ on the degrees $1, \dots, n$, rates
$\beta, \mu, \gamma > 0$ and a kernel $f \ge 0$ integrable on $[0, \infty)$), let
$\langle k \rangle = \sum_k k P(k)$ and $\langle k^2 \rangle = \sum_k k^2 P(k)$,
$a_k = k P(k) / \langle k \rangle$, $\hat f = \int_0^\infty f(\tau) e^{-(\mu+\gamma)\tau}\, d\tau$,
$\mathcal R_0 = \beta \hat f \langle k^2 \rangle / ((\mu + \gamma) \langle k \rangle)$ and

$$g(x) = \frac{\mu}{\mu + \gamma} \sum_k a_k \frac{\beta k \hat f x}{\beta k \hat f x + \mu}.$$

An equilibrium is a constant solution $(S_k, I_k)_k$ of the model. The disease-free state $E_0$,
with $S_k = 1$ and $I_k = 0$, is an equilibrium. If $\mathcal R_0 \le 1$, then $E_0$ is the only
equilibrium with nonnegative infected fractions. If $\mathcal R_0 > 1$, then $g$ has a unique
positive fixed point $\theta^*$, and the only equilibrium with nonnegative infected fractions other
than $E_0$ is the endemic equilibrium $E_+$ with

$$S_k^* = \frac{\mu}{\beta k \hat f \theta^* + \mu}, \qquad
I_k^* = \frac{\mu \beta k \hat f \theta^*}{(\mu + \gamma)(\beta k \hat f \theta^* + \mu)}.$$

All infected fractions $I_k^*$ of $E_+$ are positive.

Taking the endemic equilibria among the equilibria with nonnegative infected fractions is introduced
here.

Source: as stated on the repository page
[Threshold of the degree-based SIR model with distributed infectivity delay](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/mean-field-and-pair-approximations/degree-based-sir-model-with-distributed-delay/threshold-of-the-degree-based-sir-model-with-distributed-infectivity-delay.md),
which credits [C. Huang, J. Cao, F. Wen and X. Yang, *Stability Analysis of SIR Model with
Distributed Delay on Complex Networks* (model (3), Eq. (6), Theorems 1–2, Remark
5)][huang2016stability] (not read; unverified). -/
theorem equilibria :
    p.IsSolution (fun _ => diseaseFreeState) ∧
    (p.reproductionNumber ≤ 1 → ∀ x, p.IsSolution (fun _ => x) → (∀ k, 0 ≤ x.2 k) →
      x = diseaseFreeState) ∧
    (1 < p.reproductionNumber → ∃ θ, (0 < θ ∧ p.fixedPointMap θ = θ) ∧
      (∀ θ', 0 < θ' → p.fixedPointMap θ' = θ' → θ' = θ) ∧
      (∀ k, 0 < (p.endemicState θ).2 k) ∧
      ∀ x, (p.IsSolution (fun _ => x) ∧ (∀ k, 0 ≤ x.2 k) ∧ x ≠ diseaseFreeState) ↔
        x = p.endemicState θ) := by
  refine ⟨?_, fun hR x hx hI => ?_, fun hR => ?_⟩
  · rw [isSolution_const_iff, ← p.endemicState_zero]
    exact p.equilibriumField_endemicState le_rfl (by
      rw [fixedPointMap_def]
      simp)
  · have hf := (p.isSolution_const_iff x).1 hx
    have heq := p.eq_endemicState_of_equilibriumField hf hI
    rcases (p.theta_nonneg hI).eq_or_lt with h0 | h0
    · rw [heq, ← h0, p.endemicState_zero]
    · exact absurd (p.fixedPointMap_theta_of_equilibriumField hf hI)
        (p.fixedPointMap_ne_of_le_one hR h0)
  · obtain ⟨θ, ⟨hθ0, hfix⟩, huniq⟩ := p.existsUnique_fixedPoint hR
    have hkw := p.kernelWeight_pos_of_fixedPoint hθ0 hfix
    have hpos : ∀ k, 0 < (p.endemicState θ).2 k := fun k => by
      have hc : 0 < p.β * degree k * p.kernelWeight * θ :=
        mul_pos (mul_pos (mul_pos p.β_pos (zero_lt_one.trans_le (one_le_degree k))) hkw) hθ0
      have := p.denom_pos hθ0.le k
      have := p.μ_pos
      have := p.γ_pos
      rw [endemicState_def]
      positivity
    refine ⟨θ, ⟨hθ0, hfix⟩, fun θ' h1 h2 => huniq θ' ⟨h1, h2⟩, hpos, fun x => ⟨?_, ?_⟩⟩
    · rintro ⟨hx, hI, hne⟩
      have hf := (p.isSolution_const_iff x).1 hx
      have heq := p.eq_endemicState_of_equilibriumField hf hI
      rcases (p.theta_nonneg hI).eq_or_lt with h0 | h0
      · rw [← h0, p.endemicState_zero] at heq
        exact absurd heq hne
      · rw [heq, huniq _ ⟨h0, p.fixedPointMap_theta_of_equilibriumField hf hI⟩]
    · rintro rfl
      refine ⟨(p.isSolution_const_iff _).2 (p.equilibriumField_endemicState hθ0.le hfix),
        fun k => (hpos k).le, fun h => ?_⟩
      obtain ⟨j, -⟩ := p.exists_edgeWeight_pos
      have := hpos j
      rw [h, diseaseFreeState_def] at this
      exact lt_irrefl _ this

/-- **Endemic prevalence increases with the degree in the degree-based SIR model with delay.** For
parameters as in the model (a degree distribution $P$ on the degrees $1, \dots, n$, rates
$\beta, \mu, \gamma > 0$ and a kernel $f \ge 0$ integrable on $[0, \infty)$), let
$\langle k \rangle = \sum_k k P(k)$, $a_k = k P(k) / \langle k \rangle$,
$\hat f = \int_0^\infty f(\tau) e^{-(\mu+\gamma)\tau}\, d\tau$ and
$g(x) = \frac{\mu}{\mu + \gamma} \sum_k a_k \frac{\beta k \hat f x}{\beta k \hat f x + \mu}$, and
let $\theta^* > 0$ be a fixed point of $g$. Then the infected fraction

$$I_k^* = \frac{\mu \beta k \hat f \theta^*}{(\mu + \gamma)(\beta k \hat f \theta^* + \mu)}$$

of the endemic equilibrium increases strictly with the degree $k$.

Source: as stated on the repository page
[Threshold of the degree-based SIR model with distributed infectivity delay](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/mean-field-and-pair-approximations/degree-based-sir-model-with-distributed-delay/threshold-of-the-degree-based-sir-model-with-distributed-infectivity-delay.md),
which credits [C. Huang, J. Cao, F. Wen and X. Yang, *Stability Analysis of SIR Model with
Distributed Delay on Complex Networks* (model (3), Eq. (6), Theorems 1–2, Remark
5)][huang2016stability] (not read; unverified). -/
theorem endemicState_infected_strictMono {θ : ℝ} (hθ : 0 < θ) (hfix : p.fixedPointMap θ = θ) :
    StrictMono fun k => (p.endemicState θ).2 k := by
  have hf := p.kernelWeight_pos_of_fixedPoint hθ hfix
  intro j k hjk
  have hμ := p.μ_pos
  have hγ := p.γ_pos
  have hc : 0 < p.β * p.kernelWeight * θ := mul_pos (mul_pos p.β_pos hf) hθ
  have hXY : p.β * degree j * p.kernelWeight * θ < p.β * degree k * p.kernelWeight * θ := by
    have := mul_lt_mul_of_pos_left (degree_strictMono hjk) hc
    linarith
  have hX := p.denom_pos hθ.le j
  have hY := p.denom_pos hθ.le k
  simp only [endemicState_def]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have key : p.μ * (p.β * degree k * p.kernelWeight * θ) *
      ((p.μ + p.γ) * (p.β * degree j * p.kernelWeight * θ + p.μ)) -
      p.μ * (p.β * degree j * p.kernelWeight * θ) *
      ((p.μ + p.γ) * (p.β * degree k * p.kernelWeight * θ + p.μ)) =
      p.μ ^ 2 * (p.μ + p.γ) *
        (p.β * degree k * p.kernelWeight * θ - p.β * degree j * p.kernelWeight * θ) := by
    ring
  have : 0 < p.μ ^ 2 * (p.μ + p.γ) *
      (p.β * degree k * p.kernelWeight * θ - p.β * degree j * p.kernelWeight * θ) := by
    have : 0 < p.β * degree k * p.kernelWeight * θ - p.β * degree j * p.kernelWeight * θ := by
      linarith
    positivity
  linarith

/-! ### The next-generation matrix -/

theorem hasFDerivAt_newInfections :
    HasFDerivAt (fun z : Fin n → ℝ => fun k =>
        p.β * degree k * (diseaseFreeState : (Fin n → ℝ) × (Fin n → ℝ)).1 k *
          (p.kernelWeight * p.theta z))
      (LinearMap.toContinuousLinearMap (Matrix.toLin' p.newInfectionMatrix)) 0 := by
  have : (fun z : Fin n → ℝ => fun k =>
      p.β * degree k * (diseaseFreeState : (Fin n → ℝ) × (Fin n → ℝ)).1 k *
        (p.kernelWeight * p.theta z)) =
      ⇑(LinearMap.toContinuousLinearMap (Matrix.toLin' p.newInfectionMatrix)) := by
    funext z k
    simp only [diseaseFreeState_def, theta_def, newInfectionMatrix_def,
      LinearMap.coe_toContinuousLinearMap', Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [this]
  exact ContinuousLinearMap.hasFDerivAt _

/-- **Next-generation form of the reproduction number of the degree-based SIR model with delay.**
For parameters as in the model (a degree distribution $P$ on the degrees $1, \dots, n$, rates
$\beta, \mu, \gamma > 0$ and a kernel $f \ge 0$ integrable on $[0, \infty)$), let
$\langle k \rangle = \sum_k k P(k)$ and $\langle k^2 \rangle = \sum_k k^2 P(k)$,
$a_k = k P(k) / \langle k \rangle$, $\theta = \sum_k a_k I_k$ and
$\hat f = \int_0^\infty f(\tau) e^{-(\mu+\gamma)\tau}\, d\tau$. Let $F$ be the $n \times n$ matrix
with entries $F_{kj} = \beta \hat f k a_j$, the Jacobian at the disease-free state, with respect to
the infected fractions, of the new-infection rates $\beta k S_k \hat f \theta$, and let
$V = (\mu + \gamma) \cdot 1$ be the Jacobian of the removals $(\mu + \gamma) I_k$. Then the spectral
radius of the next-generation matrix is

$$\rho(F V^{-1}) =
\frac{\beta \hat f}{\mu + \gamma} \frac{\langle k^2 \rangle}{\langle k \rangle}.$$

Evaluating the delay integral on a constant history, where it equals $\hat f \theta$, to obtain the
new-infection rates is a reading introduced here.

Source: derived here from the repository page
[Threshold of the degree-based SIR model with distributed infectivity delay](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/mean-field-and-pair-approximations/degree-based-sir-model-with-distributed-delay/threshold-of-the-degree-based-sir-model-with-distributed-infectivity-delay.md),
which credits [C. Huang, J. Cao, F. Wen and X. Yang, *Stability Analysis of SIR Model with
Distributed Delay on Complex Networks* (model (3), Eq. (6), Theorems 1–2, Remark
5)][huang2016stability] (not read; unverified). -/
theorem R0_eq :
    NextGenerationMatrix.R0 p.newInfectionMatrix ((p.μ + p.γ) • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      p.reproductionNumber := by
  have hc : p.μ + p.γ ≠ 0 := by linarith [p.μ_pos, p.γ_pos]
  have hinv : ((p.μ + p.γ) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = (p.μ + p.γ)⁻¹ • 1 := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc,
      one_smul]
  set u : Fin n → ℝ := fun k => p.β * p.kernelWeight * degree k / (p.μ + p.γ) with hu
  have hK : p.newInfectionMatrix * ((p.μ + p.γ) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
      vecMulVec u p.edgeWeight := by
    rw [hinv, Matrix.mul_smul, Matrix.mul_one]
    ext k j
    rw [Matrix.smul_apply, newInfectionMatrix_def, vecMulVec_apply, smul_eq_mul]
    simp only [hu]
    field_simp
  have hmap : (vecMulVec u p.edgeWeight).map (algebraMap ℝ ℂ) =
      vecMulVec (fun k => (u k : ℂ)) (fun k => (p.edgeWeight k : ℂ)) := by
    ext k j
    simp [vecMulVec_apply]
  have hdot : (fun k => (p.edgeWeight k : ℂ)) ⬝ᵥ (fun k => (u k : ℂ)) =
      ((p.edgeWeight ⬝ᵥ u : ℝ) : ℂ) := by
    simp [dotProduct]
  have hR : p.edgeWeight ⬝ᵥ u = p.reproductionNumber := by
    rw [reproductionNumber_def, ← p.sum_edgeWeight_mul_degree, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hu]
    field_simp
  rw [NextGenerationMatrix.R0, hK, hmap, Matrix.spectralRadius_vecMulVec, hdot,
    ENNReal.coe_toReal, coe_nnNorm, Complex.norm_real, hR,
    Real.norm_of_nonneg p.reproductionNumber_nonneg]

end Parameters

end Domains.Biology.Epidemiology.DegreeSIRDistributedDelay
