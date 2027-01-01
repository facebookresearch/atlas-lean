/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import MathlibExt.Probability.Distributions.Hypoexponential
import MathlibExt.Analysis.ODE.InvariantRegions
import MathlibExt.Probability.Distributions.ExponentialMoments
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stage-structured mosquito model with density-dependent larval mortality

`Domains.Biology.Epidemiology.StageStructuredMosquito.Parameters` bundles the parameters of a
four-stage model of a mosquito population in one breeding site, with early larval instars `E`,
late larval instars `L`, pupae `P` and adult females `M`, and
`Domains.Biology.Epidemiology.StageStructuredMosquito.field` is the right-hand side of its system
of differential equations, in which crowding raises the larval death rates linearly in the total
larval density `E + L`.

`stage_structured_mosquito_model` shows that a solution on a convex set of times that is
nonnegative at some time stays nonnegative at every later time of that set, and that `0` is an
equilibrium; that, for `d > 0` and `μ > 0`, a development time and an independent death time with
exponential laws of rates `1 / d` and `μ` end in that order with probability `1 / (1 + d μ)`,
which gives the survival probabilities of the three aquatic stages, the two larval ones strictly
decreasing in the total larval density `n ≥ 0`; and that the sum of three independent exponential
durations of positive rates does not have the exponential law of any positive rate and, when the
three rates are pairwise distinct, has the hypoexponential law
`ProbabilityTheory.hypoexpMeasure` with these rates.
-/

public section

namespace Domains.Biology.Epidemiology.StageStructuredMosquito

open MeasureTheory ProbabilityTheory

universe u

-- The oviposition rate `β` is a parameter, as on the page; the daily oviposition rate
-- `Domains.Biology.Epidemiology.OvipositionRate.ovipositionRate` of the page's Depends-on is one
-- value of it.
/-- **Parameters of the stage-structured mosquito model.** The parameters of a model of a mosquito
population in one breeding site: the daily oviposition rate $\beta \ge 0$ of adult females, the
mean durations $d_E, d_L, d_P > 0$ of the early larval, late larval and pupal stages, the death
rates $\mu_P, \mu_M > 0$ of pupae and adult females, the low-density death rates
$\mu_E^0, \mu_L^0 > 0$ of early and late larval instars, the carrying capacity $K > 0$ of the
site and the relative strength $\gamma > 0$ of density dependence on late instars. Bundling these
parameters and their constraints into one type is introduced here, and so is taking $\beta$
nonnegative, a sign the repository page leaves implicit.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`epidemics-on-networks/`
`stochastic-network-spatial-and-vector-models/`
`stage-structured-anopheles-population-model/`
`stage-structured-mosquito-model-with-density-dependent-larval-mortality.md`,
which credits [M. T. White, J. T. Griffin, T. S. Churcher, N. M. Ferguson, M.-G. Basáñez and
A. C. Ghani, *Modelling the impact of vector control interventions on Anopheles gambiae population
dynamics* (Methods, "Mosquito population dynamics" (Eq. (1)) and "Density-dependent larval
mortality" (Eq. (7)))][white2011modelling] (not read; unverified). -/
structure Parameters where
  /-- The daily oviposition rate $\beta$ of adult females. -/
  β : ℝ
  /-- The mean duration $d_E$ of the early larval stage. -/
  dE : ℝ
  /-- The mean duration $d_L$ of the late larval stage. -/
  dL : ℝ
  /-- The mean duration $d_P$ of the pupal stage. -/
  dP : ℝ
  /-- The death rate $\mu_P$ of pupae. -/
  μP : ℝ
  /-- The death rate $\mu_M$ of adult females. -/
  μM : ℝ
  /-- The low-density death rate $\mu_E^0$ of early larval instars. -/
  μE0 : ℝ
  /-- The low-density death rate $\mu_L^0$ of late larval instars. -/
  μL0 : ℝ
  /-- The carrying capacity $K$ of the breeding site. -/
  K : ℝ
  /-- The relative strength $\gamma$ of density dependence on late larval instars. -/
  γ : ℝ
  /-- The oviposition rate is nonnegative: $\beta \ge 0$. -/
  β_nonneg : 0 ≤ β
  /-- The early larval stage has a positive mean duration: $d_E > 0$. -/
  dE_pos : 0 < dE
  /-- The late larval stage has a positive mean duration: $d_L > 0$. -/
  dL_pos : 0 < dL
  /-- The pupal stage has a positive mean duration: $d_P > 0$. -/
  dP_pos : 0 < dP
  /-- The pupal death rate is positive: $\mu_P > 0$. -/
  μP_pos : 0 < μP
  /-- The adult death rate is positive: $\mu_M > 0$. -/
  μM_pos : 0 < μM
  /-- The low-density death rate of early larval instars is positive: $\mu_E^0 > 0$. -/
  μE0_pos : 0 < μE0
  /-- The low-density death rate of late larval instars is positive: $\mu_L^0 > 0$. -/
  μL0_pos : 0 < μL0
  /-- The carrying capacity is positive: $K > 0$. -/
  K_pos : 0 < K
  /-- The relative strength of density dependence is positive: $\gamma > 0$. -/
  γ_pos : 0 < γ

/-- **Stage-structured mosquito model with density-dependent larval mortality.** In one breeding
site, let $E, L, P, M$ be the numbers of early larval instars (eggs and instars 1–2), late larval
instars (instars 3–4), pupae and adult females. Adult females lay $\beta \ge 0$ eggs per day, the
early larval, late larval and pupal stages have mean durations $d_E, d_L, d_P > 0$, pupae and
adult females die at the rates $\mu_P, \mu_M > 0$, and half of the emerging adults are female.
Crowding acts only on the larval stages, through the death rates
$\mu_E(E, L) = \mu_E^0 (1 + (E + L)/K)$ and $\mu_L(E, L) = \mu_L^0 (1 + \gamma (E + L)/K)$, with
low-density rates $\mu_E^0, \mu_L^0 > 0$, carrying capacity $K > 0$ and relative strength
$\gamma > 0$ of density dependence on late instars. This is the right-hand side of the system

$$
\begin{aligned}
\frac{dE}{dt} &= \beta M - \frac{E}{d_E} - \mu_E(E, L)\, E, \\
\frac{dL}{dt} &= \frac{E}{d_E} - \frac{L}{d_L} - \mu_L(E, L)\, L, \\
\frac{dP}{dt} &= \frac{L}{d_L} - \frac{P}{d_P} - \mu_P P, \\
\frac{dM}{dt} &= \frac{P}{2 d_P} - \mu_M M.
\end{aligned}
$$

Writing the state as the vector $(E, L, P, M)$ of $\mathbb{R}^4$, with the same formulas at every
vector, is introduced here.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`epidemics-on-networks/`
`stochastic-network-spatial-and-vector-models/`
`stage-structured-anopheles-population-model/`
`stage-structured-mosquito-model-with-density-dependent-larval-mortality.md`,
which credits [M. T. White, J. T. Griffin, T. S. Churcher, N. M. Ferguson, M.-G. Basáñez and
A. C. Ghani, *Modelling the impact of vector control interventions on Anopheles gambiae population
dynamics* (Methods, "Mosquito population dynamics" (Eq. (1)) and "Density-dependent larval
mortality" (Eq. (7)))][white2011modelling] (not read; unverified). -/
@[expose] noncomputable def field (p : Parameters) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![p.β * x 3 - x 0 / p.dE - p.μE0 * (1 + (x 0 + x 1) / p.K) * x 0,
    x 0 / p.dE - x 1 / p.dL - p.μL0 * (1 + p.γ * ((x 0 + x 1) / p.K)) * x 1,
    x 1 / p.dL - x 2 / p.dP - p.μP * x 2,
    x 2 / (2 * p.dP) - p.μM * x 3]

private theorem locallyLipschitz_field (p : Parameters) : LocallyLipschitz (field p) := by
  apply ContDiff.locallyLipschitz (𝕂 := ℝ)
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> simp only [field, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop

private theorem field_nonneg_of_eq_zero (p : Parameters) (y : Fin 4 → ℝ) (hy : ∀ s, 0 ≤ y s)
    (i : Fin 4) (hi : y i = 0) : 0 ≤ field p y i := by
  fin_cases i
  · change y 0 = 0 at hi
    simpa [field, hi] using mul_nonneg p.β_nonneg (hy 3)
  · change y 1 = 0 at hi
    simpa [field, hi] using div_nonneg (hy 0) p.dE_pos.le
  · change y 2 = 0 at hi
    simpa [field, hi] using div_nonneg (hy 1) p.dL_pos.le
  · change y 3 = 0 at hi
    simpa [field, hi] using div_nonneg (hy 2) (by linarith [p.dP_pos] : (0 : ℝ) ≤ 2 * p.dP)

private theorem strictAntiOn_survival {d c a K : ℝ} (hd : 0 < d) (hc : 0 < c) (ha : 0 < a)
    (hK : 0 < K) : StrictAntiOn (fun n => 1 / (1 + d * (c * (1 + a * (n / K))))) (Set.Ici 0) := by
  intro m hm n hn hmn
  have hm' : 0 ≤ m := hm
  have hpos : 0 < 1 + d * (c * (1 + a * (m / K))) := by positivity
  refine one_div_lt_one_div_of_lt hpos ?_
  have h1 : m / K < n / K := div_lt_div_of_pos_right hmn hK
  have h2 : d * (c * (a * (m / K))) < d * (c * (a * (n / K))) :=
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h1 ha) hc) hd
  nlinarith

-- An exponential law has variance equal to its squared mean, which a sum of three independent
-- exponential variables does not.
private theorem not_hasLaw_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : Fin 3 → Ω → ℝ} {rate : Fin 3 → ℝ} (hrate : ∀ i, 0 < rate i)
    (hind : iIndepFun T P) (hT : ∀ i, HasLaw (T i) (expMeasure (rate i)) P) {r : ℝ} (hr : 0 < r) :
    ¬ HasLaw (fun ω => T 0 ω + T 1 ω + T 2 ω) (expMeasure r) P := by
  intro hS
  have hmeas : ∀ i, AEMeasurable (T i) P := fun i => (hT i).aemeasurable
  -- A random variable with an exponential law has a finite second moment.
  have hL : ∀ i, MemLp (T i) 2 P := fun i => (hT i).memLp
    ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).2
      (integrable_pow_expMeasure (hrate i) 2))
  have hI := fun i => (hT i).integrable_of_expMeasure (hrate i)
  have hvar : Var[fun ω => T 0 ω + T 1 ω + T 2 ω; P] =
      (rate 0)⁻¹ ^ 2 + (rate 1)⁻¹ ^ 2 + (rate 2)⁻¹ ^ 2 := by
    change Var[T 0 + T 1 + T 2; P] = _
    rw [IndepFun.variance_add ((hL 0).add (hL 1)) (hL 2)
        (hind.indepFun_add_left₀ hmeas 0 1 2 (by decide) (by decide)),
      IndepFun.variance_add (hL 0) (hL 1) (hind.indepFun (by decide)),
      (hT 0).variance_eq_of_expMeasure (hrate 0), (hT 1).variance_eq_of_expMeasure (hrate 1),
      (hT 2).variance_eq_of_expMeasure (hrate 2)]
  have hmean : P[fun ω => T 0 ω + T 1 ω + T 2 ω] = (rate 0)⁻¹ + (rate 1)⁻¹ + (rate 2)⁻¹ := by
    change ∫ ω, (T 0 + T 1) ω + T 2 ω ∂P = _
    rw [integral_add ((hI 0).add (hI 1)) (hI 2)]
    change ∫ ω, T 0 ω + T 1 ω ∂P + ∫ ω, T 2 ω ∂P = _
    rw [integral_add (hI 0) (hI 1),
      (hT 0).integral_eq_inv_of_expMeasure (hrate 0),
      (hT 1).integral_eq_inv_of_expMeasure (hrate 1),
      (hT 2).integral_eq_inv_of_expMeasure (hrate 2)]
  rw [hS.variance_eq_of_expMeasure hr] at hvar
  rw [hS.integral_eq_inv_of_expMeasure hr] at hmean
  rw [hmean] at hvar
  have h0 := inv_pos.2 (hrate 0)
  have h1 := inv_pos.2 (hrate 1)
  have h2 := inv_pos.2 (hrate 2)
  nlinarith [mul_pos h0 h1, mul_pos h0 h2, mul_pos h1 h2]

-- Main's `MathlibExt.Analysis.ODE.IsForwardInvariant` asks for a solution through every point of
-- the set on all of `[0, ∞)`, a global existence the page does not argue; item 1 instead states
-- the invariance for every given solution. Main's `ProbabilityTheory.hypoexpMeasure` is the law
-- of a sum of independent exponential variables with pairwise distinct rates, and the stage rates
-- need not be distinct; item 3 shows that the sum is not exponential for all positive rates, and
-- gives its law as `ProbabilityTheory.hypoexpMeasure` when the rates are pairwise distinct.
/-- **Invariance, stage survival and development time in a stage-structured mosquito model.**
In one breeding site, let $E, L, P, M$ be the numbers of early larval instars, late larval
instars, pupae and adult females, and let the system
$E' = \beta M - E/d_E - \mu_E(E, L) E$, $L' = E/d_E - L/d_L - \mu_L(E, L) L$,
$P' = L/d_L - P/d_P - \mu_P P$ and $M' = P/(2 d_P) - \mu_M M$ describe their dynamics, where
$\beta \ge 0$ is the daily oviposition rate, $d_E, d_L, d_P > 0$ are the mean stage durations,
$\mu_P, \mu_M > 0$ the death rates of pupae and adult females, and
$\mu_E(E, L) = \mu_E^0 (1 + (E + L)/K)$ and $\mu_L(E, L) = \mu_L^0 (1 + \gamma (E + L)/K)$ the
larval death rates, with $\mu_E^0, \mu_L^0, K, \gamma > 0$. Items 2 and 3 hold for every
probability measure $\mathbb{P}$ on every sample space $\Omega$.

1. Every solution of the system on a convex set $I$ of times that is nonnegative in every
   coordinate at a time $t_0 \in I$ stays nonnegative at every later time of $I$, and the zero
   state is an equilibrium.
2. Let a development time $D$ have the exponential law of rate $1/d_X$ (mean $d_X$) and an
   independent death time $T$ the exponential law of rate $\mu_X$. The probability
   $\mathbb{P}(D < T)$ of developing before dying is $s_X = 1/(1 + d_X \mu_X)$: for the early and
   late larval stages, at larval densities with $E + L \ge 0$, with $\mu_X = \mu_E(E, L)$ and
   $\mu_X = \mu_L(E, L)$, and for the pupal stage with $\mu_X = \mu_P$. As functions of the total
   larval density $n = E + L \ge 0$, $s_E$ and $s_L$ are strictly decreasing.
3. Let the durations $T_0, T_1, T_2$ be independent, with exponential laws of positive rates
   $\lambda_0, \lambda_1, \lambda_2$. The law of their sum is not the exponential law of any
   positive rate. If the rates are pairwise distinct, the sum has the hypoexponential law with
   these rates, of density
   $\sum_{i} \big(\prod_{j \ne i} \lambda_j/(\lambda_j - \lambda_i)\big) \lambda_i e^{-\lambda_i x}$
   at $x \ge 0$ and $0$ at $x < 0$. The page's description of this law as approximately
   gamma-shaped is informal and is not formalized.

Reading forward invariance of the closed orthant as the property of solutions in item 1, and the
survival of a stage as development ending before an independent death in item 2, are introduced
here.

Source: as stated on the repository page `graph/roadmap/Biology/epidemiology/`
`epidemics-on-networks/`
`stochastic-network-spatial-and-vector-models/`
`stage-structured-anopheles-population-model/`
`stage-structured-mosquito-model-with-density-dependent-larval-mortality.md`,
which credits [M. T. White, J. T. Griffin, T. S. Churcher, N. M. Ferguson, M.-G. Basáñez and
A. C. Ghani, *Modelling the impact of vector control interventions on Anopheles gambiae population
dynamics* (Methods, "Mosquito population dynamics" (Eq. (1)) and "Density-dependent larval
mortality" (Eq. (7)))][white2011modelling] (not read; unverified). -/
theorem stage_structured_mosquito_model (p : Parameters) :
    ((∀ I : Set ℝ, Convex ℝ I → ∀ x : ℝ → Fin 4 → ℝ,
        (∀ t ∈ I, HasDerivAt x (field p (x t)) t) → ∀ t₀ ∈ I, (∀ i, 0 ≤ x t₀ i) →
          ∀ t ∈ I, t₀ ≤ t → ∀ i, 0 ≤ x t i) ∧
      field p 0 = 0) ∧
    ((∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P],
        (∀ E L : ℝ, 0 ≤ E + L → ∀ D T : Ω → ℝ, HasLaw D (expMeasure p.dE⁻¹) P →
          HasLaw T (expMeasure (p.μE0 * (1 + (E + L) / p.K))) P → IndepFun D T P →
            P.real {ω | D ω < T ω} = 1 / (1 + p.dE * (p.μE0 * (1 + (E + L) / p.K)))) ∧
        (∀ E L : ℝ, 0 ≤ E + L → ∀ D T : Ω → ℝ, HasLaw D (expMeasure p.dL⁻¹) P →
          HasLaw T (expMeasure (p.μL0 * (1 + p.γ * ((E + L) / p.K)))) P → IndepFun D T P →
            P.real {ω | D ω < T ω} =
              1 / (1 + p.dL * (p.μL0 * (1 + p.γ * ((E + L) / p.K))))) ∧
        (∀ D T : Ω → ℝ, HasLaw D (expMeasure p.dP⁻¹) P → HasLaw T (expMeasure p.μP) P →
          IndepFun D T P → P.real {ω | D ω < T ω} = 1 / (1 + p.dP * p.μP))) ∧
      StrictAntiOn (fun n => 1 / (1 + p.dE * (p.μE0 * (1 + n / p.K)))) (Set.Ici 0) ∧
      StrictAntiOn (fun n => 1 / (1 + p.dL * (p.μL0 * (1 + p.γ * (n / p.K))))) (Set.Ici 0)) ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (T : Fin 3 → Ω → ℝ) (rate : Fin 3 → ℝ), (∀ i, 0 < rate i) → iIndepFun T P →
        (∀ i, HasLaw (T i) (expMeasure (rate i)) P) →
          (∀ r : ℝ, 0 < r → ¬ HasLaw (fun ω => T 0 ω + T 1 ω + T 2 ω) (expMeasure r) P) ∧
          (Function.Injective rate → HasLaw (fun ω => T 0 ω + T 1 ω + T 2 ω)
            (hypoexpMeasure (fun k => if h : k < 3 then rate ⟨k, h⟩ else 0) 3) P) := by
  have hE : ∀ n : ℝ, 0 ≤ n → 0 < p.μE0 * (1 + n / p.K) := fun n hn => by
    have := p.μE0_pos; have := p.K_pos; positivity
  have hL : ∀ n : ℝ, 0 ≤ n → 0 < p.μL0 * (1 + p.γ * (n / p.K)) := fun n hn => by
    have := p.μL0_pos; have := p.K_pos; have := p.γ_pos; positivity
  -- Development at rate `1 / d` before death at rate `μ`, by competing exponential clocks.
  have hsurv : ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {d μ : ℝ}, 0 < d → 0 < μ → ∀ {D T : Ω → ℝ}, HasLaw D (expMeasure d⁻¹) P →
        HasLaw T (expMeasure μ) P → IndepFun D T P →
          P.real {ω | D ω < T ω} = 1 / (1 + d * μ) := by
    intro Ω _ P _ d μ hd hμ D T hD hT hDT
    rw [measureReal_lt_of_hasLaw_expMeasure (inv_pos.2 hd) hμ hD hT hDT]
    field_simp
  refine ⟨⟨fun I hI x hx t₀ ht₀ h₀ =>
      MetaMathlibExt.orthant_invariant_of_boundary_nonneg (locallyLipschitz_field p)
        (field_nonneg_of_eq_zero p) hI hx ht₀ h₀, ?_⟩,
    ⟨fun P _ => ⟨fun E L hEL D T hD hT hDT => hsurv p.dE_pos (hE _ hEL) hD hT hDT,
      fun E L hEL D T hD hT hDT => hsurv p.dL_pos (hL _ hEL) hD hT hDT,
      fun D T hD hT hDT => hsurv p.dP_pos p.μP_pos hD hT hDT⟩, ?_,
      strictAntiOn_survival p.dL_pos p.μL0_pos p.γ_pos p.K_pos⟩,
    fun P _ T rate hrate hind hT => ⟨fun r hr => not_hasLaw_sum hrate hind hT hr, ?_⟩⟩
  · funext i
    fin_cases i <;> simp [field]
  · simpa using strictAntiOn_survival p.dE_pos p.μE0_pos one_pos p.K_pos
  · -- For pairwise distinct rates, main's hypoexponential law of a sum, applied to the first
    -- three entries of sequences.
    intro hinj
    set W : ℕ → _ → ℝ := fun k => if h : k < 3 then T ⟨k, h⟩ else 0 with hW
    set u : ℕ → ℝ := fun k => if h : k < 3 then rate ⟨k, h⟩ else 0 with hu
    have hWT : (fun i : Fin 3 => W i) = T := by
      funext i
      simp [hW, i.isLt]
    have hsum : (∑ i ∈ Finset.range 3, W i) = fun ω => T 0 ω + T 1 ω + T 2 ω := by
      funext ω
      simp [hW, Finset.sum_range_succ]
    rw [← hsum]
    refine hasLaw_sum_hypoexpMeasure (by rw [hWT]; exact hind) (by norm_num) (fun i hi => ?_)
      (fun i hi => ?_) ?_
    · simpa [hW, hu, hi] using hT ⟨i, hi⟩
    · simpa [hu, hi] using hrate ⟨i, hi⟩
    · intro i hi j hj hij
      simp only [Finset.coe_range, Set.mem_Iio] at hi hj
      simp only [hu, hi, hj, ↓reduceDIte] at hij
      exact congrArg Fin.val (hinj hij)

end Domains.Biology.Epidemiology.StageStructuredMosquito
