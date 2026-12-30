/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.KeyfitzEntropy
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Domains.Biology.Ecology.LotkaCharacteristicRoot
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# A transport SEIR model structured by the time since entry

Exposed and infectious individuals carry the time since they entered their compartment. In the
early, linear phase of an epidemic their densities are transported along characteristics and fed
through two boundary conditions.

* `Hazard` and `Params`: the hazards of leaving a compartment, and the maximal durations, the
  contact intensity, the two hazards and the infectiousness profile.
* `Hazard.continuous_antitone_survival`: the probability $\pi_K(x) = e^{-\int_0^x K}$ of
  remaining in a compartment is continuous and nonincreasing, and at most $1$ for $x \ge 0$.
* `profile`: the exponential profile $e^{-\lambda x}\pi_K(x)$.
* `exposureLaplace` and `infectiousLaplace`: the Laplace transforms $G$ of the law of the
  exposure duration and $\Psi$ of the infectiousness profile.
* `growthRate`: the unique real root $\lambda$ of $\mu\,\Psi(\lambda)\,G(\lambda) = 1$.
* `transport` and `IsSolution`: the densities along characteristics and the solutions of the
  model.
-/

public section

namespace Domains.Biology.Epidemiology.TransportSEIR

open MeasureTheory Set Real Filter
open Domains.Biology.Ecology.LotkaCharacteristicRoot
open Domains.Biology.Ecology.KeyfitzEntropy (survival)

/-- **Hazard of leaving a compartment of the transport SEIR model.** A rate $K(x)$ of leaving the
compartment at the time $x$ spent in it, given on the whole real line, where it is measurable,
nonnegative and bounded (only its values at nonnegative times enter). Rates given on the whole
line are the reading introduced here.

Source: as defined on the repository page
[Universal log-rate of epidemic observables in a transport PDE SEIR model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/reproduction-numbers/perron-frobenius-growth-rate-of-transport-seir-models/universal-log-rate-of-epidemic-observables-in-a-transport-seir-model.md),
which credits [S. Gaubert, M. Akian, X. Allamigeon, M. Boyet et al., *Understanding and
monitoring the evolution of the Covid-19 epidemic from medical emergency calls: the example of
the Paris area*][gaubert2020understanding] (not read; unverified). -/
structure Hazard where
  /-- The rate $K(x)$ at the time $x$ spent in the compartment. -/
  rate : ℝ → ℝ
  measurable_rate : Measurable rate
  rate_nonneg : ∀ x, 0 ≤ rate x
  bddAbove_rate : ∃ C, ∀ x, rate x ≤ C

/-- **Survival under a hazard of the transport SEIR model.** For a hazard $K$, the probability
$\pi_K(x) = e^{-\int_0^x K(y)\,dy}$ of remaining in the compartment for a time $x$ is continuous
and nonincreasing in $x$, and at most $1$ for $x \ge 0$.

Source: derived here. -/
theorem Hazard.continuous_antitone_survival (K : Hazard) :
    Continuous (survival K.rate) ∧ Antitone (survival K.rate) ∧
      ∀ x, 0 ≤ x → survival K.rate x ≤ 1 := by
  obtain ⟨C, hC⟩ := K.bddAbove_rate
  have hi : ∀ a b, IntervalIntegrable K.rate volume a b := fun a b =>
    (intervalIntegrable_const (c := C)).mono_fun K.measurable_rate.aestronglyMeasurable
      (ae_of_all _ fun x => by
        simp only [Real.norm_eq_abs, abs_of_nonneg (K.rate_nonneg x)]
        exact (hC x).trans (le_abs_self C))
  have hanti : Antitone (survival K.rate) := fun y x hxy => by
    simp only [survival]
    rw [exp_le_exp, neg_le_neg_iff, ← intervalIntegral.integral_add_adjacent_intervals (hi 0 y)
      (hi y x)]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hxy fun z _ => K.rate_nonneg z)
  refine ⟨(intervalIntegral.continuous_primitive hi 0).neg.rexp, hanti, fun x hx => ?_⟩
  calc survival K.rate x ≤ survival K.rate 0 := hanti hx
    _ = 1 := by simp [survival]

/-- **Parameters of the transport SEIR model in its linear phase.** The maximal durations
$x_E^* > 0$ of exposure and $x_I^* > 0$ of infectiousness, the contact intensity $\mu > 0$, the
hazard $K_{E\to I}$ of becoming infectious and the hazard $K_{I\to R}$ of recovering, and the
infectiousness profile $\psi$, given on the whole real line, where it is measurable, nonnegative
and bounded (only its values on $[0, x_I^*]$ enter), and not almost everywhere zero on
$[0, x_I^*]$. The page's assumption that $x_I^*$ is the right end of the essential support of
$\psi$ is not required. Positive maximal durations and a profile given on the whole line are the
readings introduced here.

Source: as defined on the repository page
[Universal log-rate of epidemic observables in a transport PDE SEIR model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/reproduction-numbers/perron-frobenius-growth-rate-of-transport-seir-models/universal-log-rate-of-epidemic-observables-in-a-transport-seir-model.md),
which credits [S. Gaubert, M. Akian, X. Allamigeon, M. Boyet et al., *Understanding and
monitoring the evolution of the Covid-19 epidemic from medical emergency calls: the example of
the Paris area*][gaubert2020understanding] (not read; unverified). -/
structure Params where
  /-- The maximal duration $x_E^*$ of exposure. -/
  xE : ℝ
  /-- The maximal duration $x_I^*$ of infectiousness. -/
  xI : ℝ
  /-- The contact intensity $\mu$. -/
  μ : ℝ
  /-- The hazard $K_{E\to I}$ of becoming infectious. -/
  KE : Hazard
  /-- The hazard $K_{I\to R}$ of recovering. -/
  KI : Hazard
  /-- The infectiousness profile $\psi$. -/
  ψ : ℝ → ℝ
  xE_pos : 0 < xE
  xI_pos : 0 < xI
  μ_pos : 0 < μ
  measurable_ψ : Measurable ψ
  ψ_nonneg : ∀ x, 0 ≤ ψ x
  bddAbove_ψ : ∃ C, ∀ x, ψ x ≤ C
  ψ_not_ae_zero : ¬ ψ =ᵐ[volume.restrict (Icc 0 xI)] 0

/-- **Exponential profile of the transport SEIR model.** For a hazard $K$ and a rate $\lambda$,
the profile $x \mapsto e^{-\lambda x}\,\pi_K(x) = e^{-\lambda x - \int_0^x K}$, where
$\pi_K(x) = e^{-\int_0^x K}$ is the probability of remaining in the compartment for a time $x$.

Source: as defined on the repository page
[Universal log-rate of epidemic observables in a transport PDE SEIR model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/reproduction-numbers/perron-frobenius-growth-rate-of-transport-seir-models/universal-log-rate-of-epidemic-observables-in-a-transport-seir-model.md),
which credits [S. Gaubert, M. Akian, X. Allamigeon, M. Boyet et al., *Understanding and
monitoring the evolution of the Covid-19 epidemic from medical emergency calls: the example of
the Paris area*][gaubert2020understanding] (not read; unverified). -/
noncomputable def profile (K : Hazard) (r x : ℝ) : ℝ :=
  exp (-(r * x)) * survival K.rate x

theorem profile_eq (K : Hazard) (r x : ℝ) :
    profile K r x = exp (-(r * x)) * survival K.rate x := by
  rw [profile]

/-- **Laplace transform of the exposure duration in the transport SEIR model.** For a rate
$\lambda$,

$$G(\lambda) = \int_0^{x_E^*} K_{E\to I}(x)\,e^{-\lambda x - \int_0^x K_{E\to I}}\,dx +
e^{-\lambda x_E^* - \int_0^{x_E^*} K_{E\to I}},$$

the Laplace transform of the law of the time spent exposed when exposed individuals become
infectious at the hazard $K_{E\to I}$ or at the maximal duration $x_E^*$.

Source: as defined on the repository page
[Universal log-rate of epidemic observables in a transport PDE SEIR model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/reproduction-numbers/perron-frobenius-growth-rate-of-transport-seir-models/universal-log-rate-of-epidemic-observables-in-a-transport-seir-model.md),
which credits [S. Gaubert, M. Akian, X. Allamigeon, M. Boyet et al., *Understanding and
monitoring the evolution of the Covid-19 epidemic from medical emergency calls: the example of
the Paris area*][gaubert2020understanding] (not read; unverified). -/
noncomputable def exposureLaplace (p : Params) (r : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..p.xE, p.KE.rate x * profile p.KE r x) + profile p.KE r p.xE

theorem exposureLaplace_eq (p : Params) (r : ℝ) :
    exposureLaplace p r =
      (∫ x in (0 : ℝ)..p.xE, p.KE.rate x * profile p.KE r x) + profile p.KE r p.xE := by
  rw [exposureLaplace]

/-- **Laplace transform of the infectiousness in the transport SEIR model.** For a rate
$\lambda$, $\Psi(\lambda) = \int_0^{x_I^*} \psi(x)\,e^{-\lambda x - \int_0^x K_{I\to R}}\,dx$,
where $\psi$ is the infectiousness profile and $K_{I\to R}$ the hazard of recovering.

Source: as defined on the repository page
[Universal log-rate of epidemic observables in a transport PDE SEIR model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/reproduction-numbers/perron-frobenius-growth-rate-of-transport-seir-models/universal-log-rate-of-epidemic-observables-in-a-transport-seir-model.md),
which credits [S. Gaubert, M. Akian, X. Allamigeon, M. Boyet et al., *Understanding and
monitoring the evolution of the Covid-19 epidemic from medical emergency calls: the example of
the Paris area*][gaubert2020understanding] (not read; unverified). -/
noncomputable def infectiousLaplace (p : Params) (r : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..p.xI, p.ψ x * profile p.KI r x

theorem infectiousLaplace_eq (p : Params) (r : ℝ) :
    infectiousLaplace p r = ∫ x in (0 : ℝ)..p.xI, p.ψ x * profile p.KI r x := by
  rw [infectiousLaplace]

/-! ### The growth rate -/

-- The growth equation is the Lotka characteristic equation of the generation-interval density,
-- the infectiousness kernel delayed by the exposure duration, so main's
-- `LotkaCharacteristicRoot.existsUnique_charFun_eq_one` gives its unique real root.

-- The infectiousness kernel $a \mapsto \mu\psi(a)\pi_{K_{I\to R}}(a)$ on $[0, x_I^*]$.
private noncomputable def kernelI (p : Params) (a : ℝ) : ℝ :=
  (Icc 0 p.xI).indicator (fun a => p.μ * p.ψ a * survival p.KI.rate a) a

-- The generation-interval density: the kernel delayed by the exposure duration.
private noncomputable def generation (p : Params) (a : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..p.xE, p.KE.rate s * survival p.KE.rate s * kernelI p (a - s)) +
    survival p.KE.rate p.xE * kernelI p (a - p.xE)

private theorem measurable_kernelI (p : Params) : Measurable (kernelI p) :=
  ((measurable_const.mul p.measurable_ψ).mul
    p.KI.continuous_antitone_survival.1.measurable).indicator measurableSet_Icc

private theorem kernelI_nonneg (p : Params) (a : ℝ) : 0 ≤ kernelI p a := by
  unfold kernelI
  exact indicator_nonneg (fun a _ => mul_nonneg (mul_nonneg p.μ_pos.le (p.ψ_nonneg a))
    (exp_pos _).le) a

private theorem kernelI_le (p : Params) {C : ℝ} (hC : ∀ x, p.ψ x ≤ C) (a : ℝ) :
    kernelI p a ≤ p.μ * C := by
  unfold kernelI
  by_cases ha : a ∈ Icc 0 p.xI
  · rw [indicator_of_mem ha]
    calc p.μ * p.ψ a * survival p.KI.rate a ≤ p.μ * C * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hC a) p.μ_pos.le)
            (p.KI.continuous_antitone_survival.2.2 _ ha.1) (exp_pos _).le
            (mul_nonneg p.μ_pos.le ((p.ψ_nonneg a).trans (hC a)))
      _ = p.μ * C := mul_one _
  · rw [indicator_of_notMem ha]
    exact mul_nonneg p.μ_pos.le ((p.ψ_nonneg 0).trans (hC 0))

private theorem kernelI_eq_zero (p : Params) {a : ℝ} (ha : a ∉ Icc 0 p.xI) : kernelI p a = 0 :=
  indicator_of_notMem ha _

-- The Lotka characteristic function of the kernel is $\mu\Psi$.
private theorem charFun_kernelI (p : Params) (r : ℝ) :
    charFun (kernelI p) r = p.μ * infectiousLaplace p r := by
  have h : (fun a => exp (-(r * a)) * kernelI p a) =
      (Icc 0 p.xI).indicator (fun a => p.μ * (p.ψ a * profile p.KI r a)) := by
    funext a
    unfold kernelI
    rw [← indicator_mul_right (Icc 0 p.xI) (fun a => exp (-(r * a)))]
    congr 1
    funext a
    rw [profile]
    ring
  rw [charFun, h, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le p.xI_pos.le, intervalIntegral.integral_const_mul,
    infectiousLaplace]

-- Translating the argument of the kernel multiplies its tilted integral by $e^{-rs}$.
private theorem integral_shift_kernelI (p : Params) (r s : ℝ) :
    ∫ a, exp (-(r * a)) * kernelI p (a - s) = exp (-(r * s)) * (p.μ * infectiousLaplace p r) := by
  rw [← charFun_kernelI, charFun, ← integral_const_mul,
    ← integral_add_right_eq_self (fun a => exp (-(r * a)) * kernelI p (a - s)) s]
  congr 1
  funext a
  rw [add_sub_cancel_right, ← mul_assoc, ← exp_add]
  ring_nf

-- The generation-interval density with the exposure integral written over `ℝ × ℝ`, its tilt
-- integrable on the box where it can be nonzero.
private theorem integrable_tilt_generation (p : Params) (r : ℝ) :
    Integrable (fun z : ℝ × ℝ => exp (-(r * z.1)) *
      ((Ioc 0 p.xE).indicator (fun s => p.KE.rate s * survival p.KE.rate s) z.2 *
        kernelI p (z.1 - z.2)))
      (volume.prod volume) := by
  obtain ⟨CE, hCE⟩ := p.KE.bddAbove_rate
  obtain ⟨Cψ, hCψ⟩ := p.bddAbove_ψ
  have hπ := p.KE.continuous_antitone_survival.1
  set B : Set (ℝ × ℝ) := Icc 0 (p.xE + p.xI) ×ˢ Ioc 0 p.xE
  have hmeas : Measurable fun z : ℝ × ℝ => exp (-(r * z.1)) *
      ((Ioc 0 p.xE).indicator (fun s => p.KE.rate s * survival p.KE.rate s) z.2 *
        kernelI p (z.1 - z.2)) :=
    (measurable_fst.const_mul r).neg.exp.mul
      ((((p.KE.measurable_rate.mul hπ.measurable).indicator measurableSet_Ioc).comp
        measurable_snd).mul
        ((measurable_kernelI p).comp (measurable_fst.sub measurable_snd)))
  have hzero : ∀ z ∉ B, exp (-(r * z.1)) *
      ((Ioc 0 p.xE).indicator (fun s => p.KE.rate s * survival p.KE.rate s) z.2 *
        kernelI p (z.1 - z.2)) = 0 := by
    intro z hz
    by_cases h2 : z.2 ∈ Ioc 0 p.xE
    · have h1 : z.1 - z.2 ∉ Icc 0 p.xI := by
        intro h
        exact hz ⟨⟨by linarith [h.1, h2.1], by linarith [h.2, h2.2]⟩, h2⟩
      rw [kernelI_eq_zero p h1, mul_zero, mul_zero]
    · rw [indicator_of_notMem h2, zero_mul, mul_zero]
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero ?_ hzero
  refine IntegrableOn.of_bound ?_ hmeas.aestronglyMeasurable
    (exp (|r| * (p.xE + p.xI)) * (CE * (p.μ * Cψ))) ?_
  · rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Ioc_lt_top
  · refine ae_restrict_of_forall_mem (measurableSet_Icc.prod measurableSet_Ioc) fun z hz => ?_
    obtain ⟨h1, h2⟩ := hz
    rw [Real.norm_eq_abs, indicator_of_mem h2, abs_mul, abs_of_pos (exp_pos _), abs_mul,
      abs_mul, abs_of_nonneg (p.KE.rate_nonneg _),
      abs_of_pos (show 0 < survival p.KE.rate z.2 from exp_pos _),
      abs_of_nonneg (kernelI_nonneg p _)]
    have hπ1 : survival p.KE.rate z.2 ≤ 1 := p.KE.continuous_antitone_survival.2.2 _ h2.1.le
    have he : exp (-(r * z.1)) ≤ exp (|r| * (p.xE + p.xI)) := by
      refine exp_le_exp.2 ?_
      have : -(r * z.1) ≤ |r| * z.1 := by
        rw [← neg_mul]
        exact mul_le_mul_of_nonneg_right (neg_le_abs r) h1.1
      exact this.trans (mul_le_mul_of_nonneg_left h1.2 (abs_nonneg r))
    have hk := kernelI_le p hCψ (z.1 - z.2)
    have hCE0 : 0 ≤ CE := (p.KE.rate_nonneg 0).trans (hCE 0)
    calc exp (-(r * z.1)) * (p.KE.rate z.2 * survival p.KE.rate z.2 * kernelI p (z.1 - z.2))
        ≤ exp (|r| * (p.xE + p.xI)) * (CE * 1 * (p.μ * Cψ)) := by
          refine mul_le_mul he (mul_le_mul (mul_le_mul (hCE _) hπ1 (exp_pos _).le hCE0)
            hk (kernelI_nonneg p _) (by positivity)) (by
              exact mul_nonneg (mul_nonneg (p.KE.rate_nonneg _) (exp_pos _).le)
                (kernelI_nonneg p _)) (exp_pos _).le
      _ = exp (|r| * (p.xE + p.xI)) * (CE * (p.μ * Cψ)) := by ring

-- The tilted kernel delayed by `s` is integrable.
private theorem integrable_tilt_kernelI (p : Params) (r s : ℝ) :
    Integrable fun a => exp (-(r * a)) * kernelI p (a - s) := by
  obtain ⟨Cψ, hCψ⟩ := p.bddAbove_ψ
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := Icc s (s + p.xI))
    (IntegrableOn.of_bound measure_Icc_lt_top ((measurable_id.const_mul r).neg.exp.mul
      ((measurable_kernelI p).comp (measurable_id.sub_const s))).aestronglyMeasurable
      (exp (|r| * (|s| + p.xI)) * (p.μ * Cψ))
      (Eventually.of_forall fun a => (Real.norm_eq_abs _).trans_le ?_)) fun a ha => ?_
  · by_cases h : a - s ∈ Icc 0 p.xI
    · rw [abs_mul, abs_of_pos (exp_pos _), abs_of_nonneg (kernelI_nonneg p _)]
      refine mul_le_mul (exp_le_exp.2 ?_) (kernelI_le p hCψ _) (kernelI_nonneg p _)
        (exp_pos _).le
      calc -(r * a) ≤ |r * a| := neg_le_abs _
        _ = |r| * |a| := abs_mul r a
        _ ≤ |r| * (|s| + p.xI) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg r)
          rw [abs_le]
          constructor <;> linarith [h.1, h.2, abs_nonneg s, neg_abs_le s, le_abs_self s]
    · rw [kernelI_eq_zero p h, mul_zero, abs_zero]
      exact mul_nonneg (exp_pos _).le (mul_nonneg p.μ_pos.le ((p.ψ_nonneg 0).trans (hCψ 0)))
  · have h : a - s ∉ Icc 0 p.xI := fun h => ha ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [kernelI_eq_zero p h, mul_zero]

-- The Lotka characteristic function of the generation-interval density is $\mu\Psi G$.
private theorem charFun_generation (p : Params) (r : ℝ) :
    charFun (generation p) r = p.μ * infectiousLaplace p r * exposureLaplace p r := by
  set F : ℝ × ℝ → ℝ := fun z => exp (-(r * z.1)) *
    ((Ioc 0 p.xE).indicator (fun s => p.KE.rate s * survival p.KE.rate s) z.2 *
      kernelI p (z.1 - z.2))
  have hF := integrable_tilt_generation p r
  have hsplit : ∀ a, exp (-(r * a)) * generation p a =
      (∫ s, F (a, s)) + survival p.KE.rate p.xE * (exp (-(r * a)) * kernelI p (a - p.xE)) := by
    intro a
    rw [generation, mul_add, intervalIntegral.integral_of_le p.xE_pos.le,
      ← integral_indicator measurableSet_Ioc, ← integral_const_mul]
    congr 1
    · congr 1
      funext s
      simp only [F]
      rw [← indicator_mul_left (Ioc 0 p.xE) (fun s => p.KE.rate s * survival p.KE.rate s)
        (fun s => kernelI p (a - s))]
    · ring
  have hinner : ∀ s, ∫ a, F (a, s) = (Ioc 0 p.xE).indicator
      (fun s => p.KE.rate s * survival p.KE.rate s) s *
        (exp (-(r * s)) * (p.μ * infectiousLaplace p r)) := by
    intro s
    rw [← integral_shift_kernelI, ← integral_const_mul]
    congr 1
    funext a
    simp only [F]
    ring
  have hdelay := integrable_tilt_kernelI p r p.xE
  rw [charFun, funext hsplit, integral_add (hF.integral_prod_left) (hdelay.const_mul _),
    integral_integral_swap (f := fun a s => F (a, s)) hF, funext hinner, integral_const_mul,
    integral_shift_kernelI, exposureLaplace]
  rw [show (fun s => (Ioc 0 p.xE).indicator (fun s => p.KE.rate s * survival p.KE.rate s) s *
      (exp (-(r * s)) * (p.μ * infectiousLaplace p r))) = (Ioc 0 p.xE).indicator
      (fun s => p.μ * infectiousLaplace p r * (p.KE.rate s * profile p.KE r s)) from by
    funext s
    rw [← indicator_mul_left (Ioc 0 p.xE) (fun s => p.KE.rate s * survival p.KE.rate s)
      (fun s => exp (-(r * s)) * (p.μ * infectiousLaplace p r))]
    congr 1
    funext s
    rw [profile]
    ring]
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le p.xE_pos.le,
    intervalIntegral.integral_const_mul, profile]
  ring

private theorem generation_eq_zero (p : Params) {a : ℝ} (ha : a ∉ Icc 0 (p.xE + p.xI)) :
    generation p a = 0 := by
  have hk : ∀ s ∈ Icc 0 p.xE, kernelI p (a - s) = 0 := fun s hs => kernelI_eq_zero p
    fun h => ha ⟨by linarith [h.1, hs.1], by linarith [h.2, hs.2]⟩
  rw [generation, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => by
    rw [uIcc_of_le p.xE_pos.le] at hs
    simp only [hk s hs, mul_zero], intervalIntegral.integral_zero,
    hk p.xE ⟨p.xE_pos.le, le_rfl⟩, mul_zero, add_zero]

private theorem abs_generation_le (p : Params) {CE Cψ : ℝ} (hCE : ∀ x, p.KE.rate x ≤ CE)
    (hCψ : ∀ x, p.ψ x ≤ Cψ) (a : ℝ) : |generation p a| ≤ (p.xE * CE + 1) * (p.μ * Cψ) := by
  have hb : ∀ s ∈ uIoc (0 : ℝ) p.xE,
      ‖p.KE.rate s * survival p.KE.rate s * kernelI p (a - s)‖ ≤ CE * (p.μ * Cψ) := by
    intro s hs
    rw [uIoc_of_le p.xE_pos.le] at hs
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (p.KE.rate_nonneg s)
      (show 0 < survival p.KE.rate s from exp_pos _).le) (kernelI_nonneg p _))]
    calc p.KE.rate s * survival p.KE.rate s * kernelI p (a - s) ≤ CE * 1 * (p.μ * Cψ) :=
          mul_le_mul (mul_le_mul (hCE s) (p.KE.continuous_antitone_survival.2.2 _ hs.1.le)
            (exp_pos _).le ((p.KE.rate_nonneg s).trans (hCE s))) (kernelI_le p hCψ _)
            (kernelI_nonneg p _) (mul_nonneg ((p.KE.rate_nonneg s).trans (hCE s)) zero_le_one)
      _ = CE * (p.μ * Cψ) := by ring
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos p.xE_pos] at h1
  have h2 : |survival p.KE.rate p.xE * kernelI p (a - p.xE)| ≤ p.μ * Cψ := by
    rw [abs_of_nonneg (mul_nonneg (show 0 < survival p.KE.rate p.xE from exp_pos _).le
      (kernelI_nonneg p _))]
    calc survival p.KE.rate p.xE * kernelI p (a - p.xE) ≤ 1 * (p.μ * Cψ) :=
          mul_le_mul (p.KE.continuous_antitone_survival.2.2 _ p.xE_pos.le) (kernelI_le p hCψ _)
            (kernelI_nonneg p _) zero_le_one
      _ = p.μ * Cψ := one_mul _
  calc |generation p a| ≤ CE * (p.μ * Cψ) * p.xE + p.μ * Cψ :=
        (abs_add_le _ _).trans (add_le_add h1 h2)
    _ = (p.xE * CE + 1) * (p.μ * Cψ) := by ring

private theorem isNetMaternity_generation (p : Params) : IsNetMaternity (generation p) := by
  obtain ⟨CE, hCE⟩ := p.KE.bddAbove_rate
  obtain ⟨Cψ, hCψ⟩ := p.bddAbove_ψ
  have hπ := p.KE.continuous_antitone_survival.1
  have hmeas : Measurable (generation p) := by
    have hg : Measurable fun z : ℝ × ℝ =>
        p.KE.rate z.2 * survival p.KE.rate z.2 * kernelI p (z.1 - z.2) :=
      ((p.KE.measurable_rate.comp measurable_snd).mul (hπ.measurable.comp measurable_snd)).mul
        ((measurable_kernelI p).comp (measurable_fst.sub measurable_snd))
    have hint : Measurable fun a =>
        ∫ s in (0 : ℝ)..p.xE, p.KE.rate s * survival p.KE.rate s * kernelI p (a - s) := by
      simp_rw [intervalIntegral.integral_of_le p.xE_pos.le]
      exact (hg.stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (Ioc 0 p.xE))).measurable
    exact hint.add (measurable_const.mul ((measurable_kernelI p).comp
      (measurable_id.sub_const _)))
  have hnonneg : ∀ a, 0 ≤ generation p a := fun a => add_nonneg
    (intervalIntegral.integral_nonneg p.xE_pos.le fun s _ => mul_nonneg
      (mul_nonneg (p.KE.rate_nonneg s) (exp_pos _).le) (kernelI_nonneg p _))
    (mul_nonneg (exp_pos _).le (kernelI_nonneg p _))
  refine ⟨hmeas, hnonneg, fun a ha => generation_eq_zero p fun h => by linarith [h.1],
    ⟨p.xE + p.xI, fun a ha => generation_eq_zero p fun h => by linarith [h.2]⟩, ?_, fun s => ?_⟩
  · intro h
    have hshift : (fun a => kernelI p (a - p.xE)) =ᵐ[volume] 0 := by
      filter_upwards [h] with a ha
      have hle : survival p.KE.rate p.xE * kernelI p (a - p.xE) ≤ generation p a :=
        le_add_of_nonneg_left (intervalIntegral.integral_nonneg p.xE_pos.le fun s _ =>
          mul_nonneg (mul_nonneg (p.KE.rate_nonneg s) (exp_pos _).le) (kernelI_nonneg p _))
      have h0 : survival p.KE.rate p.xE * kernelI p (a - p.xE) = 0 :=
        le_antisymm (hle.trans_eq ha) (mul_nonneg (exp_pos _).le (kernelI_nonneg p _))
      exact (mul_eq_zero.1 h0).resolve_left (show 0 < survival p.KE.rate p.xE from exp_pos _).ne'
    have hk : kernelI p =ᵐ[volume] 0 := by
      have := (measurePreserving_add_right volume p.xE).quasiMeasurePreserving.ae_eq_comp hshift
      filter_upwards [this] with a ha
      simpa [Function.comp] using ha
    apply p.ψ_not_ae_zero
    filter_upwards [ae_restrict_of_ae hk, ae_restrict_mem measurableSet_Icc] with a ha hmem
    simp only [kernelI, indicator_of_mem hmem, Pi.zero_apply] at ha
    simpa [p.μ_pos.ne', (show 0 < survival p.KI.rate a from exp_pos _).ne'] using ha
  · refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := Icc 0 (p.xE + p.xI))
      (IntegrableOn.of_bound measure_Icc_lt_top
        ((measurable_id.const_mul s).neg.exp.mul hmeas).aestronglyMeasurable
        (exp (|s| * (p.xE + p.xI)) * ((p.xE * CE + 1) * (p.μ * Cψ)))
        (Eventually.of_forall fun a => (Real.norm_eq_abs _).trans_le ?_))
      fun a ha => by rw [generation_eq_zero p ha, mul_zero]
    by_cases ha : a ∈ Icc 0 (p.xE + p.xI)
    · rw [abs_mul, abs_of_pos (exp_pos _)]
      refine mul_le_mul (exp_le_exp.2 ?_) (abs_generation_le p hCE hCψ a) (abs_nonneg _)
        (exp_pos _).le
      calc -(s * a) ≤ |s| * a := by
            rw [← neg_mul]
            exact mul_le_mul_of_nonneg_right (neg_le_abs s) ha.1
        _ ≤ |s| * (p.xE + p.xI) := mul_le_mul_of_nonneg_left ha.2 (abs_nonneg s)
    · rw [generation_eq_zero p ha, mul_zero, abs_zero]
      exact mul_nonneg (exp_pos _).le ((abs_nonneg _).trans (abs_generation_le p hCE hCψ 0))

private theorem existsUnique_growth (p : Params) :
    ∃! r : ℝ, p.μ * infectiousLaplace p r * exposureLaplace p r = 1 := by
  simpa only [charFun_generation] using existsUnique_charFun_eq_one (isNetMaternity_generation p)

/-- **Growth rate of the transport SEIR model.** The unique real root $\lambda$ of
$\mu\,\Psi(\lambda)\,G(\lambda) = 1$, where $\mu$ is the contact intensity, $\Psi$ the Laplace
transform of the infectiousness profile and $G$ the Laplace transform of the law of the exposure
duration: the Euler–Lotka equation of the two-stage renewal process.

Source: as defined on the repository page
[Universal log-rate of epidemic observables in a transport PDE SEIR model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/reproduction-numbers/perron-frobenius-growth-rate-of-transport-seir-models/universal-log-rate-of-epidemic-observables-in-a-transport-seir-model.md),
which credits [S. Gaubert, M. Akian, X. Allamigeon, M. Boyet et al., *Understanding and
monitoring the evolution of the Covid-19 epidemic from medical emergency calls: the example of
the Paris area*][gaubert2020understanding] (not read; unverified). -/
noncomputable def growthRate (p : Params) : ℝ :=
  (existsUnique_growth p).exists.choose

theorem eq_growthRate_iff (p : Params) (r : ℝ) :
    p.μ * infectiousLaplace p r * exposureLaplace p r = 1 ↔ r = growthRate p := by
  have hspec := (existsUnique_growth p).exists.choose_spec
  refine ⟨fun h => (existsUnique_growth p).unique h ?_, fun h => ?_⟩
  · rw [growthRate] at *
    exact hspec
  · rw [h, growthRate]
    exact hspec

/-! ### Solutions along characteristics -/

-- Main's `McKendrickVonFoerster.IsSolution` states such equations along characteristics with the
-- balance term integrated; the exponential closed form for a hazard term is proved on main only
-- for continuously differentiable densities and continuous rates
-- (`TimeSinceImmunizationSIR.Model.IsSolution.R_eq_of_lt`), while the hazards here are only
-- bounded and measurable, so the densities are given here by their closed form along
-- characteristics.

/-- **Density along characteristics in the transport SEIR model.** For a hazard $K$, an initial
density $w$ and an inflow $b$ at time since entry $0$, the density at time $t$ and time since
entry $x$ is $b(t - x)\,\pi_K(x)$ when $x < t$ and $w(x - t)\,\pi_K(x)/\pi_K(x - t)$ otherwise,
where $\pi_K(x) = e^{-\int_0^x K}$ is the probability of remaining in the compartment for a time
$x$: the solution of $\partial_t n + \partial_x n + K(x)\,n = 0$ with $n(x, 0) = w(x)$ and
$n(0, t) = b(t)$ along its characteristics.

Source: as defined on the repository page
[Universal log-rate of epidemic observables in a transport PDE SEIR model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/reproduction-numbers/perron-frobenius-growth-rate-of-transport-seir-models/universal-log-rate-of-epidemic-observables-in-a-transport-seir-model.md),
which credits [S. Gaubert, M. Akian, X. Allamigeon, M. Boyet et al., *Understanding and
monitoring the evolution of the Covid-19 epidemic from medical emergency calls: the example of
the Paris area*][gaubert2020understanding] (not read; unverified). -/
noncomputable def transport (K : Hazard) (w b : ℝ → ℝ) (t x : ℝ) : ℝ :=
  if x < t then b (t - x) * survival K.rate x
  else w (x - t) * (survival K.rate x / survival K.rate (x - t))

theorem transport_eq (K : Hazard) (w b : ℝ → ℝ) (t x : ℝ) :
    transport K w b t x = if x < t then b (t - x) * survival K.rate x
      else w (x - t) * (survival K.rate x / survival K.rate (x - t)) := by
  rw [transport]

/-- **Solution of the transport SEIR model along characteristics.** Initial densities $w_E$ of
the exposed on $[0, x_E^*]$ and $w_I$ of the infectious on $[0, x_I^*]$, measurable and bounded
there, and inflows $b_E$ and $b_I$ at time since entry $0$, measurable and bounded on every
interval $[0, T]$, such that the densities $n_E$ and $n_I$ carried along the characteristics from
$w_E$ and $b_E$ with the hazard $K_{E\to I}$ and from $w_I$ and $b_I$ with the hazard $K_{I\to R}$
satisfy, at every time $t \ge 0$, the two boundary conditions

$$b_E(t) = \mu \int_0^{x_I^*} \psi(x)\,n_I(x, t)\,dx, \qquad
b_I(t) = \int_0^{x_E^*} K_{E\to I}(x)\,n_E(x, t)\,dx + n_E(x_E^*, t).$$

Reading the model through these solutions, with initial densities measurable and bounded on the
two intervals and inflows measurable and bounded on every bounded time interval, all taken
pointwise, is the reading introduced here.

Source: as defined on the repository page
[Universal log-rate of epidemic observables in a transport PDE SEIR model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/reproduction-numbers/perron-frobenius-growth-rate-of-transport-seir-models/universal-log-rate-of-epidemic-observables-in-a-transport-seir-model.md),
which credits [S. Gaubert, M. Akian, X. Allamigeon, M. Boyet et al., *Understanding and
monitoring the evolution of the Covid-19 epidemic from medical emergency calls: the example of
the Paris area*][gaubert2020understanding] (not read; unverified). -/
def IsSolution (p : Params) (wE wI bE bI : ℝ → ℝ) : Prop :=
  Measurable wE ∧ Measurable wI ∧ Measurable bE ∧ Measurable bI ∧
    (∃ C, (∀ x ∈ Icc 0 p.xE, |wE x| ≤ C) ∧ ∀ x ∈ Icc 0 p.xI, |wI x| ≤ C) ∧
    (∀ T, ∃ C, ∀ t ∈ Icc 0 T, |bE t| ≤ C ∧ |bI t| ≤ C) ∧
    ∀ t, 0 ≤ t →
      bE t = p.μ * ∫ x in (0 : ℝ)..p.xI, p.ψ x * transport p.KI wI bI t x ∧
        bI t = (∫ x in (0 : ℝ)..p.xE, p.KE.rate x * transport p.KE wE bE t x) +
          transport p.KE wE bE t p.xE

theorem isSolution_iff (p : Params) (wE wI bE bI : ℝ → ℝ) :
    IsSolution p wE wI bE bI ↔
      Measurable wE ∧ Measurable wI ∧ Measurable bE ∧ Measurable bI ∧
        (∃ C, (∀ x ∈ Icc 0 p.xE, |wE x| ≤ C) ∧ ∀ x ∈ Icc 0 p.xI, |wI x| ≤ C) ∧
        (∀ T, ∃ C, ∀ t ∈ Icc 0 T, |bE t| ≤ C ∧ |bI t| ≤ C) ∧
        ∀ t, 0 ≤ t →
          bE t = p.μ * ∫ x in (0 : ℝ)..p.xI, p.ψ x * transport p.KI wI bI t x ∧
            bI t = (∫ x in (0 : ℝ)..p.xE, p.KE.rate x * transport p.KE wE bE t x) +
              transport p.KE wE bE t p.xE := by
  rw [IsSolution]

end Domains.Biology.Epidemiology.TransportSEIR
