/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.Diffusion.WrightFisher
public import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tilted
public import MathlibExt.Probability.Kernel.ConditionedStep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Feynman–Kac selection between groups with Wright–Fisher dynamics

The individual-level parameters and the limiting diffusion parameters use different clocks.
The donor-replacement sum gives a covariance, while dividing the weighted path law by its mass
produces the same subtraction in the forward equation. Boundary populations then compete by
exponential reweighting alone. No claim about an interior spectral gap is needed for this algebra.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace TwoLevelSelection

noncomputable section

/-- In the scaling `wI / n → ω`, `n * s → σ`, the within-group backward operator is
`2ω L_{-σ/2}` where `L` is the unit-variance Wright–Fisher generator.

Sources: A. Velleret, arXiv:1912.00921v2, §2, (3), (5)–(7); coefficient convention
from arXiv:1903.10161v3, (1.4), Theorem 1.1. -/
def withinGenerator (ω σ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 * ω * MathlibExt.Biology.PopulationGenetics.Diffusion.generator (-σ / 2) f x

/-- At nonnegative within-group clock `ω`, the rescaled operator has drift `-ωσ x(1-x)` and, for
`x ∈ [0,1]`, variance `sqrt(2ω)^2 x(1-x)` on real test functions. The formula
uses total derivatives; for `C²` tests they are the ordinary derivatives.

Sources: A. Velleret, arXiv:1912.00921v2, §2, (3), (6)–(7); rescaling derived here. -/
theorem withinGenerator_eq (ω σ : ℝ) (hω : 0 ≤ ω) (f : ℝ → ℝ) (x : ℝ) :
    withinGenerator ω σ f x = -(ω * σ) * x * (1 - x) * deriv f x +
      (√(2 * ω)) ^ 2 / 2 * x * (1 - x) * deriv (deriv f) x := by
  rw [Real.sq_sqrt (mul_nonneg (by norm_num) hω)]
  unfold withinGenerator MathlibExt.Biology.PopulationGenetics.Diffusion.generator
  ring

/-- For finite composition classes with real weights summing to one, the replacement sum
with donor multiplier `1 + r j` is exactly the fitness–observable covariance.
It is a population drift when the weights and replacement rates are nonnegative.

Sources: A. Velleret, arXiv:1912.00921v2, §2, (4)–(5); finite-sum identity derived here. -/
theorem groupReplacement_eq_covariance {ι : Type*} [Fintype ι] (p r f : ι → ℝ)
    (hp : ∑ i, p i = 1) :
    (∑ i, ∑ j, p i * p j * (1 + r j) * (f j - f i)) =
      (∑ j, p j * r j * f j) - (∑ i, p i * f i) * ∑ j, p j * r j := by
  have inner (i : ι) : (∑ j, p i * p j * (1 + r j) * (f j - f i)) =
      p i * (∑ j, p j * (1 + r j) * f j) - p i * f i * ∑ j, p j * (1 + r j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [inner]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hp, one_mul]
  simp only [mul_add, mul_one, add_mul, Finset.sum_add_distrib, hp]
  ring

/-- On `m` groups of `n` individuals (`m,n > 0`), a group with count `k` jumps up at rate
`wI k(1-k/n)` and down at `(1+s)` times that rate. Donor `i` replaces recipient `j` at rate
`wG(1+r(kᵢ))/m`, with `r` indexed by grid count. These are jump rates when nonnegative.
Within-group boundary jump terms vanish. The operator sums each rate times the change in the
observable `F`.

Sources: A. Velleret, arXiv:1912.00921v2, §2, individual reproduction rule and (3)–(4). -/
noncomputable def nestedMoranGenerator (m n : ℕ+) (wI s wG : ℝ) (r : Fin ((n : ℕ) + 1) → ℝ)
    (F : (Fin (m : ℕ) → Fin ((n : ℕ) + 1)) → ℝ) (x : Fin (m : ℕ) → Fin ((n : ℕ) + 1)) : ℝ :=
  (∑ i : Fin (m : ℕ),
    let k := (x i).val
    let a := wI * k * (1 - (k : ℝ) / (n : ℝ))
    a * (F (Function.update x i (Fin.ofNat ((n : ℕ) + 1) (k + 1))) - F x) +
      (1 + s) * a * (F (Function.update x i (Fin.ofNat ((n : ℕ) + 1) (k - 1))) - F x)) +
  ∑ i : Fin (m : ℕ), ∑ j : Fin (m : ℕ),
    wG * (1 + r (x i)) / (m : ℝ) * (F (Function.update x j (x i)) - F x)

/-- The right derivative of each `C²` observable under the curve `ν` of
probabilities equals its within-group generator mean plus `wG` times its covariance with
`r`, provided `r` is integrable under every marginal `ν t`. Without that proviso the terms are
Lean's total integrals, zero for a nonintegrable integrand, and the difference need not be a
covariance. The within-group operator is `ω x(1-x)(f''-σ f')`. The curve starts at `ν₀`.

Sources: A. Velleret, arXiv:1912.00921v2, Theorem 2.1, (5)–(6); for rescaled coefficients see
arXiv:1903.10161v3, Theorem 1.1 and (1.4)–(1.5). -/
def SolvesSelectionEquation (ω σ wG : ℝ) (r : unitInterval → ℝ)
    (ν₀ : ProbabilityMeasure unitInterval) (ν : ℝ≥0 → ProbabilityMeasure unitInterval) : Prop :=
  ν 0 = ν₀ ∧ ∀ (f : ℝ → ℝ), ContDiffOn ℝ 2 f (Icc 0 1) → ∀ t : ℝ≥0,
    let μ : Measure unitInterval := ν t
    HasDerivWithinAt
      (fun u : ℝ => ∫ x : unitInterval, f (x : ℝ) ∂(ν u.toNNReal : Measure unitInterval))
      ((∫ x : unitInterval, withinGenerator ω σ f (x : ℝ) ∂μ) + wG *
        ((∫ x, r x * f (x : ℝ) ∂μ) - (∫ x : unitInterval, f (x : ℝ) ∂μ) * ∫ x, r x ∂μ))
      (Ici (t : ℝ)) t

/-- For a group-composition path `X` in `[0,1]`, fitness `r`, and a nonnegative time `t`, the
path potential is the time integral of `r(Xᵤ)` from zero to `t`. As an interval integral it is
zero if the integrand is not interval-integrable.

Sources: A. Velleret, arXiv:1912.00921v2, §2.1, preceding Proposition 2.1.1. -/
def pathPotential {Ω : Type*} (r : unitInterval → ℝ) (X : ℝ≥0 → Ω → unitInterval)
    (t : ℝ≥0) (a : Ω) : ℝ := ∫ u in (0 : ℝ)..(t : ℝ), r (X u.toNNReal a)

/-- Along a fixed path whose fitness is integrable on both adjacent intervals `[0,s]` and
`[s,t]`, the exponential weight up to `t` is the product of the weights over the two intervals.
The oriented-interval identity also holds without an ordering assumption on `s,t`.

Sources: A. Velleret, arXiv:1912.00921v2, §2.1, multiplicative weight; derived here. -/
theorem weight_split {Ω : Type*} (r : unitInterval → ℝ) (X : ℝ≥0 → Ω → unitInterval)
    (a : Ω) (s t : ℝ≥0) (hs : IntervalIntegrable (fun u : ℝ => r (X u.toNNReal a)) volume 0 s)
    (ht : IntervalIntegrable (fun u : ℝ => r (X u.toNNReal a)) volume s t) :
    exp (pathPotential r X t a) = exp (pathPotential r X s a) *
      exp (∫ u in (s : ℝ)..(t : ℝ), r (X u.toNNReal a)) := by
  unfold pathPotential
  rw [← exp_add, intervalIntegral.integral_add_adjacent_intervals hs ht]

/-- If a group stays at composition `b` throughout the interval between `s` and `t`,
and its fitness was integrable from zero to `s`, its weight at `t` is its weight at `s`
times `exp((t-s) r(b))`. At a fixation endpoint with `r(b) ≤ 0`, the subsequent killing
rate is `-r(b)`.

Sources: A. Velleret, arXiv:1912.00921v2, Proposition 2.1.2; arXiv:1903.10161v3, (1.12). -/
theorem weight_after_fixation {Ω : Type*} (r : unitInterval → ℝ) (X : ℝ≥0 → Ω → unitInterval)
    (a : Ω) (b : unitInterval) (s t : ℝ≥0)
    (hs : IntervalIntegrable (fun u : ℝ => r (X u.toNNReal a)) volume 0 s)
    (hfix : ∀ u ∈ uIcc (s : ℝ) (t : ℝ), X u.toNNReal a = b) :
    exp (pathPotential r X t a) = exp (pathPotential r X s a) * exp (((t : ℝ) - s) * r b) := by
  have heq : EqOn (fun u : ℝ => r (X u.toNNReal a)) (fun _ => r b) (uIcc (s : ℝ) t) :=
    fun u hu => congrArg r (hfix u hu)
  have ht : IntervalIntegrable (fun u : ℝ => r (X u.toNNReal a)) volume s t :=
    intervalIntegrable_const.congr_uIoo (fun u hu => (heq (Ioo_subset_Icc_self hu)).symm)
  rw [weight_split r X a s t hs ht, intervalIntegral.integral_congr heq,
    intervalIntegral.integral_const, smul_eq_mul]

/-- Tilt the path measure by the exponential of the accumulated group fitness and push it
forward by evaluation at `t`. It is a probability law for a probability input, integrable
exponential weight, and measurable evaluation. The underlying tilt is zero for a nonintegrable
weight and only measurable evaluations are interpreted as marginals.

Sources: A. Velleret, arXiv:1912.00921v2, Proposition 2.1.1. -/
def selectedLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (r : unitInterval → ℝ)
    (X : ℝ≥0 → Ω → unitInterval) (t : ℝ≥0) : Measure unitInterval :=
  (P.tilted (pathPotential r X t)).map (X t)

/-- For measurable evaluation and a measurable real observable, integration against the
selected law is the weighted numerator divided by the expected exponential weight. The
identity uses Lean's total integrals and division, even for a vanishing denominator.

Sources: A. Velleret, arXiv:1912.00921v2, Proposition 2.1.1. -/
theorem integral_selectedLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (r : unitInterval → ℝ) (X : ℝ≥0 → Ω → unitInterval) (t : ℝ≥0)
    (hX : Measurable (X t)) (f : unitInterval → ℝ) (hf : Measurable f) :
    ∫ x, f x ∂selectedLaw P r X t = (∫ a, f (X t a) * exp (pathPotential r X t a) ∂P) /
      ∫ a, exp (pathPotential r X t a) ∂P := by
  rw [selectedLaw, integral_map hX.aemeasurable hf.aestronglyMeasurable, integral_tilted,
    ← integral_div]
  apply integral_congr_ae
  filter_upwards with a
  simp only [smul_eq_mul]
  ring

/-- With a probability input and integrable exponential path weight,
the selected law has mass one (the evaluation represents a marginal when measurable).

Sources: A. Velleret, arXiv:1912.00921v2, §2.1, Proposition 2.1.1. -/
theorem selectedLaw_isProbability {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (r : unitInterval → ℝ) (X : ℝ≥0 → Ω → unitInterval) (t : ℝ≥0)
    (hZ : Integrable (fun a => exp (pathPotential r X t a)) P) :
    IsProbabilityMeasure (selectedLaw P r X t) := by
  let _ := isProbabilityMeasure_tilted hZ
  unfold selectedLaw
  infer_instance

/-- On a probability path space, subtracting the same constant from every group's fitness
leaves the selected law unchanged when each path's fitness is integrable up to `t`.

Sources: A. Velleret, arXiv:1912.00921v2, §2.1, after Proposition 2.1.1. -/
theorem selectedLaw_sub_const {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (r : unitInterval → ℝ) (X : ℝ≥0 → Ω → unitInterval) (t : ℝ≥0)
    (c : ℝ) (hint : ∀ a, IntervalIntegrable (fun u : ℝ => r (X u.toNNReal a)) volume 0 t) :
    selectedLaw P (fun x => r x - c) X t = selectedLaw P r X t := by
  have heq : pathPotential (fun x => r x - c) X t =
      (fun _ => -((t : ℝ) * c)) + pathPotential r X t := by
    funext a
    simp only [pathPotential, intervalIntegral.integral_sub (hint a) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, Pi.add_apply]
    ring
  unfold selectedLaw
  rw [heq, ← tilted_tilted (integrable_const (exp (-((t : ℝ) * c)))), tilted_const]

/-- With nonnegative killing rate `-r`, survival through `t` means that at every `s ≤ t` the
accumulated hazard `-∫₀ˢ r(Xᵤ) du` is strictly below the independent unit-exponential clock.
For a probability path law, assume the fitness is time-integrable up to `t` along every path
and that the terminal potential and evaluation are measurable. The selected marginal is the
law of `Xₜ` conditioned on this whole-interval survival event.

Sources: A. Velleret, arXiv:1912.00921v2, §2.1, after Proposition 2.1.1. -/
theorem selectedLaw_eq_cond_survival {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (r : unitInterval → ℝ) (X : ℝ≥0 → Ω → unitInterval) (t : ℝ≥0)
    (hX : Measurable (X t)) (hU : Measurable (pathPotential r X t)) (hr : ∀ x, r x ≤ 0)
    (hint : ∀ a, IntervalIntegrable (fun u : ℝ => r (X u.toNNReal a)) volume 0 t) :
    selectedLaw P r X t = (ProbabilityTheory.cond (P.prod (expMeasure 1))
      {p : Ω × ℝ | ∀ s ≤ t, -pathPotential r X s p.1 < p.2}).map (fun p => X t p.1) := by
  have hle (a : Ω) (s : ℝ≥0) (hs : s ≤ t) :
      -pathPotential r X s a ≤ -pathPotential r X t a := by
    unfold pathPotential
    simp only [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_mono_interval le_rfl s.2 hs
      (ae_of_all _ fun u => neg_nonneg.mpr (hr (X u.toNNReal a))) (hint a).neg
  have hneg (a : Ω) : pathPotential r X t a ≤ 0 := by
    have h := hle a 0 bot_le
    simpa [pathPotential] using h
  have event : {p : Ω × ℝ | ∀ s ≤ t, -pathPotential r X s p.1 < p.2} =
      {p : Ω × ℝ | -pathPotential r X t p.1 < p.2} := by
    ext p
    exact ⟨fun h => h t le_rfl, fun h s hs => (hle p.1 s hs).trans_lt h⟩
  rw [event, selectedLaw, tilted_eq_cond_exponential_clock P _ hU hneg,
    Measure.map_map hX measurable_fst]
  rfl

/-- Suppose the group path law is a probability, each time evaluation is measurable, and the fitness
`r`, observable `F(x) = f(x)` and within-group generator `L(x) = L_WF f(x)` are measurable on
`[0,1]`. Write `Wᵤ = exp(∫₀ᵘ r(Xᵥ) dv)`, `Nᵤ(g)` for the integral of `g(Xᵤ)Wᵤ` and `Mᵤ` for that of
`Wᵤ`, and `μᵤ(g)` for the integral of `g` against the selected law. These are Lean's total
integrals, zero for a nonintegrable integrand; they are means only when the integrands are
integrable. At a nonnegative time `t` assume `Wₜ` is integrable and the right derivatives of `Nᵤ(F)`
and `Mᵤ` at `t` are `Nₜ(L) + Nₜ(rF)` and `Nₜ(r)`, respectively. Then `μᵤ(F)` has right derivative
`μₜ(L) + μₜ(rF) - μₜ(F)μₜ(r)` at `t`. The two unnormalized evolution equations are hypotheses, not
conclusions.

Sources: A. Velleret, arXiv:1912.00921v2, (5) and Proposition 2.1.1; normalization derived here. -/
theorem normalized_forward_derivative {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ω σ : ℝ) (r : unitInterval → ℝ) (X : ℝ≥0 → Ω → unitInterval)
    (f : ℝ → ℝ) (t : ℝ≥0) (hX : ∀ u, Measurable (X u)) (hr : Measurable r)
    (hf : Measurable (fun x : unitInterval => f (x : ℝ)))
    (hL : Measurable (fun x : unitInterval => withinGenerator ω σ f (x : ℝ)))
    (hZ : Integrable (fun a => exp (pathPotential r X t a)) P) :
    let W := fun u a => exp (pathPotential r X u a)
    let F := fun x : unitInterval => f (x : ℝ)
    let L := fun x : unitInterval => withinGenerator ω σ f (x : ℝ)
    let N := fun (g : unitInterval → ℝ) u => ∫ a, g (X u a) * W u a ∂P
    let M := fun u => ∫ a, W u a ∂P
    HasDerivWithinAt (fun u : ℝ => N F u.toNNReal) (N L t + N (r * F) t) (Ici (t : ℝ)) t →
    HasDerivWithinAt (fun u : ℝ => M u.toNNReal) (N r t) (Ici (t : ℝ)) t →
    HasDerivWithinAt (fun u : ℝ => ∫ x, F x ∂selectedLaw P r X u.toNNReal)
      ((∫ x, L x ∂selectedLaw P r X t) + (∫ x, (r * F) x ∂selectedLaw P r X t) -
        (∫ x, F x ∂selectedLaw P r X t) * ∫ x, r x ∂selectedLaw P r X t) (Ici (t : ℝ)) t := by
  intro W F L N M hN hM
  have moment (g : unitInterval → ℝ) (hg : Measurable g) (u : ℝ≥0) :
      (∫ x, g x ∂selectedLaw P r X u) = N g u / M u :=
    integral_selectedLaw P r X u (hX u) g hg
  have hpos : M t ≠ 0 := (integral_exp_pos hZ).ne'
  have hquot := hN.fun_div hM (by simpa using hpos)
  apply (hquot.congr (fun u _ => moment F hf u.toNNReal) (moment F hf _)).congr_deriv
  rw [moment L hL, moment (r * F) (hr.mul hf), moment F hf, moment r hr]
  simp only [Real.toNNReal_coe]
  field_simp

/-- A finite composition measure on `[0,1]` is the sum of its two monomorphic atoms
and its interior mass times its conditional law off the endpoints. This includes zero
interior mass: the last summand then vanishes. For a selected probability law these masses
describe the current composition. When the underlying paths stay at each endpoint after first
hitting it, the endpoint masses are the selected probabilities of fixation there by that time,
and the interior mass is the selected probability of not yet having fixed.

Sources: A. Velleret, arXiv:1912.00921v2, Proposition 2.1.2, decomposition of the marginal. -/
theorem fixation_decomposition (μ : Measure unitInterval) [IsFiniteMeasure μ] :
    let S : Set unitInterval := ({0} ∪ {1})ᶜ
    μ = μ {0} • Measure.dirac 0 + μ {1} • Measure.dirac 1 + μ S • ProbabilityTheory.cond μ S := by
  let B : Set unitInterval := {0} ∪ {1}
  have hB : MeasurableSet B := (measurableSet_singleton _).union (measurableSet_singleton _)
  have interior : μ Bᶜ • ProbabilityTheory.cond μ Bᶜ = μ.restrict Bᶜ := by
    by_cases h : μ Bᶜ = 0
    · rw [h, zero_smul, Measure.restrict_eq_zero.mpr h]
    · rw [ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel h (measure_ne_top _ _),
        one_smul]
  have hd : Disjoint ({0} : Set unitInterval) {1} := by simp
  change μ = _ + _ + μ Bᶜ • ProbabilityTheory.cond μ Bᶜ
  rw [interior, ← Measure.restrict_singleton, ← Measure.restrict_singleton,
    ← Measure.restrict_union hd (measurableSet_singleton _)]
  exact (Measure.restrict_add_restrict_compl hB).symm

/-- Suppose the initial law is supported on the two absorbing endpoints `{0,1}`, with mass
`p` at zero and `1-p` at one (`0 ≤ p ≤ 1`). For nonnegative death rates `ρ₀,ρ₁` and time
`t ≥ 0`, the surviving fraction at zero is `p exp(-ρ₀t)` divided by the sum of the two
surviving masses. The formula below is defined algebraically for all real arguments.

Sources: A. Velleret, arXiv:1912.00921v2, §2.2 and Proposition 2.2.2. -/
def boundaryZeroShare (p ρ₀ ρ₁ t : ℝ) : ℝ :=
  p * exp (-ρ₀ * t) / (p * exp (-ρ₀ * t) + (1 - p) * exp (-ρ₁ * t))

/-- For an initial law supported on `{0,1}`, equal endpoint death rates leave the mass
fraction `p` at zero unchanged. The algebra holds for all real `p,ρ,t`.

Sources: A. Velleret, arXiv:1912.00921v2, Proposition 2.2.2, endpoint case. -/
theorem boundaryZeroShare_same_rate (p ρ t : ℝ) : boundaryZeroShare p ρ ρ t = p := by
  unfold boundaryZeroShare
  rw [show p * exp (-ρ * t) + (1 - p) * exp (-ρ * t) = exp (-ρ * t) by ring]
  exact mul_div_cancel_right₀ _ (exp_ne_zero _)

/-- For initial mass `0 ≤ p < 1` at zero and the remaining mass at one, the boundary
share at zero is at most the initial odds times `exp(-(ρ₀-ρ₁)t)`. The inequality holds for
all real `ρ₀,ρ₁,t` and gives exponential decay as `t → ∞` when `ρ₁ < ρ₀`.

Sources: A. Velleret, arXiv:1912.00921v2, Proposition 2.2.2, endpoint convergence. -/
theorem boundaryZeroShare_le (p ρ₀ ρ₁ t : ℝ) (hp : 0 ≤ p) (h1 : p < 1) :
    boundaryZeroShare p ρ₀ ρ₁ t ≤ p / (1 - p) * exp (-(ρ₀ - ρ₁) * t) := by
  have hb : 0 < (1 - p) * exp (-ρ₁ * t) := mul_pos (sub_pos.mpr h1) (exp_pos _)
  have ha : 0 ≤ p * exp (-ρ₀ * t) := mul_nonneg hp (exp_pos _).le
  calc
    _ ≤ (p * exp (-ρ₀ * t)) / ((1 - p) * exp (-ρ₁ * t)) :=
      div_le_div_of_nonneg_left ha hb (le_add_of_nonneg_left ha)
    _ = _ := by
      rw [show -(ρ₀ - ρ₁) * t = -ρ₀ * t - -ρ₁ * t by ring, exp_sub]
      exact (div_mul_div_comm _ _ _ _).symm

/-- For distinct interior and endpoint death rates `a,d`, integrating an interior survival
factor to the fixation time and an endpoint survival factor thereafter gives the difference
of the two exponentials divided by `d-a`. The formula uses oriented intervals for real `t`.

Sources: A. Velleret, arXiv:1903.10161v3, §§4.4 and 4.8, (4.30); convolution derived here. -/
theorem fixation_convolution (a d t : ℝ) (hne : d ≠ a) :
    (∫ u in (0 : ℝ)..t, exp (-a * u) * exp (-d * (t - u))) =
      (exp (-a * t) - exp (-d * t)) / (d - a) := by
  have h (u : ℝ) : exp (-a * u) * exp (-d * (t - u)) = exp (-d * t) * exp ((d - a) * u) := by
    rw [← exp_add, ← exp_add]; congr 1; ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left exp
    (sub_ne_zero.mpr hne), integral_exp, mul_zero, exp_zero, smul_eq_mul]
  have he : exp (-d * t) * exp ((d - a) * t) = exp (-a * t) := by
    rw [← exp_add]; congr 1; ring
  rw [← he]
  ring

/-- Suppose the interior extinction rate `ρ` is nonnegative and strictly below both
endpoint rates `d₀,d₁`, with nonnegative exit fractions `p₀,p₁`. There is a unique triple
of nonnegative mixture weights with strictly positive interior weight, summing to one,
whose endpoint-to-interior ratios are `ρ pᵢ/(dᵢ-ρ)`. The weights are ordered zero, one, interior.

Sources: A. Velleret, arXiv:1912.00921v2, Proposition 2.2.2; arXiv:1903.10161v3, (2.12).
Normalization and uniqueness from the ratios are derived here. -/
theorem unique_mixed_weights {ρ d₀ d₁ p₀ p₁ : ℝ} (hρ : 0 ≤ ρ) (h₀ : ρ < d₀) (h₁ : ρ < d₁)
    (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) :
    ∃! w : ℝ × ℝ × ℝ, 0 ≤ w.1 ∧ 0 ≤ w.2.1 ∧ 0 < w.2.2 ∧ w.1 + w.2.1 + w.2.2 = 1 ∧
      w.1 = w.2.2 * (ρ * p₀ / (d₀ - ρ)) ∧ w.2.1 = w.2.2 * (ρ * p₁ / (d₁ - ρ)) := by
  let k := ρ * p₀ / (d₀ - ρ)
  let l := ρ * p₁ / (d₁ - ρ)
  have hk : 0 ≤ k := div_nonneg (mul_nonneg hρ hp₀) (sub_nonneg.mpr h₀.le)
  have hl : 0 ≤ l := div_nonneg (mul_nonneg hρ hp₁) (sub_nonneg.mpr h₁.le)
  have hd : 0 < 1 + k + l := by linarith
  let y := (1 + k + l)⁻¹
  have hy : 0 < y := inv_pos.mpr hd
  have hsum : y * k + y * l + y = 1 := by
    calc
      _ = y * (1 + k + l) := by ring
      _ = 1 := inv_mul_cancel₀ hd.ne'
  refine ⟨(y * k, y * l, y), ⟨mul_nonneg hy.le hk, mul_nonneg hy.le hl, hy, hsum, rfl, rfl⟩, ?_⟩
  rintro ⟨z, o, u⟩ ⟨_, _, _, htotal, hz, ho⟩
  change z = u * k at hz
  change o = u * l at ho
  change z + o + u = 1 at htotal
  have hu : u = y := by
    apply mul_right_cancel₀ hd.ne'
    calc
      u * (1 + k + l) = z + o + u := by rw [hz, ho]; ring
      _ = 1 := htotal
      _ = y * (1 + k + l) := (inv_mul_cancel₀ hd.ne').symm
  change (z, o, u) = (y * k, y * l, y)
  rw [hz, ho, hu]

/-- Suppose a killed transition at a fixed time multiplies each monomorphic atom by its
survival factor `d₀` or `d₁`, and sends the interior measure `α` to `c α` plus endpoint
influxes `b₀ δ₀ + b₁ δ₁`. If the two endpoint mass balance equations hold, the full mixture
with weights `y,y₀,y₁` is an eigenmeasure with the same multiplier `c`. All coefficients
are extended nonnegative reals; normalization to a QSD additionally requires a probability
mixture and positive finite surviving mass.

Sources: A. Velleret, arXiv:1903.10161v3, §4.8, (4.30), and arXiv:1912.00921v2,
Proposition 2.2.2; the mass-balance implication is derived here. -/
theorem mixed_eigenmeasure (K : Kernel unitInterval unitInterval) (α : Measure unitInterval)
    (y y₀ y₁ c d₀ d₁ b₀ b₁ : ℝ≥0∞)
    (h₀ : K 0 = d₀ • Measure.dirac 0) (h₁ : K 1 = d₁ • Measure.dirac 1)
    (hi : K ∘ₘ α = c • α + b₀ • Measure.dirac 0 + b₁ • Measure.dirac 1)
    (hz : y₀ * d₀ + y * b₀ = c * y₀) (ho : y₁ * d₁ + y * b₁ = c * y₁) :
    K ∘ₘ (y • α + y₀ • Measure.dirac 0 + y₁ • Measure.dirac 1) =
      c • (y • α + y₀ • Measure.dirac 0 + y₁ • Measure.dirac 1) := by
  have shuffle (a b c d e : Measure unitInterval) :
      a + b + c + d + e = a + (d + b) + (e + c) := by ac_rfl
  have atom (x : unitInterval) : K ∘ₘ Measure.dirac x = K x := Measure.dirac_bind K.measurable x
  calc
    _ = (y * c) • α + (y₀ * d₀ + y * b₀) • Measure.dirac 0 +
        (y₁ * d₁ + y * b₁) • Measure.dirac 1 := by
      simp only [Measure.comp_add, Measure.comp_smul, atom, hi, h₀, h₁, smul_add, smul_smul,
        add_smul]
      exact shuffle _ _ _ _ _
    _ = _ := by rw [hz, ho, mul_comm y c]; simp only [smul_add, smul_smul]

end

end TwoLevelSelection
