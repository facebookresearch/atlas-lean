/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Slope
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance

/-!
# Environmental noise and the deterministic maximum sustainable yield

A population with pre-harvest size $Y_t$ (the return) is harvested by a stationary policy $h$,
leaving the escapement $u(y) = y - h(y)$ (`escapement`), and then reproduces in a random
environment $\xi_{t+1}$, drawn independently each year from a law $\nu$:
$Y_{t+1} = u(Y_t) f(u(Y_t), \xi_{t+1})$ (`harvestStep`). The averaged model has mean growth
$\bar f(x) = \mathbb{E} f(x, \xi)$ (`meanGrowth`), mean return $\bar F(x) = x \bar f(x)$
(`meanReturn`) and equilibrium yield $\bar G(x) = \bar F(x) - x$ (`equilibriumYield`); its
deterministic maximum sustainable yield is $M_{\det} = \max_{x \ge 0} \bar G(x) = \bar G(x_1)$. A
stationary law of the harvested population (`IsStationaryLaw`) is a probability law $\mu$ such that
$u(Y) f(u(Y), \xi)$ has law $\mu$ whenever $Y$ has law $\mu$ and $\xi$, independent of $Y$, has law
$\nu$; the mean harvest under $\mu$, $\mathbb{E} h(Y) = \int h \, d\mu$, is the expected
steady-state yield. The definitions take any measure $\nu$ on the environments; the theorem takes
$\nu$ to be a probability measure.

`expected_yield_le_deterministic_msy` proves, under the hypotheses listed in its docstring and for
every stationary law, Hening's comparison of the expected steady-state yield with the deterministic
one: it never exceeds $M_{\det}$, and when it reaches $M_{\det}$ and $\bar G$ has a unique positive
maximiser $x_1$, the policy agrees with the threshold policy at $x_1$ on the stationary return and
$x_1$ is self-sustaining; constant-effort harvesting loses yield to noise when $\bar F$ is strictly
concave and the stationary return is not almost surely constant; threshold harvesting at a
self-sustaining level $w$, with a stationary law on $[w, \infty)$, keeps the deterministic yield,
with variance $w^2 (\mathbb{E} f(w, \xi)^2 - \bar f(w)^2)$, which is positive when $w > 0$ unless
$f(w, \xi)$ is almost surely constant; and, when every level up to the largest self-sustaining level
$r_s$ is self-sustaining, $\bar G$ decreases strictly from a self-sustaining level on, and the
stationary law lives on $[r_s, \infty)$, a threshold that is not self-sustaining does better than
its deterministic yield.

## Implementation notes

* The source's results concern the limit law $Y_\infty$ of the return; here they are proved for
  every stationary law, which is what the source's proofs use. Where those proofs also use that the
  limit law lives above a level, this is a hypothesis.
* All the integrability hypotheses are explicit.

## References

* [A. Hening, *Coexistence, extinction, and optimal harvesting in discrete-time stochastic
  population models* (§2.1, §2.3, §3.1–§3.3)][hening2019coexistence]
-/

public section

open MeasureTheory Set

namespace Domains.Biology.Ecology.StochasticHarvestMSY

variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- **Mean growth factor.** For a measure $\nu$ on the environments and a per-capita growth factor
$f(x, \xi)$ at population size $x$ in environment $\xi$, the mean growth factor is
$\bar f(x) = \int f(x, \xi) \, d\nu(\xi)$, taken to be $0$ when $\xi \mapsto f(x, \xi)$ is not
$\nu$-integrable. When $\nu$ is the law of the environment $\xi$, it is the mean
$\mathbb{E} f(x, \xi)$.

Source: [A. Hening, *Coexistence, extinction, and optimal harvesting in discrete-time stochastic
population models* (§3.1, equation (3.6))][hening2019coexistence]. -/
noncomputable def meanGrowth (ν : Measure Ξ) (f : ℝ → Ξ → ℝ) (x : ℝ) : ℝ :=
  ∫ ξ, f x ξ ∂ν

/-- **Mean return.** For a measure $\nu$ on the environments and a per-capita growth factor $f$,
the mean return from a population of size $x$ is $\bar F(x) = x \bar f(x)$, where
$\bar f(x) = \int f(x, \xi) \, d\nu(\xi)$ is the mean growth factor (`meanGrowth`, $0$ when the
integral does not exist); the averaged model is $x_{t+1} = \bar F(x_t)$.

Source: [A. Hening, *Coexistence, extinction, and optimal harvesting in discrete-time stochastic
population models* (§3.1, equation (3.6))][hening2019coexistence]. -/
noncomputable def meanReturn (ν : Measure Ξ) (f : ℝ → Ξ → ℝ) (x : ℝ) : ℝ :=
  x * meanGrowth ν f x

/-- **Equilibrium yield of the averaged model.** For a measure $\nu$ on the environments and a
per-capita growth factor $f$, the equilibrium yield at escapement $x$ is
$\bar G(x) = \bar F(x) - x$, where $\bar F(x) = x \bar f(x)$ is the mean return (`meanReturn`)
and $\bar f$ the mean growth factor (`meanGrowth`): in the averaged model, a policy whose
equilibrium escapement is $x$ harvests $\bar G(x)$ each year. Its maximum
$M_{\det} = \max_{x \ge 0} \bar G(x)$ is the deterministic maximum sustainable yield.

Source: [A. Hening, *Coexistence, extinction, and optimal harvesting in discrete-time stochastic
population models* (§3.1)][hening2019coexistence]. -/
noncomputable def equilibriumYield (ν : Measure Ξ) (f : ℝ → Ξ → ℝ) (x : ℝ) : ℝ :=
  meanReturn ν f x - x

/-- **Escapement.** For a stationary harvest policy $h$, which harvests $h(y)$ from a return $y$,
the escapement is $u(y) = y - h(y)$, the population left after the harvest.

Source: [A. Hening, *Coexistence, extinction, and optimal harvesting in discrete-time stochastic
population models* (§2.3, equation (2.10))][hening2019coexistence]. -/
def escapement (h : ℝ → ℝ) (y : ℝ) : ℝ :=
  y - h y

/-- **One year of harvest and reproduction.** For a per-capita growth factor $f$ and a stationary
harvest policy $h$ with escapement $u(y) = y - h(y)$, a return $y$ and an environment $\xi$ give the
next return $u(y) f(u(y), \xi)$.

Source: [A. Hening, *Coexistence, extinction, and optimal harvesting in discrete-time stochastic
population models* (§2.3, equation (2.12); §3, equation (3.1))][hening2019coexistence]. -/
def harvestStep (f : ℝ → Ξ → ℝ) (h : ℝ → ℝ) (y : ℝ) (ξ : Ξ) : ℝ :=
  escapement h y * f (escapement h y) ξ

/-- **Stationary law of the harvested population.** For a measure $\nu$ on the environments, a
per-capita growth factor $f$ and a stationary harvest policy $h$ with escapement
$u(y) = y - h(y)$, a probability measure $\mu$ on the returns is stationary when the image of the
product measure $\mu \otimes \nu$ under $(y, \xi) \mapsto u(y) f(u(y), \xi)$ is $\mu$, the map being
measurable up to $\mu \otimes \nu$-null sets. When $\nu$ is the law of the environment, this says
that the next return $u(Y) f(u(Y), \xi)$ has law $\mu$ whenever the return $Y$ has law $\mu$ and
the environment $\xi$, independent of $Y$, has law $\nu$.

Source: introduced here, for the invariant probability measures of [A. Hening, *Coexistence,
extinction, and optimal harvesting in discrete-time stochastic population models* (§2.1, p. 6;
§3, p. 11)][hening2019coexistence], which are defined there by $\mu P = \mu$ for the transition
operator $P$ of the process, for a growth factor that is continuous in $x$ and an environment in a
Polish space; the source writes $\pi_u$ for the invariant law of the return. -/
def IsStationaryLaw (ν : Measure Ξ) (f : ℝ → Ξ → ℝ) (h : ℝ → ℝ) (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ AEMeasurable (fun p : ℝ × Ξ => harvestStep f h p.1 p.2) (μ.prod ν) ∧
    (μ.prod ν).map (fun p : ℝ × Ξ => harvestStep f h p.1 p.2) = μ

/-- **Admissible harvest policy.** A stationary harvest policy $h$ is admissible when it never
harvests a negative amount nor more than the population: $0 \le h(y) \le y$ for every return
$y \ge 0$.

Source: [A. Hening, *Coexistence, extinction, and optimal harvesting in discrete-time stochastic
population models* (§2.3)][hening2019coexistence]. -/
def IsAdmissiblePolicy (h : ℝ → ℝ) : Prop :=
  ∀ y, 0 ≤ y → 0 ≤ h y ∧ h y ≤ y

/-- **Self-sustaining level.** For a measure $\nu$ on the environments and a per-capita growth
factor $f$, a level $x$ is self-sustaining when $f(x, \xi) \ge 1$ for $\nu$-almost every $\xi$.
When $\nu$ is the law of the environment, this says $\mathbb{P}(f(x, \xi) \ge 1) = 1$: a population
at a positive level $x$ is never pushed below $x$ by the environment.

Source: [A. Hening, *Coexistence, extinction, and optimal harvesting in discrete-time stochastic
population models* (§3.1, Theorem 3.1 and the end of its proof, pp. 12–13; §3.3,
p. 16)][hening2019coexistence]. -/
def IsSelfSustaining (ν : Measure Ξ) (f : ℝ → Ξ → ℝ) (x : ℝ) : Prop :=
  ∀ᵐ ξ ∂ν, 1 ≤ f x ξ

/-- **Threshold harvesting.** The bang-bang (constant-escapement) policy with threshold $w$
harvests $h_w(y) = (y - w)^+ = \max(y - w, 0)$ from a return $y$: nothing below $w$ and everything
above it.

Source: [A. Hening, *Coexistence, extinction, and optimal harvesting in discrete-time stochastic
population models* (§3.3, equation (3.11))][hening2019coexistence]. -/
noncomputable def thresholdHarvest (w y : ℝ) : ℝ :=
  max (y - w) 0

variable {ν : Measure Ξ} {f : ℝ → Ξ → ℝ} {h : ℝ → ℝ} {μ : Measure ℝ}

/-! ### Unfolding the definitions -/

-- `meanGrowth` unfolded.
theorem meanGrowth_def (x : ℝ) : meanGrowth ν f x = ∫ ξ, f x ξ ∂ν := by
  rw [meanGrowth]

-- `meanReturn` unfolded.
theorem meanReturn_def (x : ℝ) : meanReturn ν f x = x * meanGrowth ν f x := by
  rw [meanReturn]

-- `equilibriumYield` unfolded.
theorem equilibriumYield_def (x : ℝ) : equilibriumYield ν f x = meanReturn ν f x - x := by
  rw [equilibriumYield]

-- `escapement` unfolded.
theorem escapement_def (y : ℝ) : escapement h y = y - h y := by
  rw [escapement]

-- `harvestStep` unfolded.
omit [MeasurableSpace Ξ] in
theorem harvestStep_def (y : ℝ) (ξ : Ξ) :
    harvestStep f h y ξ = escapement h y * f (escapement h y) ξ := by
  rw [harvestStep]

-- `thresholdHarvest` unfolded.
theorem thresholdHarvest_def (w y : ℝ) : thresholdHarvest w y = max (y - w) 0 := by
  rw [thresholdHarvest]

-- `IsStationaryLaw` unfolded.
theorem isStationaryLaw_iff :
    IsStationaryLaw ν f h μ ↔ IsProbabilityMeasure μ ∧
      AEMeasurable (fun p : ℝ × Ξ => harvestStep f h p.1 p.2) (μ.prod ν) ∧
      (μ.prod ν).map (fun p : ℝ × Ξ => harvestStep f h p.1 p.2) = μ := by
  rw [IsStationaryLaw]

-- `IsAdmissiblePolicy` unfolded.
theorem isAdmissiblePolicy_iff : IsAdmissiblePolicy h ↔ ∀ y, 0 ≤ y → 0 ≤ h y ∧ h y ≤ y := by
  rw [IsAdmissiblePolicy]

-- `IsSelfSustaining` unfolded.
theorem isSelfSustaining_iff (x : ℝ) : IsSelfSustaining ν f x ↔ ∀ᵐ ξ ∂ν, 1 ≤ f x ξ := by
  rw [IsSelfSustaining]

/-! ### Stationarity -/

-- An integral against a stationary law is the integral of the next return.
private theorem integral_comp_harvestStep (hμ : IsStationaryLaw ν f h μ) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g μ) :
    ∫ y, g y ∂μ = ∫ p, g (harvestStep f h p.1 p.2) ∂μ.prod ν := by
  obtain ⟨-, hφ, hmap⟩ := hμ
  have hg' : AEStronglyMeasurable g ((μ.prod ν).map fun p : ℝ × Ξ => harvestStep f h p.1 p.2) := by
    rw [hmap]
    exact hg
  conv_lhs => rw [← hmap]
  exact integral_map hφ hg'

-- At stationarity the mean return is the mean of the averaged return of the escapement.
private theorem integral_id_eq [IsProbabilityMeasure ν] (hμ : IsStationaryLaw ν f h μ)
    (hY : Integrable (fun y => y) μ) :
    Integrable (fun y => meanReturn ν f (escapement h y)) μ ∧
      ∫ y, y ∂μ = ∫ y, meanReturn ν f (escapement h y) ∂μ := by
  obtain ⟨hprob, hφ, hmap⟩ := hμ
  have hint : Integrable (fun p : ℝ × Ξ => harvestStep f h p.1 p.2) (μ.prod ν) := by
    have hm : AEStronglyMeasurable (fun y : ℝ => y)
        ((μ.prod ν).map fun p : ℝ × Ξ => harvestStep f h p.1 p.2) := by
      rw [hmap]
      exact aestronglyMeasurable_id
    have hi : Integrable (fun y : ℝ => y)
        ((μ.prod ν).map fun p : ℝ × Ξ => harvestStep f h p.1 p.2) := by
      rw [hmap]
      exact hY
    exact (integrable_map_measure hm hφ).1 hi
  have hinner (y : ℝ) : ∫ ξ, harvestStep f h y ξ ∂ν = meanReturn ν f (escapement h y) := by
    simp only [harvestStep, meanReturn, meanGrowth]
    exact integral_const_mul _ _
  refine ⟨?_, ?_⟩
  · simpa only [hinner] using hint.integral_prod_left
  · rw [integral_comp_harvestStep (g := fun y : ℝ => y) ⟨hprob, hφ, hmap⟩
      measurable_id'.aestronglyMeasurable, integral_prod _ hint]
    simp only [hinner]

-- At stationarity the expected yield is the mean equilibrium yield of the escapement.
private theorem integral_harvest_eq [IsProbabilityMeasure ν] (hμ : IsStationaryLaw ν f h μ)
    (hY : Integrable (fun y => y) μ) (hh : Integrable h μ) :
    Integrable (fun y => equilibriumYield ν f (escapement h y)) μ ∧
      ∫ y, h y ∂μ = ∫ y, equilibriumYield ν f (escapement h y) ∂μ := by
  obtain ⟨hFi, hF⟩ := integral_id_eq hμ hY
  have hu : Integrable (fun y => escapement h y) μ := hY.sub hh
  refine ⟨hFi.sub hu, ?_⟩
  calc ∫ y, h y ∂μ = ∫ y, (y - escapement h y) ∂μ := by simp [escapement]
    _ = ∫ y, y ∂μ - ∫ y, escapement h y ∂μ := integral_sub hY hu
    _ = ∫ y, meanReturn ν f (escapement h y) ∂μ - ∫ y, escapement h y ∂μ := by rw [hF]
    _ = ∫ y, equilibriumYield ν f (escapement h y) ∂μ := (integral_sub hFi hu).symm

-- When the escapement is almost surely `w`, the next return is `w f(w, ξ)`.
private theorem integral_eq_of_escapement_ae_eq [IsProbabilityMeasure ν]
    (hμ : IsStationaryLaw ν f h μ) {w : ℝ} (hu : ∀ᵐ y ∂μ, escapement h y = w) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g μ) :
    ∫ y, g y ∂μ = ∫ ξ, g (w * f w ξ) ∂ν := by
  have := hμ.1
  rw [integral_comp_harvestStep hμ hg]
  have he : (fun p : ℝ × Ξ => g (harvestStep f h p.1 p.2)) =ᵐ[μ.prod ν]
      fun p => g (w * f w p.2) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu] with p hp
    simp only [harvestStep, hp]
  rw [integral_congr_ae he]
  exact (integral_fun_snd (fun ξ => g (w * f w ξ))).trans (by simp)

-- When the escapement is almost surely `w > 0` and the returns are at least `w`, growth from `w`
-- never falls below `1`.
private theorem isSelfSustaining_of_escapement_ae_eq [IsProbabilityMeasure ν]
    (hμ : IsStationaryLaw ν f h μ) {w : ℝ}
    (hw : 0 < w) (hu : ∀ᵐ y ∂μ, escapement h y = w) (hge : ∀ᵐ y ∂μ, w ≤ y) :
    IsSelfSustaining ν f w := by
  obtain ⟨hprob, hφ, hmap⟩ := hμ
  have h0 : μ (Iio w) = 0 := by
    rw [ae_iff] at hge
    simp only [not_le] at hge
    exact hge
  have hA : μ {y | escapement h y = w} = 1 := by
    rw [measure_congr (ae_eq_univ.2 (by rw [ae_iff] at hu; simpa only [compl_ofPred] using hu))]
    exact measure_univ
  have hsub : {y | escapement h y = w} ×ˢ {ξ | f w ξ < 1} ⊆
      (fun p : ℝ × Ξ => harvestStep f h p.1 p.2) ⁻¹' Iio w := by
    rintro ⟨y, ξ⟩ ⟨hy, hξ⟩
    simp only [mem_ofPred_eq] at hy hξ
    simp only [mem_preimage, mem_Iio, harvestStep, hy]
    nlinarith
  have hle := measure_mono (μ := μ.prod ν) hsub
  rw [Measure.prod_prod, hA, one_mul, ← Measure.map_apply_of_aemeasurable hφ measurableSet_Iio,
    hmap, h0] at hle
  rw [IsSelfSustaining, ae_iff]
  simpa only [not_le] using nonpos_iff_eq_zero.1 hle

/-! ### Item 1: the deterministic maximum sustainable yield bounds the expected yield -/

private theorem integral_harvest_le [IsProbabilityMeasure ν] (hμ : IsStationaryLaw ν f h μ)
    (hadm : IsAdmissiblePolicy h) (hμ0 : ∀ᵐ y ∂μ, 0 ≤ y) (hY : Integrable (fun y => y) μ)
    (hh : Integrable h μ) {x₁ : ℝ}
    (hx₁ : ∀ x, 0 ≤ x → equilibriumYield ν f x ≤ equilibriumYield ν f x₁) :
    ∫ y, h y ∂μ ≤ equilibriumYield ν f x₁ := by
  have := hμ.1
  obtain ⟨hGi, hG⟩ := integral_harvest_eq hμ hY hh
  have hu : ∀ᵐ y ∂μ, 0 ≤ escapement h y :=
    hμ0.mono fun y hy => sub_nonneg.2 (hadm y hy).2
  rw [hG]
  calc ∫ y, equilibriumYield ν f (escapement h y) ∂μ ≤ ∫ _y, equilibriumYield ν f x₁ ∂μ :=
        integral_mono_ae hGi (integrable_const _) (hu.mono fun y hy => hx₁ _ hy)
    _ = equilibriumYield ν f x₁ := by simp

private theorem eq_case [IsProbabilityMeasure ν] (hμ : IsStationaryLaw ν f h μ)
    (hadm : IsAdmissiblePolicy h) (hμ0 : ∀ᵐ y ∂μ, 0 ≤ y) (hY : Integrable (fun y => y) μ)
    (hh : Integrable h μ) {x₁ : ℝ} (hx₁0 : 0 < x₁)
    (hx₁ : ∀ x, 0 ≤ x → x ≠ x₁ → equilibriumYield ν f x < equilibriumYield ν f x₁)
    (heq : ∫ y, h y ∂μ = equilibriumYield ν f x₁) :
    (∀ᵐ y ∂μ, x₁ ≤ y) ∧ (∀ᵐ y ∂μ, h y = thresholdHarvest x₁ y) ∧ IsSelfSustaining ν f x₁ := by
  have := hμ.1
  obtain ⟨hGi, hG⟩ := integral_harvest_eq hμ hY hh
  have hu0 : ∀ᵐ y ∂μ, 0 ≤ escapement h y :=
    hμ0.mono fun y hy => sub_nonneg.2 (hadm y hy).2
  have hle (x : ℝ) (hx : 0 ≤ x) : equilibriumYield ν f x ≤ equilibriumYield ν f x₁ := by
    rcases eq_or_ne x x₁ with rfl | hne
    · exact le_rfl
    · exact (hx₁ x hx hne).le
  have hnn : 0 ≤ᵐ[μ] fun y => equilibriumYield ν f x₁ - equilibriumYield ν f (escapement h y) :=
    hu0.mono fun y hy => sub_nonneg.2 (hle _ hy)
  have hzero : ∫ y, (equilibriumYield ν f x₁ - equilibriumYield ν f (escapement h y)) ∂μ = 0 := by
    rw [integral_sub (integrable_const _) hGi, ← hG, heq]
    simp
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn ((integrable_const _).sub hGi)).1 hzero
  -- The escapement is almost surely `x₁`.
  have hu : ∀ᵐ y ∂μ, escapement h y = x₁ := by
    filter_upwards [hae, hu0] with y hy hy0
    by_contra hne
    have hlt := hx₁ _ hy0 hne
    simp only [Pi.zero_apply] at hy
    linarith
  -- So the returns are at least `x₁` and the policy harvests the excess over `x₁`.
  have hge : ∀ᵐ y ∂μ, x₁ ≤ y := by
    filter_upwards [hu, hμ0] with y hy hy0
    have := (hadm y hy0).1
    simp only [escapement] at hy
    linarith
  refine ⟨hge, ?_, isSelfSustaining_of_escapement_ae_eq hμ hx₁0 hu hge⟩
  filter_upwards [hu, hge] with y hy hy1
  simp only [escapement] at hy
  rw [thresholdHarvest, max_eq_left (by linarith)]
  linarith

/-! ### Item 2: constant-effort harvesting -/

-- Strict Jensen inequality at an interior mean for a strictly concave function on `[0, ∞)`, with
-- no continuity at `0`: off the mean, the graph lies strictly below a line through the mean.
private theorem integral_lt_of_strictConcaveOn_Ici [IsProbabilityMeasure μ] {F X : ℝ → ℝ}
    (hF : StrictConcaveOn ℝ (Ici 0) F) (hX0 : ∀ᵐ y ∂μ, 0 ≤ X y) (hXi : Integrable X μ)
    (hFi : Integrable (fun y => F (X y)) μ) (hnc : ¬ ∃ c, ∀ᵐ y ∂μ, X y = c) :
    ∫ y, F (X y) ∂μ < F (∫ y, X y ∂μ) := by
  set m := ∫ y, X y ∂μ with hm
  -- The mean is positive: a mean of `0` would make `X = 0` almost surely.
  have hm0 : 0 < m := by
    rcases (integral_nonneg_of_ae hX0).lt_or_eq with h | h
    · exact h
    · exact absurd ⟨0, (integral_eq_zero_iff_of_nonneg_ae hX0 hXi).1 h.symm⟩ hnc
  have hmS : m ∈ Ici (0 : ℝ) := mem_Ici.2 hm0.le
  -- The slope `s` of the line: the supremum of the slopes of the secants from `m` to the right.
  have hbdd : BddAbove ((fun z => (F z - F m) / (z - m)) '' Ioi m) := by
    refine ⟨(F (m / 2) - F m) / (m / 2 - m), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (hF.secant_strict_mono hmS (mem_Ici.2 (by positivity))
      (mem_Ici.2 (hm0.le.trans (mem_Ioi.1 hz).le)) (by linarith) (mem_Ioi.1 hz).ne'
      (by linarith [mem_Ioi.1 hz])).le
  set s := sSup ((fun z => (F z - F m) / (z - m)) '' Ioi m)
  have hline (x : ℝ) (hx : 0 ≤ x) (hxm : x ≠ m) : F x < F m + s * (x - m) := by
    rcases hxm.lt_or_gt with hlt | hgt
    · have hx' : (x + m) / 2 ∈ Ici (0 : ℝ) := mem_Ici.2 (by positivity)
      have h1 := hF.secant_strict_mono hmS (mem_Ici.2 hx) hx' hlt.ne (by linarith)
        (by linarith)
      have h2 : s ≤ (F ((x + m) / 2) - F m) / ((x + m) / 2 - m) := by
        refine csSup_le ⟨_, ⟨m + 1, mem_Ioi.2 (by linarith), rfl⟩⟩ ?_
        rintro _ ⟨z, hz, rfl⟩
        exact (hF.secant_strict_mono hmS hx' (mem_Ici.2 (hm0.le.trans (mem_Ioi.1 hz).le))
          (by linarith) (mem_Ioi.1 hz).ne' (by linarith [mem_Ioi.1 hz])).le
      have h3 := h2.trans_lt h1
      rw [lt_div_iff_of_neg (by linarith)] at h3
      linarith
    · have hz' : (m + x) / 2 ∈ Ici (0 : ℝ) := mem_Ici.2 (by positivity)
      have h1 := hF.secant_strict_mono hmS hz' (mem_Ici.2 hx) (by linarith) hgt.ne'
        (by linarith)
      have h2 : (F ((m + x) / 2) - F m) / ((m + x) / 2 - m) ≤ s :=
        le_csSup hbdd ⟨(m + x) / 2, mem_Ioi.2 (by linarith), rfl⟩
      have h3 := h1.trans_le h2
      rw [div_lt_iff₀ (by linarith)] at h3
      linarith
  -- Integrating the gap between the line and the graph.
  have hLi : Integrable (fun y => F m + s * (X y - m)) μ :=
    (integrable_const _).add ((hXi.sub (integrable_const _)).const_mul _)
  have hg0 : 0 ≤ᵐ[μ] fun y => F m + s * (X y - m) - F (X y) := by
    filter_upwards [hX0] with y hy
    rcases eq_or_ne (X y) m with h | h
    · simp [h]
    · exact (sub_pos.2 (hline _ hy h)).le
  have hpos : 0 < ∫ y, (F m + s * (X y - m) - F (X y)) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg_ae hg0 (hLi.sub hFi), pos_iff_ne_zero]
    intro h0
    refine hnc ⟨m, ?_⟩
    have hae : ∀ᵐ y ∂μ, F m + s * (X y - m) - F (X y) = 0 := by
      rw [ae_iff]
      simpa [Function.support] using h0
    filter_upwards [hae, hX0] with y hy hy0
    by_contra hne
    linarith [hline _ hy0 hne]
  have hlin : ∫ y, (F m + s * (X y - m)) ∂μ = F m := by
    have he : (fun y => F m + s * (X y - m)) = fun y => (F m - s * m) + s * X y := by
      funext y
      ring
    rw [he, integral_add (integrable_const _) (hXi.const_mul s), integral_const,
      integral_const_mul, ← hm]
    simp only [probReal_univ, one_smul]
    ring
  rw [integral_sub hLi hFi, hlin] at hpos
  linarith

private theorem constantEffort_lt [IsProbabilityMeasure ν] {θ ŷ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hμ : IsStationaryLaw ν f (fun y => θ * y) μ) (hμ0 : ∀ᵐ y ∂μ, 0 ≤ y)
    (hY : Integrable (fun y => y) μ) (hnd : ¬ ∃ c, ∀ᵐ y ∂μ, y = c)
    (hconc : StrictConcaveOn ℝ (Ici 0) (meanReturn ν f)) (hŷ : 0 < ŷ)
    (hŷeq : ŷ = meanReturn ν f ((1 - θ) * ŷ)) :
    ∫ y, θ * y ∂μ < θ * ŷ := by
  have := hμ.1
  obtain ⟨hFi, hF⟩ := integral_id_eq hμ hY
  have hesc : (fun y => escapement (fun y => θ * y) y) = fun y => (1 - θ) * y := by
    funext y
    simp only [escapement]
    ring
  simp only [hesc] at hFi hF
  have hX0 : ∀ᵐ y ∂μ, 0 ≤ (1 - θ) * y := hμ0.mono fun y hy => mul_nonneg (by linarith) hy
  have hXi : Integrable (fun y => (1 - θ) * y) μ := hY.const_mul _
  have hF0 : meanReturn ν f 0 = 0 := by simp [meanReturn]
  set m := ∫ y, y ∂μ with hm
  have hm0 : 0 ≤ m := integral_nonneg_of_ae hμ0
  have hnc : ¬ ∃ c, ∀ᵐ y ∂μ, (1 - θ) * y = c := by
    rintro ⟨c, hc⟩
    refine hnd ⟨c / (1 - θ), hc.mono fun y hy => ?_⟩
    rw [eq_div_iff (by linarith), ← hy]
    ring
  have hlt := integral_lt_of_strictConcaveOn_Ici hconc hX0 hXi hFi hnc
  · rw [integral_const_mul, ← hF, ← hm] at hlt
    -- `hlt : m < F((1 - θ) m)`; the concavity of `F` with `F 0 = 0` forces `m < ŷ`.
    have hmŷ : m < ŷ := by
      by_contra hge
      rw [not_lt] at hge
      rcases hge.lt_or_eq with hgt | heq'
      · have hmpos : 0 < m := hŷ.trans hgt
        have ht0 : 0 ≤ ŷ / m := div_nonneg hŷ.le hmpos.le
        have ht1 : ŷ / m ≤ 1 := (div_le_one hmpos).2 hgt.le
        have hc := hconc.concaveOn.2 (mem_Ici.2 le_rfl)
          (mem_Ici.2 (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - θ) hm0)) (sub_nonneg.2 ht1) ht0
          (by ring)
        simp only [smul_eq_mul, mul_zero, zero_add, hF0] at hc
        have hpt : ŷ / m * ((1 - θ) * m) = (1 - θ) * ŷ := by
          field_simp
        rw [hpt, ← hŷeq] at hc
        have : ŷ / m * m < ŷ / m * meanReturn ν f ((1 - θ) * m) :=
          mul_lt_mul_of_pos_left hlt (div_pos hŷ hmpos)
        rw [div_mul_cancel₀ _ hmpos.ne'] at this
        linarith
      · rw [← heq', ← hŷeq] at hlt
        exact lt_irrefl _ hlt
    calc ∫ y, θ * y ∂μ = θ * m := integral_const_mul _ _
      _ < θ * ŷ := mul_lt_mul_of_pos_left hmŷ hθ0

/-! ### Item 3: threshold harvesting -/

-- The threshold policy leaves `min y w`.
private theorem escapement_thresholdHarvest (w y : ℝ) :
    escapement (thresholdHarvest w) y = min y w := by
  unfold escapement thresholdHarvest
  rcases le_total y w with h | h
  · rw [max_eq_right (sub_nonpos.2 h), min_eq_left h, sub_zero]
  · rw [max_eq_left (sub_nonneg.2 h), min_eq_right h, sub_sub_cancel]

private theorem thresholdHarvest_moments [IsProbabilityMeasure ν] {w : ℝ} (hw : 0 ≤ w)
    (hμ : IsStationaryLaw ν f (thresholdHarvest w) μ) (hsupp : ∀ᵐ y ∂μ, w ≤ y)
    (hss : IsSelfSustaining ν f w) (hf : Integrable (f w) ν)
    (hf2 : Integrable (fun ξ => f w ξ ^ 2) ν) :
    ∫ y, thresholdHarvest w y ∂μ = equilibriumYield ν f w ∧
      ∫ y, thresholdHarvest w y ^ 2 ∂μ - (∫ y, thresholdHarvest w y ∂μ) ^ 2 =
        w ^ 2 * (∫ ξ, f w ξ ^ 2 ∂ν - meanGrowth ν f w ^ 2) := by
  have hu : ∀ᵐ y ∂μ, escapement (thresholdHarvest w) y = w :=
    hsupp.mono fun y hy => by rw [escapement_thresholdHarvest, min_eq_right hy]
  have hc : Continuous (thresholdHarvest w) := (continuous_id.sub continuous_const).max
    continuous_const
  have h1 := integral_eq_of_escapement_ae_eq hμ hu hc.aestronglyMeasurable
  have h2 := integral_eq_of_escapement_ae_eq (g := fun y => thresholdHarvest w y ^ 2) hμ hu
    (hc.pow 2).aestronglyMeasurable
  have hval : ∀ᵐ ξ ∂ν, thresholdHarvest w (w * f w ξ) = w * f w ξ - w :=
    hss.mono fun ξ hξ => by
      rw [thresholdHarvest, max_eq_left]
      nlinarith
  have hmean : ∫ y, thresholdHarvest w y ∂μ = equilibriumYield ν f w := by
    rw [h1, integral_congr_ae hval, integral_sub (hf.const_mul w) (integrable_const w),
      integral_const_mul]
    simp [equilibriumYield, meanReturn, meanGrowth]
  refine ⟨hmean, ?_⟩
  have hval2 : (fun ξ => thresholdHarvest w (w * f w ξ) ^ 2) =ᵐ[ν]
      fun ξ => w ^ 2 * f w ξ ^ 2 - 2 * w ^ 2 * f w ξ + w ^ 2 :=
    hval.mono fun ξ hξ => by
      simp only [hξ]
      ring
  have hA : Integrable (fun ξ => w ^ 2 * f w ξ ^ 2 - 2 * w ^ 2 * f w ξ) ν :=
    (hf2.const_mul _).sub (hf.const_mul _)
  have e1 : ∫ ξ, (w ^ 2 * f w ξ ^ 2 - 2 * w ^ 2 * f w ξ + w ^ 2) ∂ν =
      w ^ 2 * ∫ ξ, f w ξ ^ 2 ∂ν - 2 * w ^ 2 * ∫ ξ, f w ξ ∂ν + w ^ 2 := by
    rw [integral_add hA (integrable_const _), integral_sub (hf2.const_mul _) (hf.const_mul _),
      integral_const_mul, integral_const_mul]
    simp
  rw [hmean, h2, integral_congr_ae hval2, e1]
  simp only [equilibriumYield, meanReturn, meanGrowth]
  ring

-- The yield of threshold harvesting at `w > 0` has positive variance unless the growth factor at
-- `w` is almost surely constant.
private theorem variance_pos [IsProbabilityMeasure ν] {w : ℝ} (hw : 0 < w)
    (hf : Integrable (f w) ν) (hf2 : Integrable (fun ξ => f w ξ ^ 2) ν)
    (hnc : ¬ ∃ c, ∀ᵐ ξ ∂ν, f w ξ = c) :
    0 < w ^ 2 * (∫ ξ, f w ξ ^ 2 ∂ν - meanGrowth ν f w ^ 2) := by
  have hX : MemLp (f w) 2 ν := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hf2
  have hvar : ProbabilityTheory.variance (f w) ν =
      ∫ ξ, f w ξ ^ 2 ∂ν - meanGrowth ν f w ^ 2 := by
    rw [ProbabilityTheory.variance_eq_sub hX]
    rfl
  have hpos : 0 < ProbabilityTheory.variance (f w) ν :=
    (ProbabilityTheory.variance_nonneg _ _).lt_of_ne fun h0 =>
      hnc ⟨_, ProbabilityTheory.ae_eq_integral_of_variance_eq_zero hX h0.symm⟩
  rw [← hvar]
  positivity

-- A stationary law of the threshold policy at `w > 0` that lives on `[w, ∞)` makes `w`
-- self-sustaining.
private theorem isSelfSustaining_of_threshold [IsProbabilityMeasure ν] {w : ℝ} (hw : 0 < w)
    (hμ : IsStationaryLaw ν f (thresholdHarvest w) μ) (hge : ∀ᵐ y ∂μ, w ≤ y) :
    IsSelfSustaining ν f w :=
  isSelfSustaining_of_escapement_ae_eq hμ hw
    (hge.mono fun y hy => by rw [escapement_thresholdHarvest, min_eq_right hy]) hge

private theorem thresholdHarvest_gt [IsProbabilityMeasure ν] {w rs x₀ : ℝ} (hw : 0 < w)
    (hμ : IsStationaryLaw ν f (thresholdHarvest w) μ) (hY : Integrable (fun y => y) μ)
    (hrs : IsGreatest {x | IsSelfSustaining ν f x} rs) (hsupp : ∀ᵐ y ∂μ, rs ≤ y)
    (hns : ¬ IsSelfSustaining ν f w) (hall : ∀ x ∈ Icc 0 rs, IsSelfSustaining ν f x)
    (hx₀ : IsSelfSustaining ν f x₀) (hanti : StrictAntiOn (equilibriumYield ν f) (Ici x₀)) :
    equilibriumYield ν f w < ∫ y, thresholdHarvest w y ∂μ := by
  have := hμ.1
  have hrsw : rs < w := by
    by_contra hle
    exact hns (hall w ⟨hw.le, not_lt.1 hle⟩)
  have hx₀rs : x₀ ≤ rs := hrs.2 hx₀
  -- Returns below `w` have positive probability, since `w` is not self-sustaining.
  have hpos : μ (Iio w) ≠ 0 := by
    intro h0
    have hge : ∀ᵐ y ∂μ, w ≤ y := by
      rw [ae_iff]
      simp only [not_le]
      exact h0
    exact hns (isSelfSustaining_of_threshold hw hμ hge)
  have hh : Integrable (thresholdHarvest w) μ := (hY.sub (integrable_const w)).pos_part
  obtain ⟨hGi, hG⟩ := integral_harvest_eq hμ hY hh
  -- Above `r_s` the equilibrium yield of the escapement is at least `Ḡ(w)`, strictly below `w`.
  have hgap (y : ℝ) (hy : rs ≤ y) :
      0 ≤ equilibriumYield ν f (escapement (thresholdHarvest w) y) - equilibriumYield ν f w ∧
        (y < w → 0 < equilibriumYield ν f (escapement (thresholdHarvest w) y) -
          equilibriumYield ν f w) := by
    rw [escapement_thresholdHarvest]
    rcases lt_or_ge y w with hyw | hwy
    · rw [min_eq_left hyw.le]
      have := hanti (mem_Ici.2 (hx₀rs.trans hy)) (mem_Ici.2 (hx₀rs.trans hrsw.le)) hyw
      exact ⟨by linarith, fun _ => by linarith⟩
    · rw [min_eq_right hwy, sub_self]
      exact ⟨le_rfl, fun hlt => absurd hlt (not_lt.2 hwy)⟩
  have hnn : 0 ≤ᵐ[μ] fun y =>
      equilibriumYield ν f (escapement (thresholdHarvest w) y) - equilibriumYield ν f w :=
    hsupp.mono fun y hy => (hgap y hy).1
  have hsupp' : μ (Iio rs) = 0 := by
    rw [ae_iff] at hsupp
    simp only [not_le] at hsupp
    exact hsupp
  have hint : Integrable (fun y =>
      equilibriumYield ν f (escapement (thresholdHarvest w) y) - equilibriumYield ν f w) μ :=
    hGi.sub (integrable_const _)
  have hpos' : 0 < ∫ y, (equilibriumYield ν f (escapement (thresholdHarvest w) y) -
      equilibriumYield ν f w) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg_ae hnn hint]
    refine lt_of_lt_of_le (pos_iff_ne_zero.2 hpos) ?_
    calc μ (Iio w) ≤ μ (Function.support fun y =>
          equilibriumYield ν f (escapement (thresholdHarvest w) y) - equilibriumYield ν f w) +
          μ (Iio rs) := by
          refine (measure_mono fun y hy => ?_).trans (measure_union_le _ _)
          rcases lt_or_ge y rs with hyr | hyr
          · exact Or.inr hyr
          · exact Or.inl ((hgap y hyr).2 hy).ne'
      _ = _ := by rw [hsupp', add_zero]
  rw [integral_sub hGi (integrable_const _), integral_const] at hpos'
  simp only [probReal_univ, one_smul, sub_pos] at hpos'
  rw [hG]
  exact hpos'

/-! ### The theorem -/

/-- **Environmental noise cannot raise the expected steady-state harvest above the deterministic
MSY.** Let a population with return $Y_t$ be harvested by a stationary policy $h$, with escapement
$u(y) = y - h(y)$, and then reproduce in an environment $\xi_{t+1}$ drawn independently each year
from a law $\nu$: $Y_{t+1} = u(Y_t) f(u(Y_t), \xi_{t+1})$. Write $\bar f(x) = \mathbb{E} f(x, \xi)$
(read as $0$ when $f(x, \xi)$ is not integrable), $\bar F(x) = x \bar f(x)$ and
$\bar G(x) = \bar F(x) - x$ for the averaged model, whose deterministic maximum sustainable yield is
$M_{\det} = \max_{x \ge 0} \bar G(x) = \bar G(x_1)$. Call a level $x$ self-sustaining if
$\mathbb{P}(f(x, \xi) \ge 1) = 1$, and let $\mu$ be a stationary law of the return
(`IsStationaryLaw`): if $Y$ has law $\mu$ and $\xi$, independent of $Y$, has law $\nu$, then
$u(Y) f(u(Y), \xi)$ has law $\mu$. The mean harvest under $\mu$, $\mathbb{E} h(Y) = \int h \, d\mu$,
is the expected steady-state yield. Items 1 and 2 take the returns to be nonnegative. Items 1, 2
and the second part of item 3 take $\mathbb{E} Y$ to be finite, item 1 also $\mathbb{E} h(Y)$; the
first part of item 3 takes $\mathbb{E} f(w, \xi)$ and $\mathbb{E} f(w, \xi)^2$ to be finite.

1. For every policy with $0 \le h(y) \le y$ for $y \ge 0$, $\mathbb{E} h(Y) \le M_{\det}$. If
   $x_1 > 0$ is the only maximiser of $\bar G$ on $[0, \infty)$ and $\mathbb{E} h(Y) = M_{\det}$,
   then almost surely $Y \ge x_1$ and $h(Y) = (Y - x_1)^+$, so that on the stationary return $h$
   agrees with the threshold policy with threshold $x_1$, and $x_1$ is self-sustaining.
2. (Constant effort.) If $\bar F$ is strictly concave on $[0, \infty)$,
   $0 < \theta < 1$, $\mu$ is a stationary law for $h_\theta(y) = \theta y$ under which $Y$ is not
   almost surely constant, and $\hat y_\theta > 0$ is an equilibrium return of the averaged model
   under the same policy, $\hat y_\theta = \bar F((1 - \theta) \hat y_\theta)$, then
   $\mathbb{E} h_\theta(Y) < \theta \hat y_\theta$, the deterministic yield of the policy.
3. (Threshold harvesting.) Let $h_w(y) = (y - w)^+$. If $w \ge 0$ is self-sustaining and $\mu$ is a
   stationary law for $h_w$ that lives on $[w, \infty)$, then $\mathbb{E} h_w(Y) = \bar G(w)$, and
   $\mathbb{E}[h_w(Y)^2] - (\mathbb{E} h_w(Y))^2 = w^2 \, \mathbb{E}[f(w, \xi)^2 - \bar f(w)^2]$,
   which is positive when $w > 0$ unless $f(w, \xi)$ is almost surely constant (derived here).
   (For $w > 0$ the other hypotheses already make $w$ self-sustaining; derived here.) If instead
   $w > 0$ is not self-sustaining, $r_s$ is the largest self-sustaining level, every level in
   $[0, r_s]$ is self-sustaining, $\bar G$ is strictly decreasing on $[x_0, \infty)$ for a
   self-sustaining level $x_0$, and $\mu$ is a stationary law for $h_w$ that lives on
   $[r_s, \infty)$, then $\mathbb{E} h_w(Y) > \bar G(w)$. The condition on $\bar G$ holds when
   $\bar G$ is unimodal, strictly increasing up to its maximum at $x_0$ and strictly decreasing
   after it.

Source: [A. Hening, *Coexistence, extinction, and optimal harvesting in discrete-time stochastic
population models* (§3.1, Theorem 3.1 and its proof, pp. 12–13; §3.2, Theorem 3.2 and its proof,
pp. 14–15; §3.3, Propositions 3.1 and 3.2 and their proofs, and the remark after Proposition 3.1,
pp. 16–17)][hening2019coexistence]. The remark after Proposition 3.1 says that the noise raises the
yield's variance, as the opening of §3 does (p. 10); the positivity of the variance in item 3 for
$w > 0$, which the ATLAS roadmap page *Environmental noise cannot raise the expected steady-state
harvest above the deterministic MSY* states without the condition $w > 0$, is proved here. The
source states these results for the limit law of the return, under its standing assumptions: an
independent, identically distributed environment in a Polish space and a growth factor that is
continuous in $x$, measurable and strictly positive ((A1)–(A2), p. 5), an escapement as in its
Assumption 2.1 (p. 9), and persistence (3.2) (p. 10). Theorem 3.1's first condition for equality
concerns the unharvested dynamics; item 1 concludes instead that the return is at least $x_1$ almost
surely, which follows from the step of its proof that equality forces the escapement to equal $x_1$
almost surely (p. 12). The source does not prove that the limit law lives on $[w, \infty)$ in
Proposition 3.1 or on $[r_s, \infty)$ in Proposition 3.2: the proof of Proposition 3.1 uses the
first and the proof of Proposition 3.2 states the second; here both are hypotheses. Theorem 3.2 asks
that the dynamics not be purely deterministic, and its proof uses that $Y$ is not almost surely
constant, which is the hypothesis here. -/
theorem expected_yield_le_deterministic_msy [IsProbabilityMeasure ν] (f : ℝ → Ξ → ℝ) :
    (∀ (h : ℝ → ℝ) (μ : Measure ℝ) (x₁ : ℝ), IsStationaryLaw ν f h μ → IsAdmissiblePolicy h →
      (∀ᵐ y ∂μ, 0 ≤ y) → Integrable (fun y => y) μ → Integrable h μ →
      (∀ x, 0 ≤ x → equilibriumYield ν f x ≤ equilibriumYield ν f x₁) →
      ∫ y, h y ∂μ ≤ equilibriumYield ν f x₁ ∧
        (0 < x₁ → (∀ x, 0 ≤ x → x ≠ x₁ → equilibriumYield ν f x < equilibriumYield ν f x₁) →
          ∫ y, h y ∂μ = equilibriumYield ν f x₁ →
          (∀ᵐ y ∂μ, x₁ ≤ y) ∧ (∀ᵐ y ∂μ, h y = thresholdHarvest x₁ y) ∧
            IsSelfSustaining ν f x₁)) ∧
    (∀ (θ ŷ : ℝ) (μ : Measure ℝ), 0 < θ → θ < 1 → IsStationaryLaw ν f (fun y => θ * y) μ →
      (∀ᵐ y ∂μ, 0 ≤ y) → Integrable (fun y => y) μ → (¬ ∃ c, ∀ᵐ y ∂μ, y = c) →
      StrictConcaveOn ℝ (Ici 0) (meanReturn ν f) → 0 < ŷ → ŷ = meanReturn ν f ((1 - θ) * ŷ) →
      ∫ y, θ * y ∂μ < θ * ŷ) ∧
    (∀ (w : ℝ) (μ : Measure ℝ), 0 ≤ w → IsStationaryLaw ν f (thresholdHarvest w) μ →
      (∀ᵐ y ∂μ, w ≤ y) → IsSelfSustaining ν f w → Integrable (f w) ν →
      Integrable (fun ξ => f w ξ ^ 2) ν →
      ∫ y, thresholdHarvest w y ∂μ = equilibriumYield ν f w ∧
        ∫ y, thresholdHarvest w y ^ 2 ∂μ - (∫ y, thresholdHarvest w y ∂μ) ^ 2 =
          w ^ 2 * (∫ ξ, f w ξ ^ 2 ∂ν - meanGrowth ν f w ^ 2) ∧
        (0 < w → (¬ ∃ c, ∀ᵐ ξ ∂ν, f w ξ = c) →
          0 < w ^ 2 * (∫ ξ, f w ξ ^ 2 ∂ν - meanGrowth ν f w ^ 2))) ∧
    (∀ (w rs x₀ : ℝ) (μ : Measure ℝ), 0 < w → IsStationaryLaw ν f (thresholdHarvest w) μ →
      Integrable (fun y => y) μ → IsGreatest {x | IsSelfSustaining ν f x} rs →
      (∀ᵐ y ∂μ, rs ≤ y) → ¬ IsSelfSustaining ν f w →
      (∀ x ∈ Icc 0 rs, IsSelfSustaining ν f x) → IsSelfSustaining ν f x₀ →
      StrictAntiOn (equilibriumYield ν f) (Ici x₀) →
      equilibriumYield ν f w < ∫ y, thresholdHarvest w y ∂μ) := by
  refine ⟨fun h μ x₁ hμ hadm hμ0 hY hh hx₁ => ⟨integral_harvest_le hμ hadm hμ0 hY hh hx₁,
    fun hx₁0 hx₁' heq => eq_case hμ hadm hμ0 hY hh hx₁0 hx₁' heq⟩,
    fun θ ŷ μ hθ0 hθ1 hμ hμ0 hY hnd hconc hŷ hŷeq =>
      constantEffort_lt hθ0 hθ1 hμ hμ0 hY hnd hconc hŷ hŷeq,
    fun w μ hw hμ hsupp hss hf hf2 => ⟨(thresholdHarvest_moments hw hμ hsupp hss hf hf2).1,
      (thresholdHarvest_moments hw hμ hsupp hss hf hf2).2,
      fun hw0 hnc => variance_pos hw0 hf hf2 hnc⟩,
    fun w rs x₀ μ hw hμ hY hrs hsupp hns hall hx₀ hG =>
      thresholdHarvest_gt hw hμ hY hrs hsupp hns hall hx₀ hG⟩

end Domains.Biology.Ecology.StochasticHarvestMSY
