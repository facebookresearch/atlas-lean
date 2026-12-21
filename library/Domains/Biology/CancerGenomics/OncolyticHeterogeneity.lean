/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.Moments.Tilted

/-!
# Moment-generating-function reduction of a heterogeneous oncolytic virus model

Let $B \subseteq [0, \infty)$ be a measurable set of susceptibilities and $p_0$ an initial
probability density on $B$ whose moment generating function
$M(\lambda) = \int_B e^{\lambda\beta} p_0(\beta)\,d\beta$ is finite at some $\varepsilon > 0$. For a
solution $(x, Y)$ of the heterogeneous oncolytic virus model (`IsSolution`), with uninfected total
$X(t) = \int_B x(t, \beta)\,d\beta$ and an auxiliary $q$ with $\dot q = -Y/(X + Y)$ and $q(0) = 0$,
`mgf_reduction` proves that
$x(t, \beta) = X_0\,p_0(\beta)\,e^{\beta q(t)}\exp\int_0^t (1 - X - Y)\,du$, that the
susceptibility distribution at time $t$ is $p_0(\beta)\,e^{\beta q(t)}/M(q(t))$, that the mean
susceptibility is $E_\beta(t) = (\ln M)'(q(t))$, that $(X, Y, q)$ solve the homogeneous model with
$\beta$ replaced by $(\ln M)'(q)$, and that $\dot E_\beta = \mathrm{Var}_t(\beta)\,\dot q \le 0$.
For the gamma distribution with shape $k > 0$ and rate $s > 0$ shifted to $[\eta, \infty)$,
$\eta \ge 0$, `gamma_reduction` proves that the distribution stays gamma with rate $s - q(t)$, that
$E_\beta(t) = \eta + k/(s - q(t))$, and that, when $Y \ge c > 0$, $q(t) \to -\infty$ and
$E_\beta(t) \to \eta$.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter Topology

namespace Domains.Biology.CancerGenomics.OncolyticHeterogeneity

-- The initial susceptibility distribution: Lebesgue measure on `B` with density `p₀`.
private noncomputable def initMeasure (B : Set ℝ) (p₀ : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict B).withDensity fun β ↦ ENNReal.ofReal (p₀ β)

section Measure

variable {B : Set ℝ} {p₀ : ℝ → ℝ}

-- Integrals against the initial susceptibility distribution are weighted integrals over `B`.
private theorem integral_initMeasure (hB : MeasurableSet B) (hp₀ : ∀ β ∈ B, 0 ≤ p₀ β)
    (hint : IntegrableOn p₀ B) (g : ℝ → ℝ) :
    ∫ β, g β ∂initMeasure B p₀ = ∫ β in B, p₀ β * g β := by
  rw [initMeasure, integral_withDensity_eq_integral_toReal_smul₀
    hint.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun hB fun β hβ ↦ ?_
  simp [ENNReal.toReal_ofReal (hp₀ β hβ)]

-- Integrability against the initial susceptibility distribution.
private theorem integrable_initMeasure_iff (hB : MeasurableSet B) (hp₀ : ∀ β ∈ B, 0 ≤ p₀ β)
    (hint : IntegrableOn p₀ B) (g : ℝ → ℝ) :
    Integrable g (initMeasure B p₀) ↔ IntegrableOn (fun β ↦ p₀ β * g β) B := by
  rw [initMeasure, integrable_withDensity_iff_integrable_smul₀'
    hint.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrableOn_congr_fun (fun β hβ ↦ ?_) hB
  simp [ENNReal.toReal_ofReal (hp₀ β hβ)]

end Measure


/-- **Heterogeneous oncolytic virus model.** Let $\gamma$, $\delta$ and $X_0$ be real numbers, let
$B$ be a set of susceptibilities $\beta$, and let $p_0$ be the initial susceptibility density on
$B$. Let $x(t, \beta)$ be the density of uninfected tumour cells with susceptibility $\beta$ and
$Y(t)$ the amount of virus-infected tumour cells, both rescaled by the carrying capacity, and write
$X(t) = \int_B x(t, \beta)\,d\beta$ and $E_\beta(t) = \int_B \beta\,x(t, \beta)\,d\beta / X(t)$
for the uninfected total and the mean susceptibility. The pair $(x, Y)$ is a solution on
$[0, \infty)$ if $x(0, \beta) = X_0\,p_0(\beta)$ for $\beta \in B$ and, for $t > 0$ and
$\beta \in B$,

$$\partial_t x(t, \beta) = x(t, \beta)\big(1 - (X + Y)\big) - \beta\,x(t, \beta)\,\frac{Y}{X + Y},
\qquad \dot Y = \gamma Y\big(1 - (X + Y)\big) + E_\beta(t)\,\frac{XY}{X + Y} - \delta Y,$$

where $\gamma$ is the relative growth rate of infected cells and $\delta$ the virus-induced death
rate. A solution is required to have $x(\cdot, \beta)$, $X$ and $Y$ continuous on $[0, \infty)$,
and $X$ and $Y$ positive there; these regularity and positivity requirements are ours.

Source: as defined on the repository page
[Moment-generating-function reduction of a heterogeneous oncolytic virus model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/population-dynamics/structured-population-models-and-demography/phenotype-structured-population-models/parametrically-heterogeneous-population-models/moment-generating-function-reduction-of-a-heterogeneous-oncolytic-virus-model.md),
which credits [G. P. Karev, A. S. Novozhilov and E. V. Koonin, *Mathematical modeling of tumor
therapy with oncolytic viruses: effects of parametric heterogeneity on cell dynamics* (sections on
the homogeneous model (equations (1)–(2)) and the inhomogeneous model (equations (3)–(6),
gamma-distributed initial susceptibility))][karev2006mathematical] (not read; unverified) -/
structure IsSolution (γ δ X₀ : ℝ) (B : Set ℝ) (p₀ : ℝ → ℝ) (x : ℝ → ℝ → ℝ) (Y : ℝ → ℝ) :
    Prop where
  /-- The initial density is $X_0$ times the initial susceptibility density. -/
  init : ∀ β ∈ B, x 0 β = X₀ * p₀ β
  /-- Each susceptibility class evolves continuously on $[0, \infty)$. -/
  continuousOn_x : ∀ β ∈ B, ContinuousOn (fun t ↦ x t β) (Ici 0)
  /-- The equation for the uninfected density of each susceptibility class. -/
  hasDerivAt_x : ∀ β ∈ B, ∀ t > 0, HasDerivAt (fun t ↦ x t β)
    (x t β * (1 - ((∫ b in B, x t b) + Y t)) -
      β * x t β * (Y t / ((∫ b in B, x t b) + Y t))) t
  /-- The uninfected total is continuous on $[0, \infty)$. -/
  continuousOn_X : ContinuousOn (fun t ↦ ∫ b in B, x t b) (Ici 0)
  /-- The infected population is continuous on $[0, \infty)$. -/
  continuousOn_Y : ContinuousOn Y (Ici 0)
  /-- The equation for the infected population, driven by the mean susceptibility. -/
  hasDerivAt_Y : ∀ t > 0, HasDerivAt Y
    (γ * Y t * (1 - ((∫ b in B, x t b) + Y t)) +
      (∫ b in B, b * x t b) / (∫ b in B, x t b) *
        ((∫ b in B, x t b) * Y t / ((∫ b in B, x t b) + Y t)) - δ * Y t) t
  /-- The uninfected total is positive on $[0, \infty)$. -/
  pos_X : ∀ t ≥ 0, 0 < ∫ b in B, x t b
  /-- The infected population is positive on $[0, \infty)$. -/
  pos_Y : ∀ t ≥ 0, 0 < Y t

variable {γ δ X₀ : ℝ} {B : Set ℝ} {p₀ : ℝ → ℝ} {x : ℝ → ℝ → ℝ} {Y q : ℝ → ℝ}

-- Each susceptibility class grows by the common factor `exp ∫ (1 - X - Y)` times `exp (β q)`.
private theorem closed_form (hsol : IsSolution γ δ X₀ B p₀ x Y) (hq0 : q 0 = 0)
    (hqc : ContinuousOn q (Ici 0))
    (hq : ∀ t > 0, HasDerivAt q (-(Y t / ((∫ b in B, x t b) + Y t))) t) {β : ℝ} (hβ : β ∈ B)
    {t : ℝ} (ht : 0 ≤ t) :
    x t β = X₀ * p₀ β * exp (β * q t) *
      exp (∫ s in (0 : ℝ)..t, (1 - ((∫ b in B, x s b) + Y s))) := by
  set a : ℝ → ℝ := fun s ↦ 1 - ((∫ b in B, x s b) + Y s) with ha
  have hac : ContinuousOn a (Ici 0) :=
    continuousOn_const.sub (hsol.continuousOn_X.add hsol.continuousOn_Y)
  set I : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, a s with hI
  have hIderiv : ∀ u > 0, HasDerivAt I (a u) u := by
    intro u hu
    refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_
    · exact (hac.mono (by
        intro s hs
        rw [uIcc_of_le hu.le] at hs
        exact hs.1)).intervalIntegrable
    · exact (hac.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi u hu
    · exact hac.continuousAt (Ici_mem_nhds hu)
  rcases ht.eq_or_lt with rfl | htpos
  · simp [hsol.init β hβ, hq0]
  set f : ℝ → ℝ := fun u ↦ x u β * exp (-(β * q u)) * exp (-I u) with hf
  have hIc : ContinuousOn I (Icc 0 t) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := t)
      (f := a) ((hac.mono (by
        intro s hs
        rw [uIcc_of_le htpos.le] at hs
        exact hs.1)).integrableOn_compact isCompact_uIcc)
    rwa [uIcc_of_le htpos.le] at this
  have hfc : ContinuousOn f (Icc 0 t) := by
    refine (((hsol.continuousOn_x β hβ).mono Icc_subset_Ici_self).mul ?_).mul ?_
    · exact (continuousOn_const.mul (hqc.mono Icc_subset_Ici_self)).neg.rexp
    · exact hIc.neg.rexp
  have hfd : ∀ u ∈ Ioo 0 t, HasDerivAt f 0 u := by
    intro u hu
    have h1 := hsol.hasDerivAt_x β hβ u hu.1
    have h2 := ((hq u hu.1).const_mul β).neg.exp
    have h3 := (hIderiv u hu.1).neg.exp
    convert (h1.mul h2).mul h3 using 1
    simp only [ha, Pi.mul_apply, Pi.neg_apply]
    ring
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) htpos hfc hfd
  have hft : f t = f 0 := by
    have : f t - f 0 = 0 := by
      have hne : t - 0 ≠ 0 := by linarith
      field_simp at hc'
      linarith
    linarith
  have hf0 : f 0 = X₀ * p₀ β := by simp [hf, hI, hsol.init β hβ, hq0]
  have hxt : x t β = f t * exp (β * q t) * exp (I t) := by
    have e1 : exp (-(β * q t)) * exp (β * q t) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    have e2 : exp (-I t) * exp (I t) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    calc x t β = x t β * (exp (-(β * q t)) * exp (β * q t)) * (exp (-I t) * exp (I t)) := by
          rw [e1, e2]; ring
      _ = f t * exp (β * q t) * exp (I t) := by simp only [hf]; ring
  rw [hxt, hft, hf0]


section Mgf

variable (hB : MeasurableSet B) (hp₀ : ∀ β ∈ B, 0 ≤ p₀ β) (hint : IntegrableOn p₀ B)
include hB hp₀ hint

-- Mathlib's `mgf` of the identity under the initial distribution is the page's `M`.
private theorem mgf_initMeasure (l : ℝ) :
    mgf id (initMeasure B p₀) l = ∫ b in B, exp (l * b) * p₀ b := by
  rw [mgf, integral_initMeasure hB hp₀ hint]
  simp [mul_comm]

-- The moments of the tilted initial distribution as weighted integrals over `B`.
private theorem integral_mul_exp_initMeasure (l : ℝ) (n : ℕ) :
    ∫ b, b ^ n * exp (l * b) ∂initMeasure B p₀ = ∫ b in B, b ^ n * exp (l * b) * p₀ b := by
  rw [integral_initMeasure hB hp₀ hint]
  congr 1 with b
  ring

-- The initial distribution has total mass one, so it is not zero.
private theorem initMeasure_ne_zero (hp₀1 : ∫ b in B, p₀ b = 1) : initMeasure B p₀ ≠ 0 := by
  intro h
  have := integral_initMeasure hB hp₀ hint (fun _ ↦ 1)
  rw [h] at this
  simp only [integral_zero_measure, mul_one] at this
  linarith

-- `M` is finite on `(-∞, ε)`, an open set, so it lies in the interior of its domain.
private theorem Iio_subset_interior (hB0 : B ⊆ Ici 0) {ε : ℝ}
    (hMε : IntegrableOn (fun b ↦ exp (ε * b) * p₀ b) B) :
    Iio ε ⊆ interior (integrableExpSet id (initMeasure B p₀)) := by
  refine interior_maximal (fun l hl ↦ ?_) isOpen_Iio
  have h0 : Integrable (fun b ↦ exp (0 * id b)) (initMeasure B p₀) := by
    rw [integrable_initMeasure_iff hB hp₀ hint]
    simpa using hint
  have hε' : Integrable (fun b ↦ exp (ε * id b)) (initMeasure B p₀) := by
    rw [integrable_initMeasure_iff hB hp₀ hint]
    refine hMε.congr_fun (fun b _ ↦ ?_) hB
    simp [mul_comm]
  rcases le_or_gt 0 l with hl0 | hl0
  · exact integrable_exp_mul_of_le_of_le h0 hε' hl0 (le_of_lt hl)
  · change Integrable (fun b ↦ exp (l * id b)) (initMeasure B p₀)
    rw [integrable_initMeasure_iff hB hp₀ hint]
    refine hint.mono' ?_ ?_
    · exact (hint.aestronglyMeasurable.mul
        (continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
    · refine (ae_restrict_iff' hB).2 (ae_of_all _ fun b hb ↦ ?_)
      have hb0 : 0 ≤ b := hB0 hb
      rw [norm_mul, Real.norm_of_nonneg (hp₀ b hb), Real.norm_of_nonneg (exp_pos _).le]
      have : exp (l * id b) ≤ 1 := by
        rw [exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg hl0.le hb0
      nlinarith [hp₀ b hb]

end Mgf


-- `q` is nonincreasing from `0`.
private theorem q_nonpos (hsol : IsSolution γ δ X₀ B p₀ x Y) (hq0 : q 0 = 0)
    (hqc : ContinuousOn q (Ici 0))
    (hq : ∀ t > 0, HasDerivAt q (-(Y t / ((∫ b in B, x t b) + Y t))) t) {t : ℝ} (ht : 0 ≤ t) :
    q t ≤ 0 := by
  rcases ht.eq_or_lt with rfl | htpos
  · rw [hq0]
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope q _ htpos (hqc.mono Icc_subset_Ici_self)
    (fun u hu ↦ hq u hu.1)
  have hneg : -(Y c / ((∫ b in B, x c b) + Y c)) ≤ 0 := by
    have := hsol.pos_X c hc.1.le
    have := hsol.pos_Y c hc.1.le
    have : 0 ≤ Y c / ((∫ b in B, x c b) + Y c) := by positivity
    linarith
  rw [hc', hq0, sub_zero, sub_zero] at hneg
  exact (div_nonpos_iff.mp hneg).elim (fun h ↦ absurd h.2 (not_le.mpr htpos)) (fun h ↦ h.1)

/-- **Moment-generating-function reduction.** Let $B \subseteq [0, \infty)$ be a measurable set
and $p_0 \ge 0$ a probability density on $B$ whose moment generating function
$M(\lambda) = \int_B e^{\lambda\beta} p_0(\beta)\,d\beta$ is finite at some $\varepsilon > 0$. Let
$(x, Y)$ solve the heterogeneous oncolytic virus model with rates $\gamma$, $\delta$ and initial
size $X_0$: for $t > 0$ and $\beta \in B$, $\partial_t x = x(1 - (X + Y)) - \beta x Y/(X + Y)$ and
$\dot Y = \gamma Y(1 - (X + Y)) + E_\beta XY/(X + Y) - \delta Y$, with
$x(0, \beta) = X_0\,p_0(\beta)$, where $X(t) = \int_B x(t, \beta)\,d\beta$ and
$E_\beta(t) = \int_B \beta\,x(t, \beta)\,d\beta / X(t)$; here $x(\cdot, \beta)$, $X$ and $Y$ are
continuous on $[0, \infty)$ and $X, Y > 0$ there. Write
$\mathrm{Var}_t(\beta) = \int_B \beta^2 x(t, \beta)\,d\beta / X(t) - E_\beta(t)^2$, and let $q$ be
continuous on $[0, \infty)$ with $q(0) = 0$ and $\dot q = -Y/(X + Y)$ for $t > 0$. Then:

- for $t \ge 0$ and $\beta \in B$,
  $x(t, \beta) = X_0\,p_0(\beta)\,e^{\beta q(t)} \exp\int_0^t \big(1 - (X(u) + Y(u))\big)\,du$,
  so the susceptibility distribution at time $t$ is
  $x(t, \beta)/X(t) = p_0(\beta)\,e^{\beta q(t)}/M(q(t))$;
- for $t \ge 0$, $E_\beta(t) = M'(q(t))/M(q(t)) = (\ln M)'(q(t))$;
- for $t > 0$, $(X, Y, q)$ solve the homogeneous model with $\beta$ replaced by $(\ln M)'(q)$:
  $\dot X = X(1 - (X + Y)) - (\ln M)'(q)\,XY/(X + Y)$ and
  $\dot Y = \gamma Y(1 - (X + Y)) + (\ln M)'(q)\,XY/(X + Y) - \delta Y$;
- for $t > 0$, $\dot E_\beta = \mathrm{Var}_t(\beta)\,\dot q \le 0$, where
  $\mathrm{Var}_t(\beta) \ge 0$.

The hypothesis that $M$ is finite at some $\varepsilon > 0$ is ours: it makes $M$ differentiable
at $q(0) = 0$, and it is used only at $t = 0$.

Source: Derived here from the repository page
[Moment-generating-function reduction of a heterogeneous oncolytic virus model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/population-dynamics/structured-population-models-and-demography/phenotype-structured-population-models/parametrically-heterogeneous-population-models/moment-generating-function-reduction-of-a-heterogeneous-oncolytic-virus-model.md),
which credits [G. P. Karev, A. S. Novozhilov and E. V. Koonin, *Mathematical modeling of tumor
therapy with oncolytic viruses: effects of parametric heterogeneity on cell dynamics* (sections on
the homogeneous model (equations (1)–(2)) and the inhomogeneous model (equations (3)–(6),
gamma-distributed initial susceptibility))][karev2006mathematical] (not read; unverified) -/
theorem mgf_reduction (hB : MeasurableSet B) (hB0 : B ⊆ Ici 0) (hp₀ : ∀ β ∈ B, 0 ≤ p₀ β)
    (hp₀1 : ∫ β in B, p₀ β = 1) {ε : ℝ} (hε : 0 < ε)
    (hMε : IntegrableOn (fun β ↦ exp (ε * β) * p₀ β) B) (hsol : IsSolution γ δ X₀ B p₀ x Y)
    (hq0 : q 0 = 0) (hqc : ContinuousOn q (Ici 0))
    (hq : ∀ t > 0, HasDerivAt q (-(Y t / ((∫ b in B, x t b) + Y t))) t) :
    let X : ℝ → ℝ := fun t ↦ ∫ b in B, x t b
    let E : ℝ → ℝ := fun t ↦ (∫ b in B, b * x t b) / X t
    let V : ℝ → ℝ := fun t ↦ (∫ b in B, b ^ 2 * x t b) / X t - E t ^ 2
    let M : ℝ → ℝ := fun l ↦ ∫ b in B, exp (l * b) * p₀ b
    (∀ t ≥ 0, ∀ β ∈ B, x t β =
      X₀ * p₀ β * exp (β * q t) * exp (∫ s in (0 : ℝ)..t, (1 - (X s + Y s)))) ∧
    (∀ t ≥ 0, ∀ β ∈ B, x t β / X t = p₀ β * exp (β * q t) / M (q t)) ∧
    (∀ t ≥ 0, HasDerivAt (fun l ↦ log (M l)) (E t) (q t) ∧ E t = deriv M (q t) / M (q t)) ∧
    (∀ t > 0, HasDerivAt X (X t * (1 - (X t + Y t)) -
        deriv (fun l ↦ log (M l)) (q t) * (X t * Y t / (X t + Y t))) t ∧
      HasDerivAt Y (γ * Y t * (1 - (X t + Y t)) +
        deriv (fun l ↦ log (M l)) (q t) * (X t * Y t / (X t + Y t)) - δ * Y t) t) ∧
    (∀ t > 0, HasDerivAt E (V t * (-(Y t / (X t + Y t)))) t ∧ 0 ≤ V t ∧
      V t * (-(Y t / (X t + Y t))) ≤ 0) := by
  intro X E V M
  have hint : IntegrableOn p₀ B := Integrable.of_integral_ne_zero (by rw [hp₀1]; exact one_ne_zero)
  set ν := initMeasure B p₀ with hν
  have hν0 : ν ≠ 0 := initMeasure_ne_zero hB hp₀ hint hp₀1
  -- `M` is Mathlib's `mgf` of the initial distribution, so its derivatives come from Mathlib's
  -- `mgf`, `cgf` and exponential tilting.
  have hMeq : mgf id ν = M := funext fun l ↦ mgf_initMeasure hB hp₀ hint l
  have hcgf : cgf id ν = fun l ↦ log (M l) := by
    funext l
    rw [cgf, hMeq]
  have hIio := Iio_subset_interior hB hp₀ hint hB0 hMε
  -- `q` is nonincreasing from `0`, so it stays in the interior of the integrability set.
  have hqle : ∀ t ≥ 0, q t ≤ 0 := fun t ht ↦ q_nonpos hsol hq0 hqc hq ht
  have hqint : ∀ t ≥ 0, q t ∈ interior (integrableExpSet id ν) :=
    fun t ht ↦ hIio (lt_of_le_of_lt (hqle t ht) hε)
  have hMpos : ∀ t ≥ 0, 0 < M (q t) := by
    intro t ht
    rw [← hMeq]
    exact mgf_pos' hν0 (interior_subset (hqint t ht))
  -- The initial total is `X₀`, so `X₀ > 0`.
  have hX₀ : 0 < X₀ := by
    have h := hsol.pos_X 0 le_rfl
    have : (∫ b in B, x 0 b) = X₀ := by
      rw [setIntegral_congr_fun hB (fun b hb ↦ hsol.init b hb), integral_const_mul, hp₀1, mul_one]
    linarith
  set I : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, (1 - (X s + Y s)) with hI
  have hcf : ∀ t ≥ 0, ∀ β ∈ B, x t β = X₀ * p₀ β * exp (β * q t) * exp (I t) :=
    fun t ht β hβ ↦ closed_form hsol hq0 hqc hq hβ ht
  have hmom : ∀ t ≥ 0, ∀ n : ℕ, ∫ b in B, b ^ n * x t b =
      X₀ * exp (I t) * ∫ b in B, b ^ n * exp (q t * b) * p₀ b := by
    intro t ht n
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hB fun b hb ↦ ?_
    rw [hcf t ht b hb, mul_comm (q t) b]
    ring
  have hXf : ∀ t ≥ 0, X t = X₀ * exp (I t) * M (q t) := by
    intro t ht
    have := hmom t ht 0
    simp only [pow_zero, one_mul] at this
    exact this
  have hX1 : ∀ t ≥ 0, ∫ b in B, b * x t b =
      X₀ * exp (I t) * ∫ b in B, b * exp (q t * b) * p₀ b := by
    intro t ht
    have := hmom t ht 1
    simp only [pow_one] at this
    exact this
  have hc : ∀ t ≥ 0, X₀ * exp (I t) ≠ 0 := fun t _ ↦ (mul_pos hX₀ (exp_pos _)).ne'
  -- First moments under `ν` and the derivative of `M`.
  have hMderiv : ∀ t ≥ 0, HasDerivAt M (∫ b in B, b * exp (q t * b) * p₀ b) (q t) := by
    intro t ht
    have h := hasDerivAt_mgf (hqint t ht)
    rw [hMeq] at h
    convert h using 1
    have := integral_mul_exp_initMeasure hB hp₀ hint (q t) 1
    simp only [pow_one] at this
    rw [← this]
    rfl
  have hE : ∀ t ≥ 0, E t = (∫ b in B, b * exp (q t * b) * p₀ b) / M (q t) := by
    intro t ht
    change (∫ b in B, b * x t b) / X t = _
    rw [hX1 t ht, hXf t ht, mul_div_mul_left _ _ (hc t ht)]
  have hlogM : ∀ t ≥ 0, HasDerivAt (fun l ↦ log (M l)) (E t) (q t) := by
    intro t ht
    rw [hE t ht]
    exact (hMderiv t ht).log (hMpos t ht).ne'
  have hdlogM : ∀ t ≥ 0, deriv (fun l ↦ log (M l)) (q t) = E t := fun t ht ↦ (hlogM t ht).deriv
  -- Derivative of the integrated growth factor.
  have hac : ContinuousOn (fun s ↦ 1 - (X s + Y s)) (Ici 0) :=
    continuousOn_const.sub (hsol.continuousOn_X.add hsol.continuousOn_Y)
  have hIderiv : ∀ u > 0, HasDerivAt I (1 - (X u + Y u)) u := by
    intro u hu
    refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_
    · exact (hac.mono (by
        intro s hs
        rw [uIcc_of_le hu.le] at hs
        exact hs.1)).intervalIntegrable
    · exact (hac.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi u hu
    · exact hac.continuousAt (Ici_mem_nhds hu)
  refine ⟨hcf, fun t ht β hβ ↦ ?_, fun t ht ↦ ⟨hlogM t ht, ?_⟩, fun t ht ↦ ⟨?_, ?_⟩,
    fun t ht ↦ ?_⟩
  · -- the tilted density
    rw [hcf t ht β hβ, hXf t ht]
    have := hMpos t ht
    have := hc t ht
    field_simp
  · rw [hE t ht, (hMderiv t ht).deriv]
  · -- the closed equation for `X`
    have hev : X =ᶠ[𝓝 t] fun s ↦ X₀ * exp (I s) * M (q s) :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ hXf s (le_of_lt hs)
    have hd := ((hIderiv t ht).exp.const_mul X₀).mul ((hMderiv t ht.le).comp t (hq t ht))
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [hdlogM t ht.le, hE t ht.le]
    have hXt := hXf t ht.le
    have hYt := hsol.pos_Y t ht.le
    have hXt' := hsol.pos_X t ht.le
    have hM := hMpos t ht.le
    change X₀ * (exp (I t) * (1 - (X t + Y t))) * M (q t) +
        X₀ * exp (I t) * ((∫ b in B, b * exp (q t * b) * p₀ b) * -(Y t / (X t + Y t))) = _
    rw [hXt]
    have hsum : 0 < X₀ * exp (I t) * M (q t) + Y t := by positivity
    generalize (∫ b in B, b * exp (q t * b) * p₀ b) = J
    field_simp
    ring
  · -- the closed equation for `Y`
    have h := hsol.hasDerivAt_Y t ht
    rw [hdlogM t ht.le]
    exact h
  · -- the mean susceptibility
    have hEcgf : ∀ s ≥ 0, E s = deriv (cgf id ν) (q s) := by
      intro s hs
      rw [hcgf]
      exact (hdlogM s hs).symm
    have hd2 : HasDerivAt (deriv (cgf id ν)) (iteratedDeriv 2 (cgf id ν) (q t)) (q t) := by
      have h := (analyticAt_cgf (hqint t ht.le)).deriv.differentiableAt.hasDerivAt
      rwa [iteratedDeriv_succ, iteratedDeriv_one]
    have hev : E =ᶠ[𝓝 t] fun s ↦ deriv (cgf id ν) (q s) :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ hEcgf s (le_of_lt hs)
    have hV : V t = iteratedDeriv 2 (cgf id ν) (q t) := by
      rw [iteratedDeriv_two_cgf (hqint t ht.le), ← hEcgf t ht.le, hMeq]
      have h2 := integral_mul_exp_initMeasure hB hp₀ hint (q t) 2
      change (∫ b in B, b ^ 2 * x t b) / X t - E t ^ 2 =
        (∫ b, b ^ 2 * exp (q t * b) ∂ν) / M (q t) - E t ^ 2
      rw [h2, hmom t ht.le 2, hXf t ht.le, mul_div_mul_left _ _ (hc t ht.le)]
    have hVnn : 0 ≤ V t := by
      rw [hV, ← variance_tilted_mul (hqint t ht.le)]
      exact variance_nonneg _ _
    have hfrac : 0 ≤ Y t / (X t + Y t) := by
      have := hsol.pos_X t ht.le
      have := hsol.pos_Y t ht.le
      change 0 ≤ Y t / ((∫ b in B, x t b) + Y t)
      positivity
    refine ⟨((hd2.comp t (hq t ht)).congr_of_eventuallyEq hev).congr_deriv ?_, hVnn, ?_⟩
    · rw [hV]
    · exact mul_nonpos_of_nonneg_of_nonpos hVnn (neg_nonpos.mpr hfrac)


section Gamma

variable {η k s : ℝ}

-- The tilted gamma integrand.
private theorem gamma_integrand (l : ℝ) {b : ℝ} (hb : b ∈ Ici η) :
    exp (l * b) * gammaPDFReal k s (b - η) =
      exp (l * η) * s ^ k / Gamma k * ((b - η) ^ (k - 1) * exp (-((s - l) * (b - η)))) := by
  rw [gammaPDFReal, ite_eq_left (sub_nonneg.mpr hb)]
  have : exp (l * b) * exp (-(s * (b - η))) = exp (l * η) * exp (-((s - l) * (b - η))) := by
    rw [← exp_add, ← exp_add]
    ring_nf
  calc exp (l * b) * (s ^ k / Gamma k * (b - η) ^ (k - 1) * exp (-(s * (b - η))))
      = s ^ k / Gamma k * (b - η) ^ (k - 1) * (exp (l * b) * exp (-(s * (b - η)))) := by ring
    _ = s ^ k / Gamma k * (b - η) ^ (k - 1) * (exp (l * η) * exp (-((s - l) * (b - η)))) := by
        rw [this]
    _ = _ := by ring

-- The moment generating function of the shifted gamma density.
private theorem gamma_mgf (hk : 0 < k) (hs : 0 < s) {l : ℝ} (hl : l < s) :
    ∫ b in Ici η, exp (l * b) * gammaPDFReal k s (b - η) = exp (l * η) * (s / (s - l)) ^ k := by
  have hsl : 0 < s - l := by linarith
  rw [setIntegral_congr_fun measurableSet_Ici (fun b hb ↦ gamma_integrand l hb)]
  have hshift : ∫ b in Ici η, (b - η) ^ (k - 1) * exp (-((s - l) * (b - η))) =
      ∫ u in Ioi 0, u ^ (k - 1) * exp (-((s - l) * u)) := by
    rw [integral_Ici_eq_integral_Ioi]
    have h := (measurePreserving_add_right volume η).setIntegral_preimage_emb
      (measurableEmbedding_addRight η) (fun b ↦ (b - η) ^ (k - 1) * exp (-((s - l) * (b - η))))
      (Ioi η)
    simp only [preimage_add_const_Ioi, sub_self, add_sub_cancel_right] at h
    exact h.symm
  rw [integral_const_mul, hshift, integral_rpow_mul_exp_neg_mul_Ioi hk hsl]
  have hG : Gamma k ≠ 0 := (Gamma_pos_of_pos hk).ne'
  rw [div_rpow zero_le_one hsl.le, one_rpow, div_rpow hs.le hsl.le]
  have hsk : 0 < (s - l) ^ k := rpow_pos_of_pos hsl k
  field_simp

-- The shifted gamma density has a finite moment generating function at `s / 2`.
private theorem gamma_integrableOn (hk : 0 < k) (hs : 0 < s) :
    IntegrableOn (fun b ↦ exp (s / 2 * b) * gammaPDFReal k s (b - η)) (Ici η) := by
  refine IntegrableOn.congr_fun ?_ (fun b hb ↦ (gamma_integrand (s / 2) hb).symm) measurableSet_Ici
  refine Integrable.const_mul ?_ _
  change IntegrableOn (fun b ↦ (b - η) ^ (k - 1) * exp (-((s - s / 2) * (b - η)))) (Ici η)
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  have h := (measurePreserving_add_right volume η).integrableOn_comp_preimage
    (measurableEmbedding_addRight η)
    (f := fun b ↦ (b - η) ^ (k - 1) * exp (-((s - s / 2) * (b - η)))) (s := Ioi η)
  simp only [preimage_add_const_Ioi, sub_self] at h
  refine h.1 ?_
  have h' := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := k - 1) (b := s - s / 2)
    (by linarith) one_pos (by linarith)
  refine h'.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
  simp only [Function.comp, add_sub_cancel_right, rpow_one]
  ring_nf

-- The shifted gamma density integrates to one over `[η, ∞)`.
private theorem gammaPDFReal_integral (hk : 0 < k) (hs : 0 < s) :
    ∫ b in Ici η, gammaPDFReal k s (b - η) = 1 := by
  have h := gamma_mgf (η := η) hk hs (l := 0) hs
  simp only [zero_mul, exp_zero, one_mul, sub_zero, div_self hs.ne', one_rpow] at h
  exact h

/-- **Gamma-distributed susceptibility.** Let $\eta \ge 0$, $k > 0$ and $s > 0$, and let the
initial susceptibility density on $[\eta, \infty)$ be the gamma density with shape $k$ and rate
$s$ shifted to $[\eta, \infty)$,
$p_0(\beta) = s^k(\beta - \eta)^{k-1}e^{-s(\beta - \eta)}/\Gamma(k)$. Let $(x, Y)$ solve the
heterogeneous oncolytic virus model with this $p_0$, rates $\gamma$, $\delta$ and initial size
$X_0$: for $t > 0$ and $\beta \ge \eta$, $\partial_t x = x(1 - (X + Y)) - \beta x Y/(X + Y)$ and
$\dot Y = \gamma Y(1 - (X + Y)) + E_\beta XY/(X + Y) - \delta Y$, with
$x(0, \beta) = X_0\,p_0(\beta)$, $X(t) = \int_\eta^\infty x(t, \beta)\,d\beta$ and
$E_\beta(t) = \int_\eta^\infty \beta\,x(t, \beta)\,d\beta / X(t)$, where $x(\cdot, \beta)$, $X$ and
$Y$ are continuous on $[0, \infty)$ and $X, Y > 0$ there. Let $q$ be continuous on $[0, \infty)$
with $q(0) = 0$ and $\dot q = -Y/(X + Y)$ for $t > 0$. Then for $t \ge 0$ the susceptibility
distribution stays gamma, with rate $s - q(t)$:
$x(t, \beta)/X(t) = (s - q(t))^k(\beta - \eta)^{k-1}e^{-(s - q(t))(\beta - \eta)}/\Gamma(k)$ for
$\beta \ge \eta$, and $E_\beta(t) = \eta + k/(s - q(t))$. If moreover infected cells persist,
$Y(t) \ge c$ for all $t \ge 0$ with some $c > 0$, then $q(t) \to -\infty$ and
$E_\beta(t) \to \eta$, the minimal susceptibility in the initial support, as $t \to \infty$.

Source: as stated on the repository page
[Moment-generating-function reduction of a heterogeneous oncolytic virus model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/population-dynamics/structured-population-models-and-demography/phenotype-structured-population-models/parametrically-heterogeneous-population-models/moment-generating-function-reduction-of-a-heterogeneous-oncolytic-virus-model.md),
which credits [G. P. Karev, A. S. Novozhilov and E. V. Koonin, *Mathematical modeling of tumor
therapy with oncolytic viruses: effects of parametric heterogeneity on cell dynamics* (sections on
the homogeneous model (equations (1)–(2)) and the inhomogeneous model (equations (3)–(6),
gamma-distributed initial susceptibility))][karev2006mathematical] (not read; unverified) -/
theorem gamma_reduction (hη : 0 ≤ η) (hk : 0 < k) (hs : 0 < s)
    (hsol : IsSolution γ δ X₀ (Ici η) (fun b ↦ gammaPDFReal k s (b - η)) x Y)
    (hq0 : q 0 = 0) (hqc : ContinuousOn q (Ici 0))
    (hq : ∀ t > 0, HasDerivAt q (-(Y t / ((∫ b in Ici η, x t b) + Y t))) t) :
    let X : ℝ → ℝ := fun t ↦ ∫ b in Ici η, x t b
    let E : ℝ → ℝ := fun t ↦ (∫ b in Ici η, b * x t b) / X t
    (∀ t ≥ 0, ∀ β ∈ Ici η, x t β / X t = gammaPDFReal k (s - q t) (β - η)) ∧
    (∀ t ≥ 0, E t = η + k / (s - q t)) ∧
    ((∃ c > 0, ∀ t ≥ 0, c ≤ Y t) → Tendsto q atTop atBot ∧ Tendsto E atTop (𝓝 η)) := by
  intro X E
  obtain ⟨-, h2, h3, h4, -⟩ := mgf_reduction measurableSet_Ici (Ici_subset_Ici.mpr hη)
    (fun b _ ↦ gammaPDFReal_nonneg hk hs _) (gammaPDFReal_integral hk hs) (half_pos hs)
    (gamma_integrableOn hk hs) hsol hq0 hqc hq
  have hqle : ∀ t ≥ 0, q t ≤ 0 := fun t ht ↦ q_nonpos hsol hq0 hqc hq ht
  have hqs : ∀ t ≥ 0, q t < s := fun t ht ↦ lt_of_le_of_lt (hqle t ht) hs
  have hE : ∀ t ≥ 0, E t = η + k / (s - q t) := by
    intro t ht
    have hsl : 0 < s - q t := by linarith [hqs t ht]
    -- `log M` near `q t` is `l η + k (log s - log (s - l))`.
    have hev : (fun l ↦ log (∫ b in Ici η, exp (l * b) * gammaPDFReal k s (b - η))) =ᶠ[𝓝 (q t)]
        fun l ↦ l * η + k * (log s - log (s - l)) := by
      filter_upwards [Iio_mem_nhds (hqs t ht)] with l hl
      have hsl' : 0 < s - l := by linarith [mem_Iio.mp hl]
      rw [gamma_mgf hk hs hl, log_mul (exp_pos _).ne' (rpow_pos_of_pos (div_pos hs hsl') _).ne',
        log_exp, log_rpow (div_pos hs hsl'), log_div hs.ne' hsl'.ne']
    have hd : HasDerivAt (fun l ↦ l * η + k * (log s - log (s - l))) (η + k / (s - q t)) (q t) := by
      have h1 : HasDerivAt (fun l ↦ l * η) η (q t) := by
        simpa using (hasDerivAt_id (q t)).mul_const η
      have h2 : HasDerivAt (fun l ↦ log (s - l)) (-1 / (s - q t)) (q t) := by
        simpa using ((hasDerivAt_id (q t)).const_sub s).log hsl.ne'
      refine (h1.add (((hasDerivAt_const (q t) (log s)).sub h2).const_mul k)).congr_deriv ?_
      field_simp
      ring
    exact ((h3 t ht).1).unique (hd.congr_of_eventuallyEq hev)
  refine ⟨fun t ht β hβ ↦ ?_, hE, fun ⟨c, hc, hcY⟩ ↦ ?_⟩
  · -- the tilted density is again a shifted gamma density
    have hsl : 0 < s - q t := by linarith [hqs t ht]
    rw [h2 t ht β hβ]
    dsimp only
    rw [gamma_mgf hk hs (hqs t ht), div_rpow hs.le hsl.le, gammaPDFReal, gammaPDFReal,
      ite_eq_left (sub_nonneg.mpr hβ), ite_eq_left (sub_nonneg.mpr hβ)]
    have key : exp (-(s * (β - η))) * exp (β * q t) =
        exp (-((s - q t) * (β - η))) * exp (q t * η) := by
      rw [← exp_add, ← exp_add]
      ring_nf
    have hG : 0 < Gamma k := Gamma_pos_of_pos hk
    have hsk : 0 < s ^ k := rpow_pos_of_pos hs k
    have hslk : 0 < (s - q t) ^ k := rpow_pos_of_pos hsl k
    have hB : 0 < exp (q t * η) := exp_pos _
    calc s ^ k / Gamma k * (β - η) ^ (k - 1) * exp (-(s * (β - η))) * exp (β * q t) /
          (exp (q t * η) * (s ^ k / (s - q t) ^ k))
        = s ^ k / Gamma k * (β - η) ^ (k - 1) * (exp (-(s * (β - η))) * exp (β * q t)) /
          (exp (q t * η) * (s ^ k / (s - q t) ^ k)) := by ring
      _ = s ^ k / Gamma k * (β - η) ^ (k - 1) * (exp (-((s - q t) * (β - η))) * exp (q t * η)) /
          (exp (q t * η) * (s ^ k / (s - q t) ^ k)) := by rw [key]
      _ = (s - q t) ^ k / Gamma k * (β - η) ^ (k - 1) * exp (-((s - q t) * (β - η))) := by
          generalize exp (-((s - q t) * (β - η))) = A
          field_simp
  · -- persistent infection drives `q` to `-∞`, and the mean susceptibility to `η`
    have hEpos : ∀ t ≥ 0, 0 < E t := by
      intro t ht
      rw [hE t ht]
      have : 0 < k / (s - q t) := div_pos hk (by linarith [hqs t ht])
      linarith
    have hXd : ∀ t > 0,
        HasDerivAt X (X t * (1 - (X t + Y t)) - E t * (X t * Y t / (X t + Y t))) t := by
      intro t ht
      have h := (h4 t ht).1
      rwa [((h3 t ht.le).1).deriv] at h
    set K : ℝ := max 1 (X 0) + 1 with hK
    have hK1 : 1 < K := by have := le_max_left 1 (X 0); linarith
    have hX0 : X 0 < K := by have := le_max_right 1 (X 0); linarith
    obtain ⟨u, hu, hXu⟩ : ∃ u > 0, ∀ t ∈ Ico 0 u, X t < K := by
      have hev : ∀ᶠ t in 𝓝[≥] 0, X t < K :=
        (hsol.continuousOn_X 0 self_mem_Ici).eventually (Iio_mem_nhds hX0)
      obtain ⟨u, hu, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset).1 hev
      exact ⟨u, hu, fun t ht ↦ hsub ht⟩
    -- The uninfected total stays below `K`, since `Ẋ < X (1 - X)`.
    have hXK : ∀ t ≥ 0, X t ≤ K := by
      intro t ht
      rcases lt_or_ge t u with htu | htu
      · exact (hXu t ⟨ht, htu⟩).le
      · have hu2 : 0 < u / 2 := half_pos hu
        refine image_le_of_deriv_right_lt_deriv_boundary (f := X) (a := u / 2) (b := t)
          (hsol.continuousOn_X.mono fun y hy ↦ le_trans hu2.le hy.1)
          (fun y hy ↦ (hXd y (by linarith [hy.1])).hasDerivWithinAt)
          (B := fun _ ↦ K) (B' := fun _ ↦ 0) (hXu (u / 2) ⟨hu2.le, by linarith⟩).le
          (fun _ ↦ hasDerivAt_const _ _) (fun y hy hy' ↦ ?_) ⟨by linarith, le_rfl⟩
        have hy0 : 0 ≤ y := by linarith [hy.1]
        have hX := hsol.pos_X y hy0
        have hY := hsol.pos_Y y hy0
        have hXy : X y = K := hy'
        have h1 : X y * (1 - (X y + Y y)) < 0 := mul_neg_of_pos_of_neg hX (by linarith)
        have h2 : 0 < E y * (X y * Y y / (X y + Y y)) := by
          have := hEpos y hy0
          change 0 < E y * ((∫ b in Ici η, x y b) * Y y / ((∫ b in Ici η, x y b) + Y y))
          positivity
        linarith
    have hKpos : 0 < K := by linarith
    have hcK : 0 < c / (K + c) := div_pos hc (by linarith)
    have hqb : ∀ t ≥ 0, q t ≤ -(c / (K + c)) * t := by
      intro t ht
      rcases ht.eq_or_lt with rfl | htpos
      · simp [hq0]
      obtain ⟨ξ, hξ, hξ'⟩ := exists_hasDerivAt_eq_slope q _ htpos (hqc.mono Icc_subset_Ici_self)
        (fun u hu ↦ hq u hu.1)
      have hξ0 : 0 ≤ ξ := hξ.1.le
      have hXξ : 0 < X ξ := hsol.pos_X ξ hξ0
      have hYξ := hsol.pos_Y ξ hξ0
      have hle : c / (K + c) ≤ Y ξ / (X ξ + Y ξ) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith [hcY ξ hξ0, hXK ξ hξ0]
      have h' : (q t - q 0) / (t - 0) ≤ -(c / (K + c)) := by
        rw [← hξ']
        change -(Y ξ / (X ξ + Y ξ)) ≤ -(c / (K + c))
        linarith
      rw [hq0, sub_zero, sub_zero, div_le_iff₀ htpos] at h'
      linarith
    have hqlim : Tendsto q atTop atBot := by
      have hlin : Tendsto (fun t ↦ -(c / (K + c)) * t) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (by linarith)
      exact tendsto_atBot_mono' atTop ((eventually_ge_atTop 0).mono fun t ht ↦ hqb t ht) hlin
    refine ⟨hqlim, ?_⟩
    have hsq : Tendsto (fun t ↦ s - q t) atTop atTop := by
      have := tendsto_atTop_add_const_left atTop s (tendsto_neg_atBot_atTop.comp hqlim)
      refine this.congr fun t ↦ ?_
      simp [sub_eq_add_neg]
    have hlim := ((tendsto_const_nhds (x := k)).div_atTop hsq).const_add η
    rw [add_zero] at hlim
    exact hlim.congr' ((eventually_ge_atTop 0).mono fun t ht ↦ (hE t ht).symm)

end Gamma

end Domains.Biology.CancerGenomics.OncolyticHeterogeneity
