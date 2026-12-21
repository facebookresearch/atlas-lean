/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mosquito infection statics and the entomological inoculation rate

* `Domains.Biology.Epidemiology.MosquitoInfectionStatics.entomologicalInoculationRate`: for
  mortality $g > 0$ and $a, c, X \ge 0$, the infectious bites per human per day, $m a Z$, with the
  sporozoite rate $Z = \frac{a c X}{g + a c X} e^{-g n}$.
* `Domains.Biology.Epidemiology.MosquitoInfectionStatics.survivorship`: a constant per-capita
  death rate $g > 0$ gives the survivorship $e^{-g A}$, the mean lifespan $1/g$, $a/g$ human
  bites per lifetime and, with emergence at rate $\varepsilon$, the equilibrium density
  $\varepsilon / g$.
* `Domains.Biology.Epidemiology.MosquitoInfectionStatics.integral_cohort`: for mortality $g > 0$
  and an event rate $r \ge 0$,
  $\int_0^\infty g e^{-g A} (1 - e^{-r A}) \, dA = \frac{r}{r + g}$ and
  $\int_n^\infty g e^{-g A} (1 - e^{-r (A - n)}) \, dA = e^{-g n} \frac{r}{r + g}$, the cohort
  averages that give the human blood index, the proportion ever infected and the sporozoite rate.
* `Domains.Biology.Epidemiology.MosquitoInfectionStatics.small_prevalence`: for $m \ge 0$, $g > 0$
  and $a, c, X \ge 0$, the inoculation rate is at most $c C X$, with $C$ the vectorial capacity,
  and its closed form as a function of $X$ has derivative $c C$ at $X = 0$.
* `Domains.Biology.Epidemiology.MosquitoInfectionStatics.sporozoite_equilibrium_iff`: for $g > 0$
  and $a, c, X \ge 0$, the sporozoite equation has the sporozoite rate as its only equilibrium.
-/

public section

namespace Domains.Biology.Epidemiology.MosquitoInfectionStatics

open MeasureTheory Set

/-- **Entomological inoculation rate.** Under the classic assumptions, adult mosquitoes die at a
constant per-capita rate $g > 0$ and number $m$ per human; they feed every $1/f$ days, a fraction
$Q$ of their bites being on humans, and so bite humans at random at rate $a = Q f \ge 0$; a constant
fraction $X$ of humans is infectious; a bite on an infectious human infects a mosquito with
probability $c$; and an infected mosquito becomes infectious after an extrinsic incubation period
$n$ and never clears infection. The proportion of mosquitoes ever infected is
$Y = \frac{a c X}{g + a c X}$, the probability of surviving the incubation period is
$P_e = e^{-g n}$, and the sporozoite rate, the proportion of mosquitoes that are infectious, is
$Z = Y P_e$. The entomological inoculation rate, the number of infectious bites per human per day,
is the human biting rate $m a$ times the sporozoite rate:

$$\mathrm{EIR} = m a Z = \frac{m a^2 c X e^{-g n}}{g + a c X}.$$

It is $0$ when no human is infectious ($X = 0$). The hypotheses $g > 0$ and $a, c, X \ge 0$ keep
$g + a c X$ positive; the formula needs no upper bound on the probability $c$ or the fraction $X$.

Source: as defined on the repository page [Mosquito infection statics and the entomological
inoculation rate](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/epidemics-on-networks/stochastic-network-spatial-and-vector-models/ross-macdonald-malaria-model/mosquito-infection-statics-and-the-entomological-inoculation-rate.md),
which credits [D. L. Smith and F. E. McKenzie, *Statics and dynamics of malaria infection in
Anopheles mosquitoes* (Eqs. 1–8, 17–18 and section "EIR & Vectorial
Capacity")][smith2004statics] (not read; unverified). -/
@[nolint unusedArguments]
noncomputable def entomologicalInoculationRate (m a c X g n : ℝ) (_hg : 0 < g) (_ha : 0 ≤ a)
    (_hc : 0 ≤ c) (_hX : 0 ≤ X) : ℝ :=
  m * a * (a * c * X / (g + a * c * X) * Real.exp (-(g * n)))

theorem entomologicalInoculationRate_eq (m a c X g n : ℝ) (hg : 0 < g) (ha : 0 ≤ a)
    (hc : 0 ≤ c) (hX : 0 ≤ X) :
    entomologicalInoculationRate m a c X g n hg ha hc hX =
      m * a ^ 2 * c * X * Real.exp (-(g * n)) / (g + a * c * X) := by
  unfold entomologicalInoculationRate
  ring

/-- **Exponential survivorship.** Let mosquitoes die at a constant per-capita rate $g > 0$, so that
their survivorship $\ell(A)$, the probability of surviving to age $A \ge 0$, satisfies
$\ell(0) = 1$ and $\ell'(A) = -g \ell(A)$ for $A \ge 0$, the derivative being taken within
$[0, \infty)$. Then $\ell(A) = e^{-g A}$ for every $A \ge 0$; in particular the daily survival is
$p = \ell(1) = e^{-g}$, and the probability of surviving an extrinsic incubation period of $n$ days
is $P_e = \ell(n) = e^{-g n}$. The lifespan, with density $g e^{-g A}$ on $(0, \infty)$, has mean

$$\int_0^\infty A \, g e^{-g A} \, dA = \frac{1}{g},$$

a mosquito that bites humans at rate $a$ takes on average $S = a/g$ human bites over its lifetime,
the stability index, and, if mosquitoes emerge at a constant rate $\varepsilon$ per human, their
density $m$ per human, which changes at rate $\varepsilon - g m$, is at equilibrium exactly when
$m = \varepsilon / g$.

The readings of a constant per-capita death rate as $\ell' = -g \ell$ with $\ell(0) = 1$, of the
stability index as the biting rate times the mean lifespan, and of the density $m = \varepsilon / g$
as the equilibrium of $\varepsilon - g m$ are introduced here.

Source: as stated on the repository page [Mosquito infection statics and the entomological
inoculation rate](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/epidemics-on-networks/stochastic-network-spatial-and-vector-models/ross-macdonald-malaria-model/mosquito-infection-statics-and-the-entomological-inoculation-rate.md),
which credits [D. L. Smith and F. E. McKenzie, *Statics and dynamics of malaria infection in
Anopheles mosquitoes* (Eqs. 1–8, 17–18 and section "EIR & Vectorial
Capacity")][smith2004statics] (not read; unverified). -/
theorem survivorship (g a : ℝ) (hg : 0 < g) :
    (∀ ℓ : ℝ → ℝ, ℓ 0 = 1 → (∀ A ∈ Ici (0 : ℝ), HasDerivWithinAt ℓ (-g * ℓ A) (Ici 0) A) →
        ∀ A ∈ Ici (0 : ℝ), ℓ A = Real.exp (-(g * A))) ∧
      ∫ A in Ioi (0 : ℝ), A * (g * Real.exp (-(g * A))) = 1 / g ∧
      ∫ A in Ioi (0 : ℝ), a * A * (g * Real.exp (-(g * A))) = a / g ∧
      ∀ ε m : ℝ, ε - g * m = 0 ↔ m = ε / g := by
  have key : ∫ A in Ioi (0 : ℝ), A * Real.exp (-(g * A)) = 1 / g ^ 2 := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := g) two_pos hg
    rw [Real.Gamma_two, mul_one, Real.rpow_two, one_div_pow] at h
    rw [← h]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    norm_num
  have hmean : ∫ A in Ioi (0 : ℝ), A * (g * Real.exp (-(g * A))) = 1 / g := by
    have h : ∀ A : ℝ, A * (g * Real.exp (-(g * A))) = g * (A * Real.exp (-(g * A))) := fun A => by
      ring
    simp_rw [h]
    rw [integral_const_mul, key]
    field_simp
  refine ⟨fun ℓ h0 hderiv A hA => ?_, hmean, ?_, fun ε m => ?_⟩
  · -- `ℓ A * exp (g A)` has derivative zero on `[0, A]`, so it stays at its value `1` at `0`.
    have hφ : ∀ x ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun y => ℓ y * Real.exp (g * y)) 0 (Ici 0) x := by
      intro x hx
      have he : HasDerivWithinAt (fun y => Real.exp (g * y)) (Real.exp (g * x) * g) (Ici 0) x := by
        have := ((hasDerivAt_id x).const_mul g).exp
        simpa [mul_comm] using this.hasDerivWithinAt
      convert (hderiv x hx).mul he using 1
      ring
    have hconst := constant_of_has_deriv_right_zero (f := fun y => ℓ y * Real.exp (g * y))
      (a := 0) (b := A)
      (fun x hx => (hφ x hx.1).continuousWithinAt.mono (Icc_subset_Ici_self))
      (fun x hx => (hφ x hx.1).mono (Ici_subset_Ici.mpr hx.1)) A ⟨hA, le_rfl⟩
    simp only [mul_zero, Real.exp_zero, mul_one, h0] at hconst
    have hexp : Real.exp (g * A) * Real.exp (-(g * A)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc ℓ A = ℓ A * Real.exp (g * A) * Real.exp (-(g * A)) := by rw [mul_assoc, hexp, mul_one]
      _ = Real.exp (-(g * A)) := by rw [hconst, one_mul]
  · have h : ∀ A : ℝ, a * A * (g * Real.exp (-(g * A))) = a * (A * (g * Real.exp (-(g * A)))) :=
      fun A => by ring
    simp_rw [h]
    rw [integral_const_mul, hmean]
    ring
  · constructor
    · intro h
      field_simp
      linarith
    · intro h
      rw [h]
      field_simp
      ring

/-- **Cohort averages of exponential waiting times.** Let mosquitoes die at a constant per-capita
rate $g > 0$, so that the ages of living mosquitoes have density $g e^{-g A}$ on $(0, \infty)$, and
let an event (a human bite, or an infection) befall a mosquito at a constant rate $r \ge 0$, so that
a mosquito of age $A$ has experienced it with probability $1 - e^{-r A}$. Then the proportion of
living mosquitoes that have experienced the event is

$$\int_0^\infty g e^{-g A} \left(1 - e^{-r A}\right) dA = \frac{r}{r + g},$$

which gives the human blood index $\mathrm{HBI} = \frac{a}{a + g}$ for the human biting rate
$r = a$, and the proportion ever infected $Y = \frac{a c X}{g + a c X}$ for the infection rate
$r = a c X$. If, moreover, only an event at least $n$ days before counts, as for a mosquito that
becomes infectious $n$ days after its infection, the proportion is

$$\int_n^\infty g e^{-g A} \left(1 - e^{-r (A - n)}\right) dA = e^{-g n} \, \frac{r}{r + g},$$

which, for $r = a c X$, gives the sporozoite rate $Z = Y P_e$ with $P_e = e^{-g n}$. Both
proportions are $0$ when $r = 0$.

The second form of the sporozoite rate, with infection at least $n$ days before, is introduced
here.

Source: as stated on the repository page [Mosquito infection statics and the entomological
inoculation rate](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/epidemics-on-networks/stochastic-network-spatial-and-vector-models/ross-macdonald-malaria-model/mosquito-infection-statics-and-the-entomological-inoculation-rate.md),
which credits [D. L. Smith and F. E. McKenzie, *Statics and dynamics of malaria infection in
Anopheles mosquitoes* (Eqs. 1–8, 17–18 and section "EIR & Vectorial
Capacity")][smith2004statics] (not read; unverified). -/
theorem integral_cohort (g r n : ℝ) (hg : 0 < g) (hr : 0 ≤ r) :
    ∫ A in Ioi (0 : ℝ), g * Real.exp (-(g * A)) * (1 - Real.exp (-(r * A))) = r / (r + g) ∧
      ∫ A in Ioi n, g * Real.exp (-(g * A)) * (1 - Real.exp (-(r * (A - n)))) =
        Real.exp (-(g * n)) * (r / (r + g)) := by
  have hg' : -g < 0 := by linarith
  have hgr : -(g + r) < 0 := by linarith
  have hgr0 : g + r ≠ 0 := by linarith
  have I1 : ∀ c : ℝ, ∫ A in Ioi c, Real.exp (-g * A) = Real.exp (-g * c) / g := fun c => by
    rw [integral_exp_mul_Ioi hg' c]
    field_simp
  have I2 : ∀ c : ℝ, ∫ A in Ioi c, Real.exp (-(g + r) * A) = Real.exp (-(g + r) * c) / (g + r) :=
    fun c => by
      rw [integral_exp_mul_Ioi hgr c]
      field_simp
  constructor
  · have hfun : ∀ A : ℝ, g * Real.exp (-(g * A)) * (1 - Real.exp (-(r * A))) =
        g * Real.exp (-g * A) - g * Real.exp (-(g + r) * A) := fun A => by
      have : Real.exp (-(g * A)) * Real.exp (-(r * A)) = Real.exp (-(g + r) * A) := by
        rw [← Real.exp_add]
        ring_nf
      rw [show -g * A = -(g * A) by ring, mul_sub, mul_one, mul_assoc, this]
    simp_rw [hfun]
    rw [integral_sub ((integrableOn_exp_mul_Ioi hg' 0).const_mul g)
      ((integrableOn_exp_mul_Ioi hgr 0).const_mul g), integral_const_mul, integral_const_mul,
      I1, I2]
    simp only [mul_zero, Real.exp_zero]
    field_simp
    ring
  · have hfun : ∀ A : ℝ, g * Real.exp (-(g * A)) * (1 - Real.exp (-(r * (A - n)))) =
        g * Real.exp (-g * A) - g * Real.exp (r * n) * Real.exp (-(g + r) * A) := fun A => by
      have : Real.exp (-(g * A)) * Real.exp (-(r * (A - n))) =
          Real.exp (r * n) * Real.exp (-(g + r) * A) := by
        rw [← Real.exp_add, ← Real.exp_add]
        ring_nf
      rw [show -g * A = -(g * A) by ring, mul_sub, mul_one, mul_assoc g (Real.exp (r * n)),
        ← this]
      ring
    simp_rw [hfun]
    rw [integral_sub ((integrableOn_exp_mul_Ioi hg' n).const_mul g)
      ((integrableOn_exp_mul_Ioi hgr n).const_mul (g * Real.exp (r * n))), integral_const_mul,
      integral_const_mul, I1, I2]
    have hexp : Real.exp (r * n) * Real.exp (-(g + r) * n) = Real.exp (-(g * n)) := by
      rw [← Real.exp_add]
      ring_nf
    have hexp' : Real.exp (-g * n) = Real.exp (-(g * n)) := by ring_nf
    rw [show g * Real.exp (r * n) * (Real.exp (-(g + r) * n) / (g + r)) =
      g * (Real.exp (r * n) * Real.exp (-(g + r) * n)) / (g + r) by ring, hexp, hexp']
    field_simp
    ring

/-- **Small-prevalence limit of the inoculation rate.** Under the classic assumptions, with
mosquito density $m \ge 0$ per human, mortality $g > 0$, human biting rate $a \ge 0$, infection
probability $c \ge 0$, infectious fraction of humans $X \ge 0$ and incubation period $n$, let
$C = \frac{m a^2 e^{-g n}}{g}$ be the vectorial capacity. Then the entomological inoculation rate
satisfies

$$\mathrm{EIR} = c C X \, \frac{g}{g + a c X} \le c C X,$$

so $c C X$ overestimates it by the factor $1 + \frac{a c X}{g}$, that is,
$c C X = \left(1 + \frac{a c X}{g}\right) \mathrm{EIR}$; and the closed form
$x \mapsto \frac{m a^2 c x e^{-g n}}{g + a c x}$ of the inoculation rate as a function of the
infectious fraction has derivative $c C$ at $x = 0$, so $c C X$ approximates it when $X$ is small.
Both sides are $0$ when $X = 0$.

Source: as stated on the repository page [Mosquito infection statics and the entomological
inoculation rate](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/epidemics-on-networks/stochastic-network-spatial-and-vector-models/ross-macdonald-malaria-model/mosquito-infection-statics-and-the-entomological-inoculation-rate.md),
which credits [D. L. Smith and F. E. McKenzie, *Statics and dynamics of malaria infection in
Anopheles mosquitoes* (Eqs. 1–8, 17–18 and section "EIR & Vectorial
Capacity")][smith2004statics] (not read; unverified). -/
theorem small_prevalence (m a c X g n : ℝ) (hm : 0 ≤ m) (hg : 0 < g) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hX : 0 ≤ X) :
    entomologicalInoculationRate m a c X g n hg ha hc hX =
        c * (m * a ^ 2 * Real.exp (-(g * n)) / g) * X * (g / (g + a * c * X)) ∧
      entomologicalInoculationRate m a c X g n hg ha hc hX ≤
        c * (m * a ^ 2 * Real.exp (-(g * n)) / g) * X ∧
      c * (m * a ^ 2 * Real.exp (-(g * n)) / g) * X =
        (1 + a * c * X / g) * entomologicalInoculationRate m a c X g n hg ha hc hX ∧
      HasDerivAt (fun x => m * a ^ 2 * c * x * Real.exp (-(g * n)) / (g + a * c * x))
        (c * (m * a ^ 2 * Real.exp (-(g * n)) / g)) 0 := by
  have hpos : 0 < g + a * c * X := by positivity
  have h1 : entomologicalInoculationRate m a c X g n hg ha hc hX =
      c * (m * a ^ 2 * Real.exp (-(g * n)) / g) * X * (g / (g + a * c * X)) := by
    rw [entomologicalInoculationRate_eq]
    field_simp
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [h1]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [div_le_one hpos]
    nlinarith [mul_nonneg (mul_nonneg ha hc) hX]
  · rw [entomologicalInoculationRate_eq]
    field_simp
  · have hnum : HasDerivAt (fun x : ℝ => m * a ^ 2 * c * x * Real.exp (-(g * n)))
        (m * a ^ 2 * c * Real.exp (-(g * n))) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (m * a ^ 2 * c)).mul_const
        (Real.exp (-(g * n)))
    have hden : HasDerivAt (fun x : ℝ => g + a * c * x) (a * c) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (a * c)).const_add g
    convert hnum.div hden (by simpa using hg.ne') using 1
    field_simp
    ring

/-- **Equilibrium of the sporozoite rate.** Under the classic assumptions, with mortality $g > 0$,
human biting rate $a \ge 0$, infection probability $c \ge 0$, infectious fraction of humans
$X \ge 0$ and incubation period $n$, the sporozoite rate obeys

$$\dot Z = a c X \left(e^{-g n} - Z\right) - g Z.$$

Its right-hand side vanishes exactly at $Z = \frac{a c X}{g + a c X} e^{-g n}$, the static
sporozoite rate, which is $0$ when $X = 0$.

Source: as stated on the repository page [Mosquito infection statics and the entomological
inoculation rate](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/epidemics-on-networks/stochastic-network-spatial-and-vector-models/ross-macdonald-malaria-model/mosquito-infection-statics-and-the-entomological-inoculation-rate.md),
which credits [D. L. Smith and F. E. McKenzie, *Statics and dynamics of malaria infection in
Anopheles mosquitoes* (Eqs. 1–8, 17–18 and section "EIR & Vectorial
Capacity")][smith2004statics] (not read; unverified). -/
theorem sporozoite_equilibrium_iff (a c X g n Z : ℝ) (hg : 0 < g) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hX : 0 ≤ X) :
    a * c * X * (Real.exp (-(g * n)) - Z) - g * Z = 0 ↔
      Z = a * c * X / (g + a * c * X) * Real.exp (-(g * n)) := by
  have hpos : 0 < g + a * c * X := by positivity
  constructor
  · intro h
    field_simp
    linarith
  · intro h
    rw [h]
    field_simp
    ring

end Domains.Biology.Epidemiology.MosquitoInfectionStatics
