/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# A vector-borne SEIRS model with random delays

A host population of susceptible, exposed, infectious and recovered individuals $S$, $E$, $I$,
$R$, infected through vectors whose infectious population is proportional to the infectious hosts
one vector incubation period earlier, with random incubation periods in the vector and in the host
and a random period of immunity.

## Main results

* For a positive solution, the total population $N = S + E + I + R$ has the right derivative
  $B - \mu N - d I$.
* For a positive solution, $\limsup_{t \to \infty} N(t) \le B/\mu$.
* For a positive solution, if $B/(\mu + d) \le N(t_1) \le B/\mu$ at some time $t_1 \ge t_0$, then
  $B/(\mu + d) \le N(t) \le B/\mu$ for every $t \ge t_1$.
-/

public section

open MeasureTheory Set Filter Real
open scoped Topology

namespace Domains.Biology.Epidemiology.VectorBorneSEIRS

-- Main's `MathlibExt.Analysis.ODE.DistributedDelayLinear.IsDelayKernel` is a density on `[0, h]`;
-- the densities here live on `[t₀, h_i]` and, for `T₃`, on `(t₀, ∞)`, so their conditions are
-- fields.
/-- **Parameters of the vector-borne SEIRS model with random delays.** The host birth rate $B$ with
$B/\mu = 1$, the natural death rate $\mu > 0$, the disease death rate $d \ge 0$, the recovery rate
$\alpha \ge 0$, the vector death rate $\mu_v \ge 0$, the effective contact rate $\beta > 0$, a time
$t_0 \ge 0$, bounds $h_1, h_2 \ge t_0$, and probability densities $f_{T_1}$ on $[t_0, h_1]$,
$f_{T_2}$ on $[t_0, h_2]$ and $f_{T_3}$ on $(t_0, \infty)$ of the incubation periods $T_1$ in the
vector and $T_2$ in the host and of the immunity period $T_3$: nonnegative there, integrable there
and with integral $1$ there.

Building these ranges into the type is introduced here.

Source: as defined on the repository page
[Extinction in a vector-borne SEIRS model with random delays](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/vector-borne-disease-models/vector-borne-seirs-model-with-random-delays/extinction-and-permanence-in-a-vector-borne-seirs-model-with-random-delays.md),
which credits [Divine Wanduku and B. O. Oluyede, *Some asymptotic properties of SEIRS models with
nonlinear incidence and random delays* (Section 2: model and Assumption 2.1, Definition
2.1)][wanduku2020some] (not read; unverified). -/
structure Parameters where
  /-- The host birth rate $B$. -/
  B : ℝ
  /-- The natural death rate $\mu$. -/
  μ : ℝ
  /-- The disease death rate $d$. -/
  d : ℝ
  /-- The recovery rate $\alpha$. -/
  α : ℝ
  /-- The vector death rate $\mu_v$. -/
  μv : ℝ
  /-- The effective contact rate $\beta$. -/
  β : ℝ
  /-- The time $t_0$. -/
  t₀ : ℝ
  /-- The bound $h_1$ of the incubation period in the vector. -/
  h₁ : ℝ
  /-- The bound $h_2$ of the incubation period in the host. -/
  h₂ : ℝ
  /-- The density $f_{T_1}$ of the incubation period in the vector. -/
  f₁ : ℝ → ℝ
  /-- The density $f_{T_2}$ of the incubation period in the host. -/
  f₂ : ℝ → ℝ
  /-- The density $f_{T_3}$ of the immunity period. -/
  f₃ : ℝ → ℝ
  /-- The normalisation $B / \mu = 1$. -/
  B_eq : B = μ
  /-- The natural death rate is positive. -/
  μ_pos : 0 < μ
  /-- The disease death rate is nonnegative. -/
  d_nonneg : 0 ≤ d
  /-- The recovery rate is nonnegative. -/
  α_nonneg : 0 ≤ α
  /-- The vector death rate is nonnegative. -/
  μv_nonneg : 0 ≤ μv
  /-- The effective contact rate is positive. -/
  β_pos : 0 < β
  /-- The time $t_0$ is nonnegative. -/
  t₀_nonneg : 0 ≤ t₀
  /-- The bound $h_1$ is at least $t_0$. -/
  t₀_le_h₁ : t₀ ≤ h₁
  /-- The bound $h_2$ is at least $t_0$. -/
  t₀_le_h₂ : t₀ ≤ h₂
  /-- The density $f_{T_1}$ is nonnegative on $[t_0, h_1]$. -/
  f₁_nonneg : ∀ s ∈ Icc t₀ h₁, 0 ≤ f₁ s
  /-- The density $f_{T_2}$ is nonnegative on $[t_0, h_2]$. -/
  f₂_nonneg : ∀ u ∈ Icc t₀ h₂, 0 ≤ f₂ u
  /-- The density $f_{T_3}$ is nonnegative on $(t_0, \infty)$. -/
  f₃_nonneg : ∀ r ∈ Ioi t₀, 0 ≤ f₃ r
  /-- The density $f_{T_1}$ is integrable on $[t_0, h_1]$. -/
  f₁_integrable : IntervalIntegrable f₁ volume t₀ h₁
  /-- The density $f_{T_2}$ is integrable on $[t_0, h_2]$. -/
  f₂_integrable : IntervalIntegrable f₂ volume t₀ h₂
  /-- The density $f_{T_3}$ is integrable on $(t_0, \infty)$. -/
  f₃_integrable : IntegrableOn f₃ (Ioi t₀)
  /-- The density $f_{T_1}$ has integral $1$. -/
  f₁_integral : ∫ s in t₀..h₁, f₁ s = 1
  /-- The density $f_{T_2}$ has integral $1$. -/
  f₂_integral : ∫ u in t₀..h₂, f₂ u = 1
  /-- The density $f_{T_3}$ has integral $1$. -/
  f₃_integral : ∫ r in Ioi t₀, f₃ r = 1

/-- **Incidence functions.** A function $G : \mathbb R \to \mathbb R$ is an incidence function if
$G(0) = 0$; $G$ is strictly increasing, $C^2$ and strictly concave on $[0, \infty)$; $G(x)$ has a
finite limit as $x \to \infty$; $G(x) \le x$ for $x \ge 0$; and
$\big(\frac{G(x)}{x} - \frac{G(y)}{y}\big)(G(x) - G(y)) \le 0$ for $x, y > 0$.

Reading the last condition for positive $x$ and $y$, where the quotients are defined, is introduced
here.

Source: as defined on the repository page
[Extinction in a vector-borne SEIRS model with random delays](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/vector-borne-disease-models/vector-borne-seirs-model-with-random-delays/extinction-and-permanence-in-a-vector-borne-seirs-model-with-random-delays.md),
which credits [Divine Wanduku and B. O. Oluyede, *Some asymptotic properties of SEIRS models with
nonlinear incidence and random delays* (Section 2: model and Assumption 2.1, Definition
2.1)][wanduku2020some] (not read; unverified). -/
structure IsIncidence (G : ℝ → ℝ) : Prop where
  /-- $G(0) = 0$. -/
  map_zero : G 0 = 0
  /-- $G$ is strictly increasing on $[0, \infty)$. -/
  strictMonoOn : StrictMonoOn G (Ici 0)
  /-- $G$ is $C^2$ on $[0, \infty)$. -/
  contDiffOn : ContDiffOn ℝ 2 G (Ici 0)
  /-- $G$ is strictly concave on $[0, \infty)$. -/
  strictConcaveOn : StrictConcaveOn ℝ (Ici 0) G
  /-- $G(x)$ has a finite limit as $x \to \infty$. -/
  exists_tendsto : ∃ L : ℝ, Tendsto G atTop (𝓝 L)
  /-- $G(x) \le x$ for $x \ge 0$. -/
  le_self : ∀ x, 0 ≤ x → G x ≤ x
  /-- The ratio condition. -/
  ratio_le : ∀ x y, 0 < x → 0 < y → (G x / x - G y / y) * (G x - G y) ≤ 0

theorem IsIncidence.nonneg {G : ℝ → ℝ} (hG : IsIncidence G) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ G x :=
  hG.map_zero ▸ hG.strictMonoOn.monotoneOn (mem_Ici.2 le_rfl) hx hx

/-- **The saturated incidence function.** For $\theta > 0$, the function
$G(x) = \frac{x}{1 + \theta x}$ is an incidence function.

Source: as stated on the repository page
[Extinction in a vector-borne SEIRS model with random delays](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/vector-borne-disease-models/vector-borne-seirs-model-with-random-delays/extinction-and-permanence-in-a-vector-borne-seirs-model-with-random-delays.md),
which credits [Divine Wanduku and B. O. Oluyede, *Some asymptotic properties of SEIRS models with
nonlinear incidence and random delays* (Section 2: model and Assumption 2.1)][wanduku2020some] (not
read; unverified). -/
theorem isIncidence_div_one_add_mul {θ : ℝ} (hθ : 0 < θ) :
    IsIncidence fun x => x / (1 + θ * x) where
  map_zero := by simp
  strictMonoOn := by
    intro x hx y hy hxy
    have hx' : (0 : ℝ) ≤ x := hx
    have hy' : (0 : ℝ) ≤ y := hy
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  contDiffOn := by
    refine contDiffOn_id.div (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id))
      fun x hx => ?_
    have hx' : (0 : ℝ) ≤ x := hx
    positivity
  strictConcaveOn := by
    refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
    have hx' : (0 : ℝ) ≤ x := hx
    have hy' : (0 : ℝ) ≤ y := hy
    simp only [smul_eq_mul]
    have h1 : 0 < 1 + θ * x := by positivity
    have h2 : 0 < 1 + θ * y := by positivity
    have h3 : 0 < 1 + θ * (a * x + b * y) := by positivity
    rw [mul_div_assoc', mul_div_assoc', div_add_div _ _ h1.ne' h2.ne',
      div_lt_div_iff₀ (by positivity) h3]
    obtain rfl : b = 1 - a := by linarith
    have hne : x - y ≠ 0 := sub_ne_zero.2 hxy
    have hsq : 0 < (x - y) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))
    have key : 0 < θ * a * (1 - a) * (x - y) ^ 2 := by positivity
    nlinarith
  exists_tendsto := by
    refine ⟨1 / θ, ?_⟩
    have h1 : Tendsto (fun x : ℝ => 1 / (x⁻¹ + θ)) atTop (𝓝 (1 / (0 + θ))) :=
      tendsto_const_nhds.div (tendsto_inv_atTop_zero.add_const θ) (by simp [hθ.ne'])
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have := hx.ne'
    field_simp
  le_self := fun x hx => div_le_self hx (by nlinarith)
  ratio_le := by
    intro x y hx hy
    have h1 : 0 < 1 + θ * x := by positivity
    have h2 : 0 < 1 + θ * y := by positivity
    have key : (x / (1 + θ * x) / x - y / (1 + θ * y) / y) * (x / (1 + θ * x) - y / (1 + θ * y)) =
        -(θ * (x - y) ^ 2 / ((1 + θ * x) ^ 2 * (1 + θ * y) ^ 2)) := by
      field_simp
      ring
    rw [key]
    exact neg_nonpos.2 (by positivity)

namespace Parameters

variable (p : Parameters) (G : ℝ → ℝ)

/-- **Constant-delay basic reproduction number.** For an effective contact rate $\beta > 0$, a
natural death rate $\mu > 0$, a disease death rate $d \ge 0$ and a recovery rate $\alpha \ge 0$, the
constant-delay basic reproduction number is $R_0^\ast = \frac{\beta}{\mu + d + \alpha}$.

Source: as defined on the repository page
[Extinction in a vector-borne SEIRS model with random delays](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/vector-borne-disease-models/vector-borne-seirs-model-with-random-delays/extinction-and-permanence-in-a-vector-borne-seirs-model-with-random-delays.md),
which credits [Divine Wanduku and B. O. Oluyede, *Some asymptotic properties of SEIRS models with
nonlinear incidence and random delays* (Section 2 and Theorem 4.1)][wanduku2020some] (not read;
unverified). -/
noncomputable def basicReproductionNumber : ℝ :=
  p.β / (p.μ + p.d + p.α)

/-- **Expected survival probability rate of the parasite.** For a vector death rate $\mu_v \ge 0$, a
natural death rate $\mu > 0$ of the hosts, a time $t_0 \ge 0$, bounds $h_1, h_2 \ge t_0$ and
probability densities $f_{T_1}$ on $[t_0, h_1]$ and $f_{T_2}$ on $[t_0, h_2]$ of the incubation
periods $T_1$ in the vector and $T_2$ in the host, the expected survival probability rate of the
parasite over its life cycle is

$$\mathbb E\big(e^{-(\mu_v T_1 + \mu T_2)}\big) = \int_{t_0}^{h_2} \int_{t_0}^{h_1}
e^{-\mu_v s - \mu u} f_{T_1}(s) f_{T_2}(u)\, ds\, du.$$

Source: as defined on the repository page
[Extinction in a vector-borne SEIRS model with random delays](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/vector-borne-disease-models/vector-borne-seirs-model-with-random-delays/extinction-and-permanence-in-a-vector-borne-seirs-model-with-random-delays.md),
which credits [Divine Wanduku and B. O. Oluyede, *Some asymptotic properties of SEIRS models with
nonlinear incidence and random delays* (Section 2 and Theorem 4.1)][wanduku2020some] (not read;
unverified). -/
noncomputable def expectedSurvival : ℝ :=
  ∫ u in p.t₀..p.h₂, ∫ s in p.t₀..p.h₁, exp (-(p.μv * s) - p.μ * u) * p.f₁ s * p.f₂ u

-- The force of infection `∫_{t₀}^{h₁} f₁(s) e^{-μ_v s} G(I(t - s)) ds`.
@[nolint docBlame]
noncomputable def force (I : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in p.t₀..p.h₁, p.f₁ s * exp (-(p.μv * s)) * G (I (t - s))

-- The delayed incidence
-- `∫_{t₀}^{h₂} ∫_{t₀}^{h₁} f₂(u) f₁(s) e^{-μ_v s - μ u} S(t - u) G(I(t - s - u)) ds du`.
@[nolint docBlame]
noncomputable def delayedIncidence (S I : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in p.t₀..p.h₂, ∫ s in p.t₀..p.h₁,
    p.f₂ u * p.f₁ s * exp (-(p.μv * s) - p.μ * u) * S (t - u) * G (I (t - s - u))

-- The return from immunity `∫_{t₀}^∞ f₃(r) e^{-μ r} I(t - r) dr`.
@[nolint docBlame]
noncomputable def immunityReturn (I : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ r in Ioi p.t₀, p.f₃ r * exp (-(p.μ * r)) * I (t - r)

/-- **Solutions of the vector-borne SEIRS model with random delays.** Let $B = \mu$ be the host
birth rate, $\mu > 0$ the natural death rate, $d \ge 0$ the disease death rate, $\alpha \ge 0$ the
recovery rate, $\mu_v \ge 0$ the vector death rate and $\beta > 0$ the effective contact rate, let
$t_0 \ge 0$ be the initial time and $h_1, h_2 \ge t_0$ bounds, let $f_{T_1}$, $f_{T_2}$ and
$f_{T_3}$ be probability densities on $[t_0, h_1]$, $[t_0, h_2]$ and $(t_0, \infty)$ of the
incubation periods in the vector and in the host and of the immunity period, and let
$G : \mathbb R \to \mathbb R$ be the incidence function. Functions
$S, E, I, R : \mathbb R \to \mathbb R$ form a solution if they are continuous, $I$ is bounded on
$(-\infty, t_0]$, and at every $t \ge t_0$ they have the right derivatives

$$\frac{dS}{dt} = B - \beta S(t) \int_{t_0}^{h_1} f_{T_1}(s) e^{-\mu_v s} G(I(t - s))\, ds -
\mu S(t) + \alpha \int_{t_0}^{\infty} f_{T_3}(r) e^{-\mu r} I(t - r)\, dr,$$

$$\frac{dE}{dt} = \beta S(t) \int_{t_0}^{h_1} f_{T_1}(s) e^{-\mu_v s} G(I(t - s))\, ds -
\mu E(t) - \beta \int_{t_0}^{h_2} \int_{t_0}^{h_1} f_{T_2}(u) f_{T_1}(s) e^{-\mu_v s - \mu u}
S(t - u) G(I(t - s - u))\, ds\, du,$$

$$\frac{dI}{dt} = \beta \int_{t_0}^{h_2} \int_{t_0}^{h_1} f_{T_2}(u) f_{T_1}(s)
e^{-\mu_v s - \mu u} S(t - u) G(I(t - s - u))\, ds\, du - (\mu + d + \alpha) I(t),$$

$$\frac{dR}{dt} = \alpha I(t) - \mu R(t) - \alpha \int_{t_0}^{\infty} f_{T_3}(r) e^{-\mu r}
I(t - r)\, dr;$$

their values for $t < t_0$ form the initial history. The definition does not require $G$ to satisfy
the conditions of an incidence function.

The page displays only the equations for $S$ and $I$ and uses the total population
$N = S + E + I + R$; taking the equations for $E$ and $R$ as the balances of the transfers in the
equations for $S$ and $I$, reading the fading-memory initial histories as continuous histories with
$I$ bounded, and requiring right derivatives at every $t \ge t_0$ are introduced here.

Source: as defined on the repository page
[Extinction in a vector-borne SEIRS model with random delays](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/vector-borne-disease-models/vector-borne-seirs-model-with-random-delays/extinction-and-permanence-in-a-vector-borne-seirs-model-with-random-delays.md),
which credits [Divine Wanduku and B. O. Oluyede, *Some asymptotic properties of SEIRS models with
nonlinear incidence and random delays* (Section 2: model and Assumption 2.1, Definition
2.1)][wanduku2020some] (not read; unverified). -/
structure IsSolution (S E I R : ℝ → ℝ) : Prop where
  /-- $S$ is continuous. -/
  continuous_S : Continuous S
  /-- $E$ is continuous. -/
  continuous_E : Continuous E
  /-- $I$ is continuous. -/
  continuous_I : Continuous I
  /-- $R$ is continuous. -/
  continuous_R : Continuous R
  /-- $I$ is bounded on $(-\infty, t_0]$. -/
  bddAbove_history : BddAbove ((fun t => |I t|) '' Iic p.t₀)
  /-- The equation for $S$. -/
  hasDerivWithinAt_S : ∀ t, p.t₀ ≤ t → HasDerivWithinAt S
    (p.B - p.β * S t * p.force G I t - p.μ * S t + p.α * p.immunityReturn I t) (Ici t) t
  /-- The equation for $E$. -/
  hasDerivWithinAt_E : ∀ t, p.t₀ ≤ t → HasDerivWithinAt E
    (p.β * S t * p.force G I t - p.μ * E t - p.β * p.delayedIncidence G S I t) (Ici t) t
  /-- The equation for $I$. -/
  hasDerivWithinAt_I : ∀ t, p.t₀ ≤ t → HasDerivWithinAt I
    (p.β * p.delayedIncidence G S I t - (p.μ + p.d + p.α) * I t) (Ici t) t
  /-- The equation for $R$. -/
  hasDerivWithinAt_R : ∀ t, p.t₀ ≤ t → HasDerivWithinAt R
    (p.α * I t - p.μ * R t - p.α * p.immunityReturn I t) (Ici t) t

/-- **Positive solutions.** For the vector-borne SEIRS model with initial time $t_0$ and a function
$G : \mathbb R \to \mathbb R$ as its incidence function, a solution $(S, E, I, R)$ is positive if
$S(t) > 0$ and $I(t) > 0$ for every $t$, and $E(t) > 0$ and $R(t) > 0$ for every $t \ge t_0$. The
definition does not require $G$ to satisfy the conditions of an incidence function.

Source: as defined on the repository page
[Extinction in a vector-borne SEIRS model with random delays](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/vector-borne-disease-models/vector-borne-seirs-model-with-random-delays/extinction-and-permanence-in-a-vector-borne-seirs-model-with-random-delays.md),
which credits [Divine Wanduku and B. O. Oluyede, *Some asymptotic properties of SEIRS models with
nonlinear incidence and random delays* (Section 2: model and Assumption 2.1, Definition
2.1)][wanduku2020some] (not read; unverified). -/
def IsPositiveSolution (S E I R : ℝ → ℝ) : Prop :=
  p.IsSolution G S E I R ∧ (∀ t, 0 < S t ∧ 0 < I t) ∧ ∀ t, p.t₀ ≤ t → 0 < E t ∧ 0 < R t

theorem basicReproductionNumber_def :
    p.basicReproductionNumber = p.β / (p.μ + p.d + p.α) := by
  rw [basicReproductionNumber]

theorem expectedSurvival_def : p.expectedSurvival =
    ∫ u in p.t₀..p.h₂, ∫ s in p.t₀..p.h₁, exp (-(p.μv * s) - p.μ * u) * p.f₁ s * p.f₂ u := by
  rw [expectedSurvival]

theorem force_def (I : ℝ → ℝ) (t : ℝ) :
    p.force G I t = ∫ s in p.t₀..p.h₁, p.f₁ s * exp (-(p.μv * s)) * G (I (t - s)) := by
  rw [force]

theorem delayedIncidence_def (S I : ℝ → ℝ) (t : ℝ) :
    p.delayedIncidence G S I t = ∫ u in p.t₀..p.h₂, ∫ s in p.t₀..p.h₁,
      p.f₂ u * p.f₁ s * exp (-(p.μv * s) - p.μ * u) * S (t - u) * G (I (t - s - u)) := by
  rw [delayedIncidence]

theorem immunityReturn_def (I : ℝ → ℝ) (t : ℝ) :
    p.immunityReturn I t = ∫ r in Ioi p.t₀, p.f₃ r * exp (-(p.μ * r)) * I (t - r) := by
  rw [immunityReturn]

theorem isPositiveSolution_def (S E I R : ℝ → ℝ) :
    p.IsPositiveSolution G S E I R ↔
      p.IsSolution G S E I R ∧ (∀ t, 0 < S t ∧ 0 < I t) ∧ ∀ t, p.t₀ ≤ t → 0 < E t ∧ 0 < R t := by
  rw [IsPositiveSolution]

/-! ### The total population -/

/-- **Equation of the total population.** For the vector-borne SEIRS model with host birth rate $B$,
natural death rate $\mu$, disease death rate $d$ and initial time $t_0$, an incidence function $G$
and a solution $(S, E, I, R)$, the total population $N = S + E + I + R$ has, at every $t \ge t_0$,
the right derivative $B - \mu N(t) - d I(t)$.

Source: derived here from the repository page
[Extinction in a vector-borne SEIRS model with random delays](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/vector-borne-disease-models/vector-borne-seirs-model-with-random-delays/extinction-and-permanence-in-a-vector-borne-seirs-model-with-random-delays.md),
which credits [Divine Wanduku and B. O. Oluyede, *Some asymptotic properties of SEIRS models with
nonlinear incidence and random delays* (Theorems 3.1–3.3)][wanduku2020some] (not read; unverified).
-/
theorem hasDerivWithinAt_total {S E I R : ℝ → ℝ} (h : p.IsSolution G S E I R) {t : ℝ}
    (ht : p.t₀ ≤ t) :
    HasDerivWithinAt (fun τ => S τ + E τ + I τ + R τ)
      (p.B - p.μ * (S t + E t + I t + R t) - p.d * I t) (Ici t) t := by
  have h4 := HasDerivWithinAt.add (HasDerivWithinAt.add (HasDerivWithinAt.add
    (h.hasDerivWithinAt_S t ht) (h.hasDerivWithinAt_E t ht)) (h.hasDerivWithinAt_I t ht))
    (h.hasDerivWithinAt_R t ht)
  refine HasDerivWithinAt.congr_deriv h4 ?_
  ring

-- The total population is bounded above by the solution of `N' = B - μ N` with the same value
-- at `t₁`.
theorem total_le {S E I R : ℝ → ℝ} (h : p.IsPositiveSolution G S E I R) {t₁ t : ℝ}
    (ht₁ : p.t₀ ≤ t₁) (ht : t₁ ≤ t) :
    S t + E t + I t + R t ≤ (S t₁ + E t₁ + I t₁ + R t₁) * exp (-p.μ * (t - t₁)) +
      p.B / p.μ * (1 - exp (-p.μ * (t - t₁))) := by
  obtain ⟨hsol, hSI, hER⟩ := h
  have hμ := p.μ_pos
  have hd := p.d_nonneg
  have key := le_gronwallBound_of_liminf_deriv_right_le (f := fun τ => S τ + E τ + I τ + R τ)
    (f' := fun τ => p.B - p.μ * (S τ + E τ + I τ + R τ) - p.d * I τ)
    (δ := S t₁ + E t₁ + I t₁ + R t₁) (K := -p.μ) (ε := p.B) (a := t₁) (b := t)
    (((hsol.continuous_S.add hsol.continuous_E).add hsol.continuous_I).add
      hsol.continuous_R).continuousOn
    (fun x hx _r hr => (p.hasDerivWithinAt_total G hsol (ht₁.trans hx.1)).liminf_right_slope_le
      hr) le_rfl
    (fun x _ => by nlinarith [(hSI x).2]) t ⟨ht, le_rfl⟩
  rw [gronwallBound_of_K_ne_0 (by linarith : -p.μ ≠ 0)] at key
  calc S t + E t + I t + R t ≤ _ := key
    _ = _ := by field_simp; ring

-- The total population is bounded below by the solution of `N' = B - (μ + d) N` with the same
-- value at `t₁`.
private theorem le_total {S E I R : ℝ → ℝ} (h : p.IsPositiveSolution G S E I R) {t₁ t : ℝ}
    (ht₁ : p.t₀ ≤ t₁) (ht : t₁ ≤ t) :
    (S t₁ + E t₁ + I t₁ + R t₁) * exp (-(p.μ + p.d) * (t - t₁)) +
      p.B / (p.μ + p.d) * (1 - exp (-(p.μ + p.d) * (t - t₁))) ≤ S t + E t + I t + R t := by
  obtain ⟨hsol, hSI, hER⟩ := h
  have hμ := p.μ_pos
  have hd := p.d_nonneg
  have key := le_gronwallBound_of_liminf_deriv_right_le
    (f := fun τ => -(S τ + E τ + I τ + R τ))
    (f' := fun τ => -(p.B - p.μ * (S τ + E τ + I τ + R τ) - p.d * I τ))
    (δ := -(S t₁ + E t₁ + I t₁ + R t₁)) (K := -(p.μ + p.d)) (ε := -p.B) (a := t₁) (b := t)
    ((((hsol.continuous_S.add hsol.continuous_E).add hsol.continuous_I).add
      hsol.continuous_R).neg.continuousOn)
    (fun x hx _r hr =>
      (p.hasDerivWithinAt_total G hsol (ht₁.trans hx.1)).neg.liminf_right_slope_le hr) le_rfl
    (fun x hx => by
      have hS := (hSI x).1
      have hE := (hER x (ht₁.trans hx.1)).1
      have hR := (hER x (ht₁.trans hx.1)).2
      nlinarith) t ⟨ht, le_rfl⟩
  rw [gronwallBound_of_K_ne_0 (by linarith : -(p.μ + p.d) ≠ 0)] at key
  have hμd : p.μ + p.d ≠ 0 := by linarith
  have : -(S t + E t + I t + R t) ≤ -((S t₁ + E t₁ + I t₁ + R t₁) * exp (-(p.μ + p.d) * (t - t₁)) +
      p.B / (p.μ + p.d) * (1 - exp (-(p.μ + p.d) * (t - t₁)))) := by
    calc -(S t + E t + I t + R t) ≤ _ := key
      _ = _ := by field_simp; ring
  linarith

/-- **Upper bound for the total population.** For the vector-borne SEIRS model with host birth rate
$B$ and natural death rate $\mu > 0$, an incidence function $G$ and a positive solution
$(S, E, I, R)$, the total population $N = S + E + I + R$ satisfies
$\limsup_{t \to \infty} N(t) \le B/\mu$.

Source: as stated on the repository page
[Extinction in a vector-borne SEIRS model with random delays](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/vector-borne-disease-models/vector-borne-seirs-model-with-random-delays/extinction-and-permanence-in-a-vector-borne-seirs-model-with-random-delays.md),
which credits [Divine Wanduku and B. O. Oluyede, *Some asymptotic properties of SEIRS models with
nonlinear incidence and random delays* (Theorems 3.1–3.3)][wanduku2020some] (not read; unverified).
-/
theorem limsup_total_le {S E I R : ℝ → ℝ} (h : p.IsPositiveSolution G S E I R) :
    limsup (fun t => S t + E t + I t + R t) atTop ≤ p.B / p.μ := by
  have hμ := p.μ_pos
  set N₀ := S p.t₀ + E p.t₀ + I p.t₀ + R p.t₀
  have hexp : Tendsto (fun t => exp (-p.μ * (t - p.t₀))) atTop (𝓝 0) := by
    have : Tendsto (fun t => -p.μ * (t - p.t₀)) atTop atBot := by
      have h1 : Tendsto (fun t => t - p.t₀) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_id
      exact h1.const_mul_atTop_of_neg (by linarith)
    exact Real.tendsto_exp_atBot.comp this
  have hb : Tendsto (fun t => N₀ * exp (-p.μ * (t - p.t₀)) +
      p.B / p.μ * (1 - exp (-p.μ * (t - p.t₀)))) atTop (𝓝 (p.B / p.μ)) := by
    have h1 : Tendsto (fun t => N₀ * exp (-p.μ * (t - p.t₀))) atTop (𝓝 (N₀ * 0)) :=
      hexp.const_mul N₀
    have h2 : Tendsto (fun t => p.B / p.μ * (1 - exp (-p.μ * (t - p.t₀)))) atTop
        (𝓝 (p.B / p.μ * (1 - 0))) :=
      (tendsto_const_nhds.sub hexp).const_mul (p.B / p.μ)
    simpa using h1.add h2
  have hle : ∀ᶠ t in atTop, S t + E t + I t + R t ≤ N₀ * exp (-p.μ * (t - p.t₀)) +
      p.B / p.μ * (1 - exp (-p.μ * (t - p.t₀))) :=
    eventually_atTop.2 ⟨p.t₀, fun t ht => p.total_le G h le_rfl ht⟩
  have hpos : ∀ᶠ t in atTop, (0 : ℝ) ≤ S t + E t + I t + R t := by
    refine eventually_atTop.2 ⟨p.t₀, fun t ht => ?_⟩
    have h1 := (h.2.1 t).1
    have h2 := (h.2.1 t).2
    have h3 := (h.2.2 t ht).1
    have h4 := (h.2.2 t ht).2
    positivity
  calc limsup (fun t => S t + E t + I t + R t) atTop
      ≤ limsup (fun t => N₀ * exp (-p.μ * (t - p.t₀)) +
          p.B / p.μ * (1 - exp (-p.μ * (t - p.t₀)))) atTop :=
        limsup_le_limsup hle (isCoboundedUnder_le_of_eventually_le atTop hpos)
          hb.isBoundedUnder_le
    _ = p.B / p.μ := hb.limsup_eq

/-- **Positively invariant band of the total population.** For the vector-borne SEIRS model with
host birth rate $B$, natural death rate $\mu > 0$, disease death rate $d \ge 0$ and initial time
$t_0$, an incidence function $G$ and a positive solution $(S, E, I, R)$, if the total population
$N = S + E + I + R$ satisfies $B/(\mu + d) \le N(t_1) \le B/\mu$ at some time $t_1 \ge t_0$, then
$B/(\mu + d) \le N(t) \le B/\mu$ for every $t \ge t_1$.

Source: as stated on the repository page
[Extinction in a vector-borne SEIRS model with random delays](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/vector-borne-disease-models/vector-borne-seirs-model-with-random-delays/extinction-and-permanence-in-a-vector-borne-seirs-model-with-random-delays.md),
which credits [Divine Wanduku and B. O. Oluyede, *Some asymptotic properties of SEIRS models with
nonlinear incidence and random delays* (Theorems 3.1–3.3)][wanduku2020some] (not read; unverified).
-/
theorem total_mem_Icc {S E I R : ℝ → ℝ} (h : p.IsPositiveSolution G S E I R) {t₁ : ℝ}
    (ht₁ : p.t₀ ≤ t₁)
    (hN : S t₁ + E t₁ + I t₁ + R t₁ ∈ Icc (p.B / (p.μ + p.d)) (p.B / p.μ)) {t : ℝ}
    (ht : t₁ ≤ t) :
    S t + E t + I t + R t ∈ Icc (p.B / (p.μ + p.d)) (p.B / p.μ) := by
  have hμ := p.μ_pos
  have hd := p.d_nonneg
  have hup := p.total_le G h ht₁ ht
  have hlo := p.le_total G h ht₁ ht
  have he1 : 0 < exp (-p.μ * (t - t₁)) := exp_pos _
  have he1' : exp (-p.μ * (t - t₁)) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
  have he2 : 0 < exp (-(p.μ + p.d) * (t - t₁)) := exp_pos _
  have he2' : exp (-(p.μ + p.d) * (t - t₁)) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
  constructor
  · nlinarith [hN.1]
  · nlinarith [hN.2]

end Parameters

end Domains.Biology.Epidemiology.VectorBorneSEIRS
