/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.McKendrickVonFoerster
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Optimal distancing and vaccination for an epidemic structured by time since infection

d'Onofrio, Iannelli, Manfredi and Marinoschi control an SIRS-type epidemic whose infected
individuals are structured by the time since infection `x ∈ [0, x₊]`, `x₊ < ∞`. With the
susceptible fraction `s(t)`, the density `Y(t, x)` of infected individuals (written here with the
time first, as in `Domains.Biology.Epidemiology.McKendrickVonFoerster`), infectivity `β₀(x) ≥ 0`,
removal hazard `γ(x)` with survival `Γ(x) = exp (-∫₀ˣ γ)`, turnover `δ`, a contact control `c(t)`
and a vaccination rate `v(t)` (successful immunizations per head), the state system is

  `s' = -v + δ (1 - s)`,  `(∂ₜ + ∂ₓ) Y = -γ(x) Y`,
  for `t > 0`, `Y(t, 0) = c(t) s(t) ∫₀^{x₊} β₀(x) Y(t, x) dx`,

with `s(0) = 1` and `Y(0, x) = Y₀(x)`. The force of infection `Z(t) = ∫₀^{x₊} β₀ Y(t, ·)` solves
the Volterra equation `Z(t) = ∫₀ᵗ c(σ) s(σ) β₀(t - σ) Γ(t - σ) Z(σ) dσ + F(t)` with
`F(t) = ∫₀^∞ β₀(x + t) Γ(x + t) Y₀(x) / Γ(x) dx` (`β₀`, `Γ` and `Y₀` extended by zero outside
`[0, x₊]`), and `s(t) = 1 - ∫₀ᵗ e^{-δ (t - σ)} v(σ) dσ ≥ e^{-δ t}` when `v ≤ δ`.

Admissible controls have `c₋ ≤ c ≤ c₀` on `[0, T]`, `v = 0` before the vaccine arrives at `T₁`
and `0 ≤ v ≤ δ` on `[T₁, T]`. The cost is
`Φ(c, v) = A₀ ∫₀ᵀ c s Z + A₁ ∫₀ᵀ Q(c) + ∫₀ᵀ (A₂₁ v + A₂₂ v² / 2)`.

Recorded here (`optimal_distancing_vaccination`), under all the data and cost hypotheses of the
theorem below: for every admissible pair the state system has a solution, unique on
`[0, T] × [0, x₊]`, whose force of infection solves the Volterra equation, is Lipschitz on `[0, T]`
(`Z ∈ W^{1,∞}(0, T)`) and satisfies `0 ≤ Z ≤ ‖β₀‖_∞ ‖Y₀‖_{L¹} e^{c₀ ‖β₀‖_∞ T}`;
an optimal pair exists; and every optimal pair satisfies the first-order conditions written with
the clipped inverse `clippedInverse`, for the unique continuous solution of the backward dual
system `IsDualSolution`.

## Conventions

* The age domain of `McKendrickVonFoerster.IsSolution` is `[0, ∞)`. The state system extends the
  removal hazard by `0` beyond `x₊` and the initial profile by `0` beyond `x₊`. Characteristic
  segments that end at ages in `[0, x₊]` stay in `[0, x₊]`, and the force of infection reads only
  ages in `(0, x₊)`, so the extension changes nothing on `[0, T] × [0, x₊]`; uniqueness is stated
  there.
* `Γ` is `exp (-∫₀ˣ γ)` on `[0, x₊)` and `0` elsewhere: the source notes that its hypotheses
  give `Γ(x₊) = 0`, and extends `Γ` by zero outside `[0, x₊]`.
* The source's `L^∞` controls are measurable functions satisfying the box constraints at every
  time of `[0, T]`; every admissible `L^∞` class has such a representative. The first-order
  conditions hold almost everywhere, as in the source: controls that differ on a null set give the
  same `s`, `Z` and cost, and the same `Y(t, ·)` almost everywhere in age for each `t`.
* `L¹_loc(0, x₊)` is read as integrability on every `[0, x]` with `x < x₊`, which `Γ(x) > 0`
  for `x < x₊` requires, and `‖Y₀‖` in the source's bound as the `L¹` norm, the norm its
  estimate `‖F‖_∞ ≤ ‖β₀‖_∞ ‖Y₀‖` uses. The bound is stated for every upper bound `B` of `β₀` on
  `[0, x₊]`, which is equivalent to stating it for `B = ‖β₀‖_∞`.
* The source's displayed Lipschitz constant of `Z` omits the factor `c₀` of its own kernel
  estimate, so only the Lipschitz property is recorded.

Sources: A. d'Onofrio, M. Iannelli, P. Manfredi, G. Marinoschi, "Optimal Epidemic Control by
Social Distancing and Vaccination of an Infection Structured by Time Since Infection: The
COVID-19 Case Study", SIAM J. Appl. Math. 84 (2024), S199–S224,
`https://doi.org/10.1137/22m1499406`; arXiv:2405.06628 (2024),
`https://doi.org/10.48550/arXiv.2405.06628`, Section 2 (state system and assumptions (9)–(11)),
Section 3 (cost, admissible controls), Section 4 (Volterra equation, its a priori bounds and the
existence theorem) and Section 5 (assumption (34), dual system, normal-cone lemma and the
first-order optimality theorem).
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.InfectionAgeDistancingVaccinationWanted

open MeasureTheory Set
open Domains.Biology.Epidemiology

/-- The survival-to-removal function `Γ(x) = exp (-∫₀ˣ γ)` for `0 ≤ x < x₊`, and `0` elsewhere:
its value `0` at `x₊` is the one the source's hypothesis `∫₀^{x₊} γ = ∞` gives, and outside
`[0, x₊]` it is the source's extension by zero. -/
noncomputable def survival (xp : ℝ) (γ : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ∈ Ico 0 xp then Real.exp (-∫ y in (0 : ℝ)..x, γ y) else 0

/-- The force of infection `Z(t) = ∫₀^{x₊} β₀(x) Y(t, x) dx` of the infected density `Y` at
time `t`. -/
noncomputable def forceOfInfection (xp : ℝ) (β₀ : ℝ → ℝ) (Y : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in Ioo 0 xp, β₀ x * Y t x

/-- The forcing term `F(t) = ∫₀^∞ β₀(x + t) Γ(x + t) Y₀(x) / Γ(x) dx` of the Volterra equation:
the infectivity at time `t` of the initially infected cohort. Since `Γ` vanishes outside
`[0, x₊)`, the integrand vanishes where `x + t ≥ x₊`, which is the source's extension of `β₀`,
`Γ` and `Y₀` by zero. -/
noncomputable def initialForcing (xp : ℝ) (β₀ γ Y₀ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in Ioi 0, β₀ (x + t) * survival xp γ (x + t) * (Y₀ x / survival xp γ x)

/-- A control pair `(c, v)` is admissible: both are measurable, `c₋ ≤ c(t) ≤ c₀` on `[0, T]`,
`v(t) = 0` on `[0, T₁)` (before the vaccine arrives) and `0 ≤ v(t) ≤ δ` on `[T₁, T]`. This is
the source's set `𝒰`. -/
def IsAdmissible (cm c0 δ T₁ T : ℝ) (c v : ℝ → ℝ) : Prop :=
  Measurable c ∧ Measurable v ∧ (∀ t ∈ Icc 0 T, c t ∈ Icc cm c0) ∧
    (∀ t ∈ Ico 0 T₁, v t = 0) ∧ ∀ t ∈ Icc T₁ T, v t ∈ Icc 0 δ

/-- `(s, Y)` solves the state system on `[0, T]` for the controls `(c, v)`:

* `s` is continuous on `[0, T]` and `s(t) = 1 + ∫₀ᵗ (-v + δ (1 - s))`, the integral form of
  `s' = -v + δ (1 - s)`, `s(0) = 1`;
* `Y` solves `(∂ₜ + ∂ₓ) Y = -γ(x) Y` along characteristics in the sense of
  `McKendrickVonFoerster.IsSolution`, with initial profile `Y₀` and inflow
  `Y(t, 0) = c(t) s(t) ∫₀^{x₊} β₀(x) Y(t, x) dx`, with `γ` and `Y₀` extended by `0` beyond `x₊`
  (the module's Conventions);
* `x ↦ Y(t, x)` is integrable on `(0, x₊)` for every `t ∈ [0, T]`. -/
structure IsStateSolution (xp δ T : ℝ) (β₀ γ Y₀ c v s : ℝ → ℝ) (Y : ℝ → ℝ → ℝ) : Prop where
  /-- The susceptible fraction is continuous on `[0, T]`. -/
  continuousOn_s : ContinuousOn s (Icc 0 T)
  /-- The susceptible equation `s' = -v + δ (1 - s)`, `s(0) = 1`, in integral form. -/
  susceptible : ∀ t ∈ Icc 0 T, s t = 1 + ∫ τ in (0 : ℝ)..t, (-v τ + δ * (1 - s τ))
  /-- The transport equation with removal, its initial profile and its inflow at age `0`. -/
  transport : McKendrickVonFoerster.IsSolution T
    (fun t x => -(Set.indicator (Ico 0 xp) γ x * Y t x)) (Set.indicator (Icc 0 xp) Y₀)
    (fun t => c t * s t * forceOfInfection xp β₀ Y t) Y
  /-- The infected density is integrable over the ages `(0, x₊)` at every time of `[0, T]`. -/
  integrableOn : ∀ t ∈ Icc 0 T, IntegrableOn (Y t) (Ioo 0 xp)

/-- The cost `Φ = A₀ ∫₀ᵀ c s Z + A₁ ∫₀ᵀ Q(c) + ∫₀ᵀ (A₂₁ v + A₂₂ v² / 2)`: new infections, the
social cost of distancing and the cost of vaccination. -/
noncomputable def cost (A₀ A₁ A₂₁ A₂₂ T : ℝ) (Q c v s Z : ℝ → ℝ) : ℝ :=
  A₀ * (∫ t in (0 : ℝ)..T, c t * s t * Z t) + A₁ * (∫ t in (0 : ℝ)..T, Q (c t)) +
    ∫ t in (0 : ℝ)..T, (A₂₁ * v t + A₂₂ / 2 * v t ^ 2)

/-- An optimal pair: `(c, v)` is admissible and, for every state `(s, Y)` of `(c, v)`, its cost is
at most that of every admissible pair `(c', v')` with any of its states `(s', Y')`. -/
def IsOptimal (xp δ cm c0 T₁ T A₀ A₁ A₂₁ A₂₂ : ℝ) (β₀ γ Y₀ Q c v : ℝ → ℝ) : Prop :=
  IsAdmissible cm c0 δ T₁ T c v ∧
    ∀ (s : ℝ → ℝ) (Y : ℝ → ℝ → ℝ), IsStateSolution xp δ T β₀ γ Y₀ c v s Y →
      ∀ (c' v' s' : ℝ → ℝ) (Y' : ℝ → ℝ → ℝ), IsAdmissible cm c0 δ T₁ T c' v' →
        IsStateSolution xp δ T β₀ γ Y₀ c' v' s' Y' →
          cost A₀ A₁ A₂₁ A₂₂ T Q c v s (forceOfInfection xp β₀ Y) ≤
            cost A₀ A₁ A₂₁ A₂₂ T Q c' v' s' (forceOfInfection xp β₀ Y')

/-- `(p, q)` solves the backward dual system of the state `(s, Z)` under the contact control `c`:
both are continuous on `[0, T]`,
`q(t) = ∫ₜᵀ c(σ) s(σ) β₀(σ - t) Γ(σ - t) q(σ) dσ + A₀` on `[0, T]`, and `p(T) = 0` with
`-p' + δ p = q c Z` in integral form, `p(t) = p(T) - ∫ₜᵀ (δ p - q c Z)`. -/
def IsDualSolution (xp δ T A₀ : ℝ) (β₀ γ c s Z p q : ℝ → ℝ) : Prop :=
  ContinuousOn p (Icc 0 T) ∧ ContinuousOn q (Icc 0 T) ∧ p T = 0 ∧
    ∀ t ∈ Icc 0 T,
      q t = (∫ σ in t..T, c σ * s σ * β₀ (σ - t) * survival xp γ (σ - t) * q σ) + A₀ ∧
        p t = p T - ∫ σ in t..T, (δ * p σ - q σ * c σ * Z σ)

/-- The clipped inverse `𝓛[f, a, b]` of `f` on `[a, b]`. Assume `a ≤ b` and `f` continuous and
strictly increasing on `[a, b]`. Then its value at `x` is `a` for `x < f(a)`, `b` for `x > f(b)`,
and the preimage `f⁻¹(x)` in `[a, b]` for `f(a) ≤ x ≤ f(b)`; it is the pointwise inverse of `f`
plus the normal cone of `[a, b]` (the source's normal-cone lemma). -/
noncomputable def clippedInverse (f : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  if x < f a then a else if f b < x then b else Function.invFunOn f (Icc a b) x

/-- **Optimal distancing and vaccination for an epidemic structured by time since infection**
(d'Onofrio, Iannelli, Manfredi and Marinoschi). Let `x₊ > 0`, `0 ≤ δ`, `0 < c₋ ≤ c₀` and
`0 ≤ T₁ ≤ T`. Assume `β₀ ≥ 0` is Lipschitz on `[0, x₊]` (`β₀ ∈ W^{1,∞}(0, x₊)`); `γ ≥ 0` a.e. on
`(0, x₊)`, integrable on every `[0, x]` with `x < x₊`, with `∫₀^{x₊} γ = ∞` and `γ Γ ∈ L^∞`;
`Y₀ ≥ 0` a.e. on `(0, x₊)` with `Y₀ / Γ ∈ L^∞` (the source's (9)–(11)); `Q` of class `C¹` and
strictly convex on `[c₋, c₀]` (the source's (34)); and `A₀, A₁, A₂₁, A₂₂ > 0` with `A₂₂ < A₂₁`.
Then:

1. for every admissible `(c, v)` the state system has a solution `(s, Y)`, two solutions agree on
   `[0, T]` and `[0, T] × [0, x₊]`, and every solution has
   `s(t) = 1 - ∫₀ᵗ e^{-δ (t - σ)} v(σ) dσ ≥ e^{-δ t}`, and its force of infection `Z` solves the
   Volterra equation, is Lipschitz on `[0, T]` and satisfies
   `0 ≤ Z(t) ≤ B ‖Y₀‖_{L¹} e^{c₀ B T}` for every upper bound `B` of `β₀` on `[0, x₊]`;
2. an optimal pair exists;
3. for every optimal pair `(c*, v*)` with state `(s*, Y*)` and force of infection `Z*`, the dual
   system has a solution, two solutions agree on `[0, T]`, and every solution `(p, q)` has
   `q(T) = A₀`, `p(t) = ∫ₜᵀ e^{δ (t - σ)} q(σ) c*(σ) Z*(σ) dσ`, and, with `E₁ = -q s* Z*`,
   `E₂ = p - A₂₁`, `f₁ = A₁ Q'` and `f₂(v) = A₂₂ v`,
   `c* = 𝓛[f₁, c₋, c₀](E₁)` a.e. on `[0, T]`, `v* = 0` a.e. on `[0, T₁]` and
   `v* = 𝓛[f₂, 0, δ](E₂)` a.e. on `[T₁, T]`.

The hypotheses named with a leading `_` are ones the source states or assumes and the result
does not need: `x₊ > 0` (the source's setting; for `x₊ ≤ 0` every force of infection vanishes);
`∫₀^{x₊} γ = ∞` (`survival` vanishes at `x₊` by definition, and `Γ` enters only through
integrals); the positivity of `A₀` and `A₂₁`, which enter the cost, the dual system and `E₂` only
linearly; and `A₂₂ < A₂₁`, recording the source's `0 < A₂₂ ≪ A₂₁`, where "much smaller" has no
precise meaning. The source calls the four constants relative weights of the cost items. For its
existence theorem it assumes, instead of (34), its (16): `Q` convex and lower semicontinuous on
`(0, c₀]`, `Q(x) → +∞` as `x → 0⁺` and `Q(c₀) = 0`; on `[c₋, c₀]`, (34) gives what that proof
uses. The source takes `c₋ > 0` and `T₁ < T`; the statement assumes `0 < c₋` and
`T₁ ≤ T` (for `0 ≤ T`). It takes `δ` a positive rate; the admissible set needs `0 ≤ δ`. `Q'` on
`[c₋, c₀]` is the derivative within `[c₋, c₀]`.

Source: arXiv:2405.06628, Section 4 (the proposition on the Volterra equation and the existence
theorem) and Section 5 (the proposition on the dual system and the first-order optimality
theorem). -/
theorem_wanted optimal_distancing_vaccination (xp δ cm c0 T₁ T A₀ A₁ A₂₁ A₂₂ : ℝ)
    (β₀ γ Y₀ Q : ℝ → ℝ)
    (_hxp : 0 < xp) (hδ : 0 ≤ δ) (hcm : 0 < cm) (hcmc0 : cm ≤ c0) (hT₁ : 0 ≤ T₁)
    (hT₁T : T₁ ≤ T)
    (hβ₀ : ∀ x ∈ Icc 0 xp, 0 ≤ β₀ x) (hβ₀_lip : ∃ K, LipschitzOnWith K β₀ (Icc 0 xp))
    (hγ : ∀ᵐ x ∂(volume.restrict (Ioo 0 xp)), 0 ≤ γ x)
    (hγ_loc : ∀ x ∈ Ico 0 xp, IntervalIntegrable γ volume 0 x)
    (_hγ_top : ∫⁻ x in Ioo 0 xp, ENNReal.ofReal (γ x) = ⊤)
    (hγΓ : MemLp (fun x => γ x * survival xp γ x) ⊤ (volume.restrict (Ioo 0 xp)))
    (hY₀ : ∀ᵐ x ∂(volume.restrict (Ioo 0 xp)), 0 ≤ Y₀ x)
    (hY₀Γ : MemLp (fun x => Y₀ x / survival xp γ x) ⊤ (volume.restrict (Ioo 0 xp)))
    (hQ : ContDiffOn ℝ 1 Q (Icc cm c0)) (hQ_conv : StrictConvexOn ℝ (Icc cm c0) Q)
    (_hA₀ : 0 < A₀) (hA₁ : 0 < A₁) (_hA₂₁ : 0 < A₂₁) (hA₂₂ : 0 < A₂₂) (_hA₂₂A₂₁ : A₂₂ < A₂₁) :
    (∀ c v : ℝ → ℝ, IsAdmissible cm c0 δ T₁ T c v →
      (∃ (s : ℝ → ℝ) (Y : ℝ → ℝ → ℝ), IsStateSolution xp δ T β₀ γ Y₀ c v s Y) ∧
      (∀ (s s' : ℝ → ℝ) (Y Y' : ℝ → ℝ → ℝ), IsStateSolution xp δ T β₀ γ Y₀ c v s Y →
        IsStateSolution xp δ T β₀ γ Y₀ c v s' Y' →
          (∀ t ∈ Icc 0 T, s t = s' t) ∧ ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 xp, Y t x = Y' t x) ∧
      ∀ (s : ℝ → ℝ) (Y : ℝ → ℝ → ℝ), IsStateSolution xp δ T β₀ γ Y₀ c v s Y →
        (∀ t ∈ Icc 0 T, s t = 1 - ∫ σ in (0 : ℝ)..t, Real.exp (-(δ * (t - σ))) * v σ ∧
          Real.exp (-(δ * t)) ≤ s t) ∧
        (∀ t ∈ Icc 0 T, forceOfInfection xp β₀ Y t =
          (∫ σ in (0 : ℝ)..t, c σ * s σ * β₀ (t - σ) * survival xp γ (t - σ) *
            forceOfInfection xp β₀ Y σ) + initialForcing xp β₀ γ Y₀ t) ∧
        (∃ K, LipschitzOnWith K (forceOfInfection xp β₀ Y) (Icc 0 T)) ∧
        ∀ t ∈ Icc 0 T, 0 ≤ forceOfInfection xp β₀ Y t ∧
          ∀ B, (∀ x ∈ Icc 0 xp, β₀ x ≤ B) →
            forceOfInfection xp β₀ Y t ≤
              B * (∫ x in Ioo 0 xp, Y₀ x) * Real.exp (c0 * B * T)) ∧
    (∃ c v : ℝ → ℝ, IsOptimal xp δ cm c0 T₁ T A₀ A₁ A₂₁ A₂₂ β₀ γ Y₀ Q c v) ∧
    ∀ (c v s : ℝ → ℝ) (Y : ℝ → ℝ → ℝ),
      IsOptimal xp δ cm c0 T₁ T A₀ A₁ A₂₁ A₂₂ β₀ γ Y₀ Q c v →
      IsStateSolution xp δ T β₀ γ Y₀ c v s Y →
        (∃ p q : ℝ → ℝ,
          IsDualSolution xp δ T A₀ β₀ γ c s (forceOfInfection xp β₀ Y) p q) ∧
        (∀ p q p' q' : ℝ → ℝ,
          IsDualSolution xp δ T A₀ β₀ γ c s (forceOfInfection xp β₀ Y) p q →
          IsDualSolution xp δ T A₀ β₀ γ c s (forceOfInfection xp β₀ Y) p' q' →
            ∀ t ∈ Icc 0 T, p t = p' t ∧ q t = q' t) ∧
        ∀ p q : ℝ → ℝ,
          IsDualSolution xp δ T A₀ β₀ γ c s (forceOfInfection xp β₀ Y) p q →
            q T = A₀ ∧
            (∀ t ∈ Icc 0 T, p t = ∫ σ in t..T,
              Real.exp (δ * (t - σ)) * q σ * c σ * forceOfInfection xp β₀ Y σ) ∧
            (∀ᵐ t ∂(volume.restrict (Icc 0 T)),
              c t = clippedInverse (fun y => A₁ * derivWithin Q (Icc cm c0) y) cm c0
                (-(q t * s t * forceOfInfection xp β₀ Y t))) ∧
            (∀ᵐ t ∂(volume.restrict (Icc 0 T₁)), v t = 0) ∧
            ∀ᵐ t ∂(volume.restrict (Icc T₁ T)),
              v t = clippedInverse (fun y => A₂₂ * y) 0 δ (p t - A₂₁)

end WantedExt.Biology.Epidemiology.InfectionAgeDistancingVaccinationWanted
