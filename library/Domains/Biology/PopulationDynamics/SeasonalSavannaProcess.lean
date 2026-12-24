/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.SeasonalSavannaErgodicity
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.LocalProperty
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.Semicontinuity.Defs

/-!
# The seasonal savanna jump process

The waiting time and the new state are sampled jointly: a boundary hit changes season without
burning biomass, while an earlier jump samples losses at the *pre-fire* vegetation and clock.
The law of the sequence of successive jumps is the Ionescu–Tulcea trajectory measure.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace SeasonalSavanna

/-- A season clock is an age `z` and season `i` (`false` dry, `true` wet), with `0 ≤ z < L i`.

Sources: Klimasara and Tyran-Kamińska, *A Model of Seasonal Savanna Dynamics*, (4.2)–(4.4). -/
abbrev Clock (L : Bool → ℝ) := {zi : ℝ × Bool // zi.1 ∈ Ico 0 (L zi.2)}

/-- Physical populations are woody and grass biomass together with grazers and browsers. In the
herbivore model (`b = true`) both animal coordinates are positive; for the vegetation-only model
both are fixed to zero, identifying that state space with the two-dimensional biomass space.

Sources: Klimasara and Tyran-Kamińska, *A Model of Seasonal Savanna Dynamics*, (2.3), (3.1), §4. -/
abbrev Population (b : Bool) := Biomass ×
  {h : ℝ × ℝ // if b then 0 < h.1 ∧ 0 < h.2 else h = (0, 0)}

/-- The two models use positive season lengths and positive plant growth rates in each season,
and positive consumption and herbivore growth parameters. Ignition rates are continuous and
positive; continuous nonnegative loss densities in mark, biomass and clock integrate to one
against the season's Borel reference measure. Neither fire characteristic depends on herbivores.

Sources: Klimasara and Tyran-Kamińska, *A Model of Seasonal Savanna Dynamics*, §§2–4,
(2.3)–(2.8), (3.1)–(3.2), assumptions (i)–(ii) before Theorem 4.1. -/
structure Model where
  /-- Positive season durations, indexed by dry or wet.
Sources: Klimasara and Tyran-Kamińska, (4.3). -/
  length : Bool → ℝ
  /-- Each season has strictly positive duration.
Sources: Klimasara and Tyran-Kamińska, §2, (4.3). -/
  length_pos : ∀ i, 0 < length i
  /-- Woody growth rate in each season.
Sources: Klimasara and Tyran-Kamińska, (2.3). -/
  woodRate : Bool → ℝ
  /-- Grass growth rate in each season.
Sources: Klimasara and Tyran-Kamińska, (2.3). -/
  grassRate : Bool → ℝ
  /-- Woody growth rates are positive in both seasons.
Sources: Klimasara and Tyran-Kamińska, §2. -/
  woodRate_pos : ∀ i, 0 < woodRate i
  /-- Grass growth rates are positive in both seasons.
Sources: Klimasara and Tyran-Kamińska, §2. -/
  grassRate_pos : ∀ i, 0 < grassRate i
  /-- Coefficient of woody consumption by browsers.
Sources: Klimasara and Tyran-Kamińska, (3.1). -/
  consumeWood : ℝ
  /-- Coefficient of grass consumption by grazers.
Sources: Klimasara and Tyran-Kamińska, (3.1). -/
  consumeGrass : ℝ
  /-- Coefficient of `hB * (w - hB)` in the browser equation.
Sources: Klimasara and Tyran-Kamińska, (3.1). -/
  growBrowser : ℝ
  /-- Coefficient of `hG * (g - hG)` in the grazer equation.
Sources: Klimasara and Tyran-Kamińska, (3.1). -/
  growGrazer : ℝ
  /-- Consumption and conversion coefficients are strictly positive.
Sources: Klimasara and Tyran-Kamińska, §3, (3.1). -/
  coefficients_pos : 0 < consumeWood ∧ 0 < consumeGrass ∧ 0 < growBrowser ∧ 0 < growGrazer
  /-- Fire intensity depending on vegetation, age and season but not on herbivores.
Sources: Klimasara and Tyran-Kamińska, (2.4), hypothesis (i). -/
  rate : Biomass × Clock length → ℝ
  /-- Continuity of the intensity on the seasonal state space.
Sources: Klimasara and Tyran-Kamińska, (2.4). -/
  rate_continuous : Continuous rate
  /-- A fire is possible at every admissible state in each season.
Sources: Klimasara and Tyran-Kamińska, hypothesis (ii) before Theorem 4.1. -/
  rate_pos : ∀ p, 0 < rate p
  /-- Season-specific Borel reference measure on the open square of loss fractions.
Sources: Klimasara and Tyran-Kamińska, (2.6). -/
  reference : Bool → Measure Loss
  /-- Density of the loss fractions at the given vegetation, age, and season.
Sources: Klimasara and Tyran-Kamińska, (2.6), (4.5). -/
  density : (Biomass × Clock length) × Loss → ℝ≥0
  /-- The loss density is jointly continuous in the state and mark.
Sources: Klimasara and Tyran-Kamińska, (2.6)–(2.7). -/
  density_continuous : Continuous density
  /-- The integral of the density at every vegetation and clock value equals one.
Sources: Klimasara and Tyran-Kamińska, (2.7). -/
  normalized : ∀ p : Biomass × Clock length,
    ∫⁻ θ, (density (p, θ) : ℝ≥0∞) ∂reference p.2.val.2 = 1

/-- The state for model `m` consists of a population of the selected type and its season clock.

Sources: Klimasara and Tyran-Kamińska, *A Model of Seasonal Savanna Dynamics*, §4 after (4.2). -/
abbrev State (m : Model) (b : Bool) := Population b × Clock m.length

/-- The fire mark measure at vegetation `v` and age-season pair `k` has density `p` relative to
that season's reference measure.

Sources: Klimasara and Tyran-Kamińska, *A Model of Seasonal Savanna Dynamics*, (2.6)–(2.7). -/
noncomputable def Model.markLaw (m : Model) (v : Biomass) (k : Clock m.length) : Measure Loss :=
  (m.reference k.val.2).withDensity fun θ => (m.density ((v, k), θ) : ℝ≥0∞)

/-- Each fire mark measure has mass one by the normalization of the density in the model.

Sources: Klimasara and Tyran-Kamińska, *A Model of Seasonal Savanna Dynamics*, (2.7). -/
instance (m : Model) (v : Biomass) (k : Clock m.length) : IsProbabilityMeasure (m.markLaw v k) :=
  ⟨by simpa [Model.markLaw, MeasureTheory.withDensity_apply] using m.normalized (v, k)⟩

/-- A season flow for either population space starts at its input and solves the growth equations
on the nonnegative half-line. In the order `(w,g,hG,hB)` the derivatives are plant logistic growth
minus consumption, and `eg*hG*(g-hG), ew*hB*(w-hB)`. In the plant-only model the animal coordinates
are zero. The nonnegative-time evaluation is continuous jointly in time and initial population.

Sources: Klimasara and Tyran-Kamińska, *A Model of Seasonal Savanna Dynamics*, (2.3), (3.1),
(4.1)–(4.2). -/
structure SeasonFlow (m : Model) (b : Bool) where
  /-- Population at elapsed time `t` from a prescribed season and initial population;
  only forward times are used.
Sources: Klimasara and Tyran-Kamińska, (4.1). -/
  evolve : Bool → ℝ → Population b → Population b
  /-- Time zero leaves the starting population unchanged in each season.
Sources: Klimasara and Tyran-Kamińska, (4.1)–(4.2). -/
  initial : ∀ i v, evolve i 0 v = v
  /-- Forward evaluation depends continuously on elapsed time and starting population.
Sources: Klimasara and Tyran-Kamińska, §4, the flow of (4.1). -/
  continuous_forward : ∀ i, Continuous fun p : ℝ≥0 × Population b => evolve i p.1 p.2
  /-- The four real coordinates have the season's specified derivatives at each forward time,
  one-sided at time zero; the two animal coordinates vanish in the plant-only case.
Sources: Klimasara and Tyran-Kamińska, (2.3), (3.1), (4.1). -/
  solves : ∀ i v t, 0 ≤ t →
    let y := evolve i t v
    let w := y.1.1.val
    let g := y.1.2.val
    let hG := y.2.val.1
    let hB := y.2.val.2
    HasDerivWithinAt (fun s => ((evolve i s v).1.1.val, (evolve i s v).1.2.val,
      (evolve i s v).2.val.1, (evolve i s v).2.val.2))
      ((vegetationField (m.woodRate i) (m.grassRate i) w g).1 - m.consumeWood * hB * w,
       (vegetationField (m.woodRate i) (m.grassRate i) w g).2 - m.consumeGrass * hG * g,
       m.growGrazer * hG * (g - hG), m.growBrowser * hB * (w - hB)) (Ici 0) t

/-- Flow for a nonnegative duration strictly before the boundary: evolve the population, add the
duration to the clock, keep the season. At or after the boundary this helper returns its input;
the actual boundary transition is supplied by `postJumpLaw`.

Sources: Klimasara and Tyran-Kamińska, *A Model of Seasonal Savanna Dynamics*, (4.2)–(4.3). -/
noncomputable def advance {m : Model} {b : Bool} (F : SeasonFlow m b) (x : State m b) (t : ℝ≥0) :
    State m b :=
  if h : x.2.val.1 + t < m.length x.2.val.2 then
    (F.evolve x.2.val.2 t x.1,
      ⟨(x.2.val.1 + t, x.2.val.2), add_nonneg x.2.property.1 t.property, h⟩)
  else x

/-- Given the holding time, a jump before the boundary burns the evolved vegetation with the mark
law at its current clock and leaves animals unchanged. At the boundary the evolved populations
are unchanged, the clock resets, and the season switches. The formula extends beyond the boundary,
where the holding-time law puts zero mass.

Sources: Klimasara and Tyran-Kamińska, *A Model of Seasonal Savanna Dynamics*, (3.2),
(4.4)–(4.6). -/
noncomputable def postJumpLaw {m : Model} {b : Bool} (F : SeasonFlow m b) (x : State m b)
    (t : ℝ≥0) : Measure (State m b) :=
  if x.2.val.1 + t < m.length x.2.val.2 then
    let y := advance F x t
    (m.markLaw y.1.1 y.2).map fun θ => ((burn y.1.1 θ, y.1.2), y.2)
  else
    Measure.dirac (F.evolve x.2.val.2 t x.1,
      ⟨(0, !x.2.val.2), le_rfl, m.length_pos _⟩)

/-- At the exact end of either season the post-jump law is a point mass, independent of the mark
law, at the evolved population and age zero in the opposite season.

Sources: Klimasara and Tyran-Kamińska, *A Model of Seasonal Savanna Dynamics*, (4.3)–(4.4). -/
theorem postJumpLaw_boundary {m : Model} {b : Bool} (F : SeasonFlow m b) (x : State m b)
    {t : ℝ≥0} (ht : x.2.val.1 + t = m.length x.2.val.2) :
    postJumpLaw F x t = Measure.dirac (F.evolve x.2.val.2 t x.1,
      (⟨(0, !x.2.val.2), le_rfl, m.length_pos _⟩ : Clock m.length)) := by
  simp [postJumpLaw, ht]

/-- The joint kernel `Q` of a waiting time and the next state has survival `exp(-∫rate)` up to but
not including the season boundary, and zero survival there and later. On measurable rectangles
its conditional state law given a wait is the fire-or-switch law `postJumpLaw`.

Sources: Klimasara and Tyran-Kamińska, *A Model of Seasonal Savanna Dynamics*, (4.3)–(4.8). -/
def IsSeasonalStep {m : Model} {b : Bool} (F : SeasonFlow m b)
    (Q : Kernel (State m b) (ℝ≥0 × State m b)) : Prop :=
  ∀ x, (∀ t : ℝ≥0, Q x (Ioi t ×ˢ univ) =
    if x.2.val.1 + t < m.length x.2.val.2 then
      ENNReal.ofReal (Real.exp (-(∫ s in 0..(t : ℝ),
        let y := advance F x s.toNNReal
        m.rate (y.1.1, y.2)))) else 0) ∧
    ∀ (A : Set ℝ≥0) (B : Set (State m b)), MeasurableSet A → MeasurableSet B →
      Q x (A ×ˢ B) = ∫⁻ s in A, postJumpLaw F x s B ∂(Q x).map Prod.fst

/-- Given a Markov jump kernel, the sequence law starts at `(0,x)` and at each step samples
`(holding time,new state)` from the kernel at the previous state, conditionally on the whole past.

Sources: Klimasara and Tyran-Kamińska, *A Model of Seasonal Savanna Dynamics*, (4.6)–(4.8);
the sequence law is constructed here by Ionescu–Tulcea. -/
noncomputable def jumpSequenceLaw {X : Type*} [MeasurableSpace X]
    (Q : Kernel X (ℝ≥0 × X)) [IsMarkovKernel Q] (x : X) : Measure (ℕ → ℝ≥0 × X) :=
  Kernel.trajMeasure (X := fun _ => ℝ≥0 × X) (Measure.dirac (0, x))
    (fun n => Q.comap (fun h : Finset.Iic n → ℝ≥0 × X => (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2)
      (by fun_prop))

/-- The time of event `n` is the sum of the first `n` holding times (entry zero is the initial
state, not a wait).

Sources: Klimasara and Tyran-Kamińska, *A Model of Seasonal Savanna Dynamics*, (4.7)–(4.8). -/
def jumpTime {X : Type*} (ω : ℕ → ℝ≥0 × X) (n : ℕ) : ℝ≥0 := ∑ j ∈ Finset.range n, (ω (j+1)).1

open scoped Classical in
/-- The interpolated process uses the state after jump `n` and the elapsed duration `t - τₙ` when
`τₙ ≤ t < τₙ₊₁`. It takes the initial entry as a default past explosion; the ergodic statement
also requires the jump times to tend to infinity almost surely.

Sources: Klimasara and Tyran-Kamińska, *A Model of Seasonal Savanna Dynamics*, (4.7). -/
noncomputable def trajectory {m : Model} {b : Bool} (F : SeasonFlow m b)
    (ω : ℕ → ℝ≥0 × State m b) (t : ℝ≥0) : State m b :=
  if h : ∃ n, t < jumpTime ω (n + 1) then
    let n := Nat.find h
    advance F (ω n).2 (t - jumpTime ω n)
  else (ω 0).2

/-- Persistence requires common exponents `aw,ag ∈ (0,1]` and positive margins for both seasons.
The wood drift bound holds near `w=0`, the grass bound near `g=0`, uniformly in the other
biomass and the age. The sum of inverse retention powers minus the logarithm of post-fire woody
headroom is integrable against the normalized mark law at every state, with the same exponents.

Sources: Klimasara and Tyran-Kamińska, *A Model of Seasonal Savanna Dynamics*, §4,
assumptions (iii)–(iv), (4.9)–(4.10). -/
def Model.persistent (m : Model) : Prop :=
  ∃ aw ∈ Ioc (0 : ℝ) 1, ∃ ag ∈ Ioc (0 : ℝ) 1,
  ∃ ew > (0 : ℝ), ∃ eg > (0 : ℝ), ∃ dw > (0 : ℝ), ∃ dg > (0 : ℝ),
  ∀ (v : Biomass) (k : Clock m.length),
    let w := v.1.val
    let g := v.2.val
    let ν := m.markLaw v k
    (w < dw → m.rate (v, k) * (∫ θ, (1 - θ.1.val) ^ (-aw) - 1 ∂ν) -
      aw * m.woodRate k.val.2 ≤ -ew) ∧
    (g < dg → m.rate (v, k) * (∫ θ, (1 - θ.2.val) ^ (-ag) - 1 +
      g ^ ag * Real.log ((1-w) / (1 - (1 - θ.1.val) * w)) ∂ν) -
      ag * m.grassRate k.val.2 * (1-w) ≤ -eg) ∧
    Integrable (fun θ : Loss => (1 - θ.1.val) ^ (-aw) + (1 - θ.2.val) ^ (-ag) -
      Real.log (1 - (1 - θ.1.val) * w)) ν

/-- The recurrence hypotheses for a seasonal trajectory with jump kernel `Q` and transition
kernels `K t`, in a metric Borel realization `e` of its state space. The first condition is the
T-process property: for some probability law of observation times, the mixture of `K t` dominates
a kernel of positive mass at every state, lower semicontinuous on every Borel event.

Under each actual jump-sequence law, the realized path is càdlàg and satisfies the strong Markov
identity at finite stopping times for its natural filtration. Condition (V) requires measurable
`V ≥ 0`, `W`, `f ≥ 1`, a compact `C` and `c,d > 0`. High sublevel sets of `V` have compact closure
and `W ≤ -c*f + d*1_C`. Here `W` is the extended-generator drift of **this** `V`: along each
initial law its time integral exists on bounded intervals almost surely and the compensated `V`
is a local martingale. The Borel isomorphism keeps the measurable states and laws fixed but lets
the clock carry its periodic topology at season switches.

Sources: Klimasara and Tyran-Kamińska, *A Model of Seasonal Savanna Dynamics*, arXiv:2211.05859v1,
§5, definition of the extended generator, (5.3), condition (V) and (5.4), Theorem 5.1. -/
def HasRecurrenceCriterion {m : Model} {b : Bool} (F : SeasonFlow m b)
    (Q : Kernel (State m b) (ℝ≥0 × State m b)) [IsMarkovKernel Q]
    (K : ℝ≥0 → Kernel (State m b) (State m b)) {Y : Type*} [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (e : State m b ≃ᵐ Y) : Prop :=
  let Ω := ℕ → ℝ≥0 × State m b
  let P := jumpSequenceLaw Q
  let φ := trajectory F
  let X := fun (t : ℝ≥0) (ω : Ω) => e (φ ω t)
  (∃ a : ProbabilityMeasure ℝ≥0, ∃ T : Kernel (State m b) (State m b),
    (∀ x, 0 < T x univ) ∧
    ∀ B, MeasurableSet B → LowerSemicontinuous (fun y : Y => T (e.symm y) B) ∧
      ∀ x, T x B ≤ ∫⁻ t, K t x B ∂(a : Measure ℝ≥0)) ∧
  (∀ x, ∀ᵐ ω ∂P x, IsCadlag (fun t => X t ω)) ∧
  ∃ hX : ∀ t, StronglyMeasurable (X t),
    let ℱ := Filtration.natural X hX
    (∀ x (σ : Ω → ℝ≥0) (hσ : IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0)))
      (A : Set Ω), MeasurableSet[hσ.measurableSpace] A →
      ∀ t B, MeasurableSet B → P x (A ∩ {ω | φ ω (σ ω + t) ∈ B}) =
        ∫⁻ ω in A, K t (φ ω (σ ω)) B ∂P x) ∧
    ∃ V W f : State m b → ℝ, ∃ C : Set (State m b), ∃ c > (0 : ℝ), ∃ d > (0 : ℝ),
      Measurable V ∧ Measurable W ∧ Measurable f ∧ (∀ x, 0 ≤ V x) ∧ (∀ x, 1 ≤ f x) ∧
      (∀ᶠ r : ℝ in atTop, IsCompact (closure (e '' {x | V x ≤ r}))) ∧ IsCompact (e '' C) ∧
      (∀ x, W x ≤ -c * f x + C.indicator (fun _ => d) x) ∧
      (∀ x, ∀ᵐ ω ∂P x, ∀ t : ℝ≥0,
        IntervalIntegrable (fun s : ℝ => W (φ ω s.toNNReal)) volume 0 (t : ℝ)) ∧
      ∀ x, Locally (fun M => Martingale M ℱ (P x)) ℱ
        (fun t ω => V (φ ω t) - V x - ∫ s in 0..(t : ℝ), W (φ ω s.toNNReal)) (P x)

end SeasonalSavanna
