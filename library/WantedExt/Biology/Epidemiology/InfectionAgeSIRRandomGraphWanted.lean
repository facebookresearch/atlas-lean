/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Process.PoissonPointProcess
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Probability.CondVar
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Bases
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.Order.LeftRightLim

/-!
# Functional law of large numbers for infection-age SIR epidemics on random graphs

An individual-based SIR epidemic on `N` individuals with characteristics in a Polish space `X`
(location, age class, ...) spreads on a random graph whose edge probabilities and edge weights
depend on the characteristics. An infected individual `j` of infection age `a` has a random
infectivity `λ_j(a)`; a susceptible `i` is infected at rate `∑_{j ∈ I(t)} ω(i, j) λ_j(A_j(t))`,
where `ω(i, j)` is the random weight of the edge `(i, j)`. The wanted theorem
`functional_law_of_large_numbers` states that, as `N → ∞`, the empirical measures of the
susceptible, infected (with their infection ages) and recovered individuals converge in
probability in the Skorokhod spaces of measure-valued paths to a deterministic limit: the
unique solution `(μS, F)` of a measure-valued integral system together with explicit formulas
for the infected and recovered limits, and, under a regular hazard rate, the unique weak solution
of a transport equation in the infection age (Pang–Pardoux–Velleret, Theorem 3.1 and
Proposition 4.3).

## How the statement reads the source

* **Model** (`Population`, `IsModel`, `Dynamics`). Each `N` has its own probability space. The
  infections are driven, as in equations (2.9)–(2.12), by independent standard Poisson random
  measures `Q_i` on `ℝ₊ × ℝ₊`: `D_i(t) = ∫_{(0,t]×ℝ₊} 1{D_i(s-) = 0} 1{u ≤ F_i(s-)} Q_i(ds, du)`,
  and `Dynamics` records infection indicators `D` that satisfy this equation almost surely. That
  these exist and are unique (the events are ordered in time) is not part of the statement.
* **Conditional independence** (`CondIndepGiven`, written out with conditional expectations).
  The source says that the edges are independent given `𝓕₀`, that the weights of different
  edges are independent and independent of the infectivity functions "conditionally on `𝓕₀`",
  and that the weights have conditional mean `γ^N` given `𝓕₀` and the graph. Here the weights of
  different edges and the infectivity functions are independent given `𝓕₀` and the graph, the
  edges are independent of the infectivity functions given `𝓕₀`, and the infectivity functions
  are independent of each other given `𝓕₀` (used throughout the source's proofs, from its
  Remark 2.1 with i.i.d. `Y_i`). The weights are taken square integrable, so that the
  conditional variances `υ^N(i, j)` of Assumption 8 exist.
* **Convergence in probability in the Skorokhod space** (`TendstoInProbabilityJ1`). A sequence
  of paths converges to `x` in `D(ℝ₊, E)` with the J1 topology if and only if, for every `T`,
  there are time changes `λ_n` with `sup_{t ≤ T} |λ_n(t) - t| → 0` and
  `sup_{t ≤ T} d(x_n(t), x(λ_n(t))) → 0` (Ethier–Kurtz, *Markov Processes*, Chapter 3,
  Proposition 5.3); convergence in probability to a deterministic path is formalized as
  convergence in probability of these J1 discrepancies `skorokhodEDist d T` for every `T`. The space
  of finite measures carries the Lévy–Prokhorov distance, as in the source, and the triple
  `D₁ × D₂ × D₁` converges in probability to a deterministic limit if and only if each
  coordinate does. Events whose measurability is not asserted have the (outer) probability of
  `P`.
* **Limit.** The class in which the source states the uniqueness of `(μS, F)` is
  `IsLimitSolution`: `F` is càdlàg for the supremum norm. The limit `μR` is the source's explicit
  formula (3.4). The source's `γ` in Assumption 4 is its `γ^N`.
* **Continuity of the survival function.** The source's Assumption 6 asks that `(x, a) ↦ F_x(a)` be
  continuous `μI0`-almost everywhere. Here it is continuous `μ̄_X ⊗ Leb`-almost everywhere, which
  implies the source's condition because `μI0 ≪ μ̄_X ⊗ Leb`. The limits (3.3) and (3.4) need it at
  the shifted ages `a + t` of the initially infected and at the ages of those infected later.
  Without it they can fail: let all `N` individuals be initially infected at the point
  `x_N = 1 / (N + 1)` of `ℝ`, with ages spread uniformly over `[0, 1]`, duration `2` and infectivity
  `x_N` until then, and let `F^c_0 = 1_{[0, 3/2)}` and `λ̄(0, ·) = 0`. At time `1` nobody has
  recovered, but (3.4) gives half of the population.
* **Transport equation.** `IsTransportSolution` is the weak form (4.8) of the source, for
  weakly continuous paths of finite measures with the initial condition `μI0`.

## References

* G. Pang, É. Pardoux and A. Velleret, "Stochastic Heterogeneous SIR Model with Infection-Age
  Dependent Infectivity on Large Random Graphs", Mathematical Physics, Analysis and Geometry 29
  (2026), 44, https://doi.org/10.1007/s11040-026-09582-y; numbering as in arXiv:2502.04225.
* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley
  (1986), Chapter 3, Section 5.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.InfectionAgeSIRRandomGraphWanted

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

/-! ### The Skorokhod space `D(ℝ₊, E)` and convergence in probability -/

/-- The Skorokhod J1 discrepancy up to time `T` between two paths `x, y : ℝ₊ → E` in a space with
(extended) distance `d`: the infimum, over increasing bijections `φ` of `ℝ₊`, of
`max (sup_{t ≤ T} |φ t - t|) (sup_{t ≤ T} d (x t) (y (φ t)))`. At a fixed `T` it is not a distance:
for `T = 1`, a unit jump of `x` at time `2` and one of `y` at time `1` it is `0`, and with `x` and
`y` exchanged it is `1`. -/
noncomputable def skorokhodEDist {E : Type*} (d : E → E → ℝ≥0∞) (T : ℝ≥0) (x y : ℝ≥0 → E) :
    ℝ≥0∞ :=
  ⨅ φ : ℝ≥0 ≃o ℝ≥0, max (⨆ t ≤ T, edist (φ t) t) (⨆ t ≤ T, d (x t) (y (φ t)))

/-- A sequence `Z N` of random paths (on probability spaces `(Ω N, P N)`) converges in
probability, in the Skorokhod J1 topology of `D(ℝ₊, E)` with distance `d`, to a deterministic
path `z`: for every horizon `T` and `ε > 0`, `P N (skorokhodEDist d T (Z N) z > ε) → 0`. -/
def TendstoInProbabilityJ1 {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) {E : Type*} (d : E → E → ℝ≥0∞) (Z : ∀ N, Ω N → ℝ≥0 → E)
    (z : ℝ≥0 → E) : Prop :=
  ∀ T ε : ℝ≥0, 0 < ε →
    Tendsto (fun N => P N {ω | (ε : ℝ≥0∞) < skorokhodEDist d T (Z N ω) z}) atTop (𝓝 0)

/-- A sequence `μ N` of random measures converges in probability, in the weak topology of finite
measures metrized by the Lévy–Prokhorov distance, to a deterministic measure `ν`. -/
def TendstoInProbabilityWeak {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) {Y : Type*} [MeasurableSpace Y] [PseudoEMetricSpace Y]
    (μ : ∀ N, Ω N → Measure Y) (ν : Measure Y) : Prop :=
  ∀ ε : ℝ≥0, 0 < ε →
    Tendsto (fun N => P N {ω | (ε : ℝ≥0∞) < levyProkhorovEDist (μ N ω) ν}) atTop (𝓝 0)

/-! ### Lebesgue measure and standard Poisson random measures -/

/-- Lebesgue measure on `ℝ₊ = [0, ∞)`. -/
noncomputable def lebesgue : Measure ℝ≥0 := Measure.comap ((↑) : ℝ≥0 → ℝ) volume

theorem lebesgue_Iic (T : ℝ≥0) : lebesgue (Iic T) = ENNReal.ofReal T := by
  have hemb : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isEmbedding_coe.measurableEmbedding (by simp [NNReal.range_coe, measurableSet_Ici])
  rw [lebesgue, hemb.comap_apply]
  have himg : ((↑) : ℝ≥0 → ℝ) '' Iic T = Icc 0 (T : ℝ) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, by exact_mod_cast hy⟩
    · rintro ⟨h0, hT⟩
      exact ⟨⟨x, h0⟩, by exact_mod_cast hT, rfl⟩
  rw [himg, Real.volume_Icc]
  simp

/-- The intensity `ds du` of a standard Poisson random measure on `ℝ₊ × ℝ₊`, restricted to the
bounded rectangle `[0, T] × [0, M]`. -/
noncomputable def rectangleIntensity (T M : ℝ≥0) : Measure (ℝ≥0 × ℝ≥0) :=
  (lebesgue.restrict (Iic T)).prod (lebesgue.restrict (Iic M))

instance (T M : ℝ≥0) : IsFiniteMeasure (rectangleIntensity T M) := by
  have h : ∀ S : ℝ≥0, IsFiniteMeasure (lebesgue.restrict (Iic S)) := fun S =>
    ⟨by rw [Measure.restrict_apply_univ, lebesgue_Iic]; exact ENNReal.ofReal_lt_top⟩
  have := h T
  have := h M
  unfold rectangleIntensity
  infer_instance

/-- `Q` is a standard Poisson random measure on `ℝ₊ × ℝ₊` (mean measure `ds du`) on the
probability space `(Ω, P)`: a random measure whose restriction to each bounded rectangle
`[0, T] × [0, M]` has the law of the Poisson point process with the finite intensity `ds du`
restricted to it. The restrictions to the rectangles determine the law of `Q`; they give the
independent Poisson counts of disjoint sets. -/
def IsStandardPoissonRandomMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Q : Ω → Measure (ℝ≥0 × ℝ≥0)) : Prop :=
  Measurable Q ∧ ∀ T M : ℝ≥0,
    P.map (fun ω => (Q ω).restrict (Iic T ×ˢ Iic M)) =
      MathlibExt.Probability.PoissonPointProcess.poissonPointProcess (rectangleIntensity T M)

/-! ### Conditional independence -/

/-- The σ-algebras `m i` are mutually independent conditionally on the σ-algebra `G` under `P`:
for every finite set `s` of indices and measurable sets `A i ∈ m i`,
`P[1_{⋂ A i} | G] = ∏ P[1_{A i} | G]` almost surely. -/
def CondIndepGiven {ι Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (G : MeasurableSpace Ω)
    (m : ι → MeasurableSpace Ω) : Prop :=
  ∀ (s : Finset ι) (A : ι → Set Ω), (∀ i ∈ s, MeasurableSet[m i] (A i)) →
    P[(⋂ i ∈ s, A i).indicator (fun _ => (1 : ℝ)) | G] =ᵐ[P]
      ∏ i ∈ s, P[(A i).indicator (fun _ => (1 : ℝ)) | G]

/-! ### The individual-based model -/

/-- The compartments of the SIR model. -/
inductive Compartment
  | susceptible
  | infected
  | recovered
  deriving DecidableEq

instance : MeasurableSpace Compartment := ⊤

/-- The random data of the `N`-individual population on a measurable space `Ω`, before any
probability measure is chosen: characteristics `X_i^N`, initial compartments (`S^N(0)`, `I^N(0)`
and the initially recovered), initial infection ages `A_i^N(0)` (set to `0` outside `I^N(0)`),
the random contact graph `(G^N, E^N)` (a simple graph, so without loops), the random weights
`ω^N(i, j)` of the edges (zero off the edges), the random infectivity functions `λ_i^N`
(càdlàg, jointly measurable) and the Poisson random measures `Q_i` that drive the infections. -/
structure Population (X : Type*) [MeasurableSpace X] (N : ℕ) (Ω : Type*) [MeasurableSpace Ω] where
  /-- The characteristic `X_i^N` of individual `i`. -/
  char : Fin N → Ω → X
  /-- The compartment of individual `i` at time `0`. -/
  compartment0 : Fin N → Ω → Compartment
  /-- The infection age `A_i^N(0)` at time `0`, taken to be `0` unless `i ∈ I^N(0)`. -/
  age0 : Fin N → Ω → ℝ≥0
  /-- The random contact graph. -/
  graph : Ω → SimpleGraph (Fin N)
  /-- The weight `ω^N(i, j)` of the edge `(i, j)`. -/
  weight : Fin N → Fin N → Ω → ℝ≥0
  /-- The random infectivity function `a ↦ λ_i^N(a)` of individual `i`. -/
  infectivity : Fin N → Ω → ℝ≥0 → ℝ≥0
  /-- The Poisson random measure `Q_i` on `ℝ₊ × ℝ₊` attached to individual `i`. -/
  noise : Fin N → Ω → Measure (ℝ≥0 × ℝ≥0)
  measurable_char : ∀ i, Measurable (char i)
  measurable_compartment0 : ∀ i, Measurable (compartment0 i)
  measurable_age0 : ∀ i, Measurable (age0 i)
  measurableSet_adj : ∀ i j, MeasurableSet {ω | (graph ω).Adj i j}
  measurable_weight : ∀ i j, Measurable (weight i j)
  measurable_infectivity : ∀ i, Measurable (fun p : Ω × ℝ≥0 => infectivity i p.1 p.2)
  isCadlag_infectivity : ∀ i ω, IsCadlag (infectivity i ω)
  measurable_noise : ∀ i, Measurable (noise i)
  age0_eq_zero : ∀ i ω, compartment0 i ω ≠ .infected → age0 i ω = 0
  weight_eq_zero : ∀ i j ω, ¬ (graph ω).Adj i j → weight i j ω = 0

/-- The infection time `τ_i^N = inf {t ≥ 0 : D_i^N(t) = 1}` of an initially susceptible individual
`i`, given the infection indicators `D`; it is `∞` if `D_i^N` never jumps. -/
noncomputable def infectionTime {N : ℕ} {Ω : Type*} (D : Fin N → Ω → ℝ≥0 → ℝ≥0∞) (i : Fin N)
    (ω : Ω) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0) (_ : D i ω t = 1), (t : ℝ≥0∞)

namespace Population

variable {X : Type*} [MeasurableSpace X] {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  (π : Population X N Ω)

/-- The σ-field `𝓕₀^N` generated by the characteristics, the initial compartments and the
initial infection ages. -/
@[instance_reducible] def initialSigma : MeasurableSpace Ω :=
  (⨆ i, MeasurableSpace.comap (π.char i) inferInstance) ⊔
    (⨆ i, MeasurableSpace.comap (π.compartment0 i) inferInstance) ⊔
    ⨆ i, MeasurableSpace.comap (π.age0 i) inferInstance

/-- The σ-field generated by the edge indicators of the random graph. -/
@[instance_reducible] def edgeSigma : MeasurableSpace Ω :=
  ⨆ i, ⨆ j, MeasurableSpace.comap (fun ω => (π.graph ω).Adj i j) inferInstance

/-- The σ-field generated by the edge weights. -/
@[instance_reducible] def weightSigma : MeasurableSpace Ω :=
  ⨆ i, ⨆ j, MeasurableSpace.comap (π.weight i j) inferInstance

/-- The σ-field generated by the infectivity functions. -/
@[instance_reducible] def infectivitySigma : MeasurableSpace Ω :=
  ⨆ i, MeasurableSpace.comap (π.infectivity i) (inferInstance : MeasurableSpace (ℝ≥0 → ℝ≥0))

/-- The σ-field generated by everything except the Poisson random measures. -/
@[instance_reducible] def environmentSigma : MeasurableSpace Ω :=
  π.initialSigma ⊔ π.edgeSigma ⊔ π.weightSigma ⊔ π.infectivitySigma

/-- The infection duration `η_i^N = sup {a > 0 : λ_i^N(a) > 0}` of an individual `i` infected at
age `0`. -/
noncomputable def duration (i : Fin N) (ω : Ω) : ℝ≥0∞ :=
  ⨆ a ∈ {a : ℝ≥0 | 0 < a ∧ 0 < π.infectivity i ω a}, (a : ℝ≥0∞)

/-- The remaining infection duration `η_j^{N,0} = sup {a > 0 : λ_j^N(A_j^N(0) + a) > 0}` of an
initially infected individual `j`. -/
noncomputable def initialDuration (j : Fin N) (ω : Ω) : ℝ≥0∞ :=
  ⨆ a ∈ {a : ℝ≥0 | 0 < a ∧ 0 < π.infectivity j ω (π.age0 j ω + a)}, (a : ℝ≥0∞)

open Classical in
/-- The initial empirical measure `μ̄_0^{S,N} = N⁻¹ ∑_{i ∈ S^N(0)} δ_{X_i^N}`. -/
noncomputable def initialS (ω : Ω) : Measure X :=
  (N : ℝ≥0∞)⁻¹ • ∑ i, if π.compartment0 i ω = .susceptible then Measure.dirac (π.char i ω)
    else 0

open Classical in
/-- The initial empirical measure `μ̄_0^{I,N} = N⁻¹ ∑_{j ∈ I^N(0)} δ_{(X_j^N, A_j^N(0))}`. -/
noncomputable def initialI (ω : Ω) : Measure (X × ℝ≥0) :=
  (N : ℝ≥0∞)⁻¹ • ∑ i, if π.compartment0 i ω = .infected
    then Measure.dirac (π.char i ω, π.age0 i ω) else 0

open Classical in
/-- The initial empirical measure of the initially recovered individuals. -/
noncomputable def initialR (ω : Ω) : Measure X :=
  (N : ℝ≥0∞)⁻¹ • ∑ i, if π.compartment0 i ω = .recovered then Measure.dirac (π.char i ω)
    else 0

/-- The variance term `γ̄^N = N⁻² ∑_{i,j} γ^N(X_i^N, X_j^N)`. -/
noncomputable def gammaBar (γ : X → X → ℝ≥0) (ω : Ω) : ℝ :=
  ((N : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j, (γ (π.char i ω) (π.char j ω) : ℝ)

/-- The conditional variance `υ^N(i, j) = Var[ω^N(i, j) | 𝓕₀^N, E^N]` of the weight of `(i, j)`
given the initial information and the graph. -/
noncomputable def weightVariance (P : Measure Ω) (i j : Fin N) : Ω → ℝ :=
  Var[fun ω => (π.weight i j ω : ℝ); P | π.initialSigma ⊔ π.edgeSigma]

open Classical in
/-- The variance term
`Υ^N = N⁻¹ ∑_{i,j} 𝔼₀^N[υ^N(i, j); (i, j) ∈ E^N]`, where `𝔼₀^N = 𝔼[· | 𝓕₀^N]`. -/
noncomputable def upsilon (P : Measure Ω) (ω : Ω) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i, ∑ j,
    (P[fun ω' => π.weightVariance P i j ω' * (if (π.graph ω').Adj i j then 1 else 0) |
      π.initialSigma]) ω

variable (D : Fin N → Ω → ℝ≥0 → ℝ≥0∞)

open Classical in
/-- The compartment of individual `i` at time `t`: an initially susceptible individual is
susceptible before `τ_i^N`, infected on `[τ_i^N, τ_i^N + η_i^N)` and recovered afterwards; an
initially infected individual is infected until `η_i^{N,0}` and recovered afterwards. -/
noncomputable def compartmentAt (i : Fin N) (ω : Ω) (t : ℝ≥0) : Compartment :=
  match π.compartment0 i ω with
  | .susceptible =>
    if (t : ℝ≥0∞) < infectionTime D i ω then .susceptible
    else if (t : ℝ≥0∞) < infectionTime D i ω + π.duration i ω then .infected
    else .recovered
  | .infected => if (t : ℝ≥0∞) < π.initialDuration i ω then .infected else .recovered
  | .recovered => .recovered

/-- The infection age `A_i^N(t)` of individual `i` at time `t`: `A_i^N(0) + t` for an initially
infected individual, and `t - τ_i^N` (`0` before the infection) for an initially susceptible one. -/
noncomputable def ageAt (i : Fin N) (ω : Ω) (t : ℝ≥0) : ℝ≥0 :=
  match π.compartment0 i ω with
  | .infected => π.age0 i ω + t
  | _ => ((t : ℝ≥0∞) - infectionTime D i ω).toNNReal

open Classical in
/-- The aggregated force of infection `F_i^N(t) = ∑_{j ∈ I^N(t)} ω^N(i, j) λ_j^N(A_j^N(t))`
acting on individual `i` at time `t`. -/
noncomputable def force (i : Fin N) (ω : Ω) (t : ℝ≥0) : ℝ≥0 :=
  ∑ j, if π.compartmentAt D j ω t = .infected
    then π.weight i j ω * π.infectivity j ω (π.ageAt D j ω t) else 0

open Classical in
/-- The susceptible empirical measure `μ̄_t^{S,N} = N⁻¹ ∑_{i ∈ S^N(t)} δ_{X_i^N}`. -/
noncomputable def muS (ω : Ω) (t : ℝ≥0) : Measure X :=
  (N : ℝ≥0∞)⁻¹ • ∑ i, if π.compartmentAt D i ω t = .susceptible
    then Measure.dirac (π.char i ω) else 0

open Classical in
/-- The infected empirical measure `μ̄_t^{I,N} = N⁻¹ ∑_{i ∈ I^N(t)} δ_{(X_i^N, A_i^N(t))}` of
characteristics and infection ages. -/
noncomputable def muI (ω : Ω) (t : ℝ≥0) : Measure (X × ℝ≥0) :=
  (N : ℝ≥0∞)⁻¹ • ∑ i, if π.compartmentAt D i ω t = .infected
    then Measure.dirac (π.char i ω, π.ageAt D i ω t) else 0

open Classical in
/-- The recovered empirical measure `μ̄_t^{R,N} = N⁻¹ ∑_{i ∈ R^N(t)} δ_{X_i^N}`. -/
noncomputable def muR (ω : Ω) (t : ℝ≥0) : Measure X :=
  (N : ℝ≥0∞)⁻¹ • ∑ i, if π.compartmentAt D i ω t = .recovered
    then Measure.dirac (π.char i ω) else 0

end Population

open Population

/-- The epidemic dynamics on a population `π` under `P`: infection indicators
`D_i^N(t) = ∫_{(0,t]×ℝ₊} 1{D_i^N(s⁻) = 0} 1{u ≤ F_i^N(s⁻)} Q_i(ds, du)` of the initially
susceptible individuals (equation (2.10)), where the force of infection `F_i^N` is built from
the infection times that `D` determines (equations (2.9), (2.12)). The equation holds almost
surely, and individuals that are not initially susceptible never get infected. -/
structure Dynamics {X : Type*} [MeasurableSpace X] {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (π : Population X N Ω) (P : Measure Ω) where
  /-- The infection indicator `D_i^N(t)` of individual `i` at time `t`. -/
  D : Fin N → Ω → ℝ≥0 → ℝ≥0∞
  /-- Individuals that are not initially susceptible are never infected after time `0`. -/
  zero_of_not_susceptible : ∀ᵐ ω ∂P, ∀ i, π.compartment0 i ω ≠ .susceptible → ∀ t, D i ω t = 0
  /-- Equation (2.10): `D_i(t)` counts the points `(s, u)` of `Q_i` with `s ∈ (0, t]`, `D_i(s⁻) = 0`
  and `u ≤ F_i(s⁻)`, where `F_i(s⁻)` is the left limit of the force of infection at `s`. -/
  eq_integral : ∀ᵐ ω ∂P, ∀ i, π.compartment0 i ω = .susceptible → ∀ t : ℝ≥0,
    D i ω t = ∫⁻ p in Ioc 0 t ×ˢ univ,
      (if Function.leftLim (D i ω) p.1 = 0 then 1 else 0) *
        (if p.2 ≤ Function.leftLim (π.force D i ω) p.1 then 1 else 0) ∂(π.noise i ω)

/-! ### Parameters and assumptions on the model -/

/-- The distribution of infection durations and the mean infectivity (Assumptions 2 and 3):
the survival functions `F^c_x` (measurable, `[0,1]`-valued, right-continuous, non-increasing and
tending to `0`), the mean infectivity `λ̄(x, a)`, and the bound `λ*` for `λ̄(x, a) / F^c_x(a)`
(taken `0` where `F^c_x(a) = 0`; in `ℝ≥0` division by `0` is `0`). -/
structure InfectivityProfile (X : Type*) [MeasurableSpace X] where
  /-- The survival function `a ↦ F^c_x(a)` of the infection duration of characteristic `x`. -/
  Fc : X → ℝ≥0 → ℝ≥0
  /-- The mean infectivity `λ̄(x, a)`. -/
  lbar : X → ℝ≥0 → ℝ≥0
  /-- The global bound `λ*` on the infectivity. -/
  lstar : ℝ≥0
  /-- `(x, a) ↦ F^c_x(a)` is measurable. -/
  measurable_Fc : Measurable (Function.uncurry Fc)
  /-- `F^c_x` takes values in `[0, 1]`. -/
  Fc_le_one : ∀ x a, Fc x a ≤ 1
  /-- `F^c_x` is right-continuous. -/
  isRightContinuous_Fc : ∀ x, IsRightContinuous (Fc x)
  /-- `F^c_x` is non-increasing. -/
  antitone_Fc : ∀ x, Antitone (Fc x)
  /-- `F^c_x(a) → 0` as `a → ∞`. -/
  tendsto_Fc : ∀ x, Tendsto (Fc x) atTop (𝓝 0)
  /-- `(x, a) ↦ λ̄(x, a)` is measurable. -/
  measurable_lbar : Measurable (Function.uncurry lbar)
  /-- `χ(x, a) = λ̄(x, a) / F^c_x(a)` (`0` where `F^c_x(a) = 0`) is bounded by `λ*`. -/
  lbar_div_le : ∀ x a, lbar x a / Fc x a ≤ lstar

/-- The contact kernels of the `N`-th model (Assumption 4 and Section 2.2): the symmetric
connection probability `κ^N : X × X → [0, 1]` and the expected weight `γ^N` of an active contact,
both measurable. -/
structure Contacts (X : Type*) [MeasurableSpace X] where
  /-- The connection probability `κ^N(x, x')`. -/
  κ : X → X → ℝ≥0
  /-- The expected weight `γ^N(x, x')` of an edge. -/
  γ : X → X → ℝ≥0
  /-- `κ^N` is measurable. -/
  measurable_κ : Measurable (Function.uncurry κ)
  /-- `γ^N` is measurable. -/
  measurable_γ : Measurable (Function.uncurry γ)
  /-- `κ^N` is a probability. -/
  κ_le_one : ∀ x y, κ x y ≤ 1
  /-- `κ^N` is symmetric (the graph is undirected); `γ^N` need not be. -/
  κ_symm : ∀ x y, κ x y = κ y x

open Classical in
/-- The hypotheses on the `N`-individual model that do not concern `N → ∞`
(Assumptions 1–4, the construction of the random graph, and the Poisson random measures). With
`𝓕₀` the σ-field `π.initialSigma` and `𝔼₀ = 𝔼[· | 𝓕₀]`, `ℙ₀ = ℙ[· | 𝓕₀]`:

* Assumption 1: the infectivities are bounded by `λ*`; each `λ_i^N` is not identically `0`, and
  neither is `a ↦ λ_j^N(A_j^N(0) + a)` for `j ∈ I^N(0)`.
* Assumption 2: `ℙ₀(η_i^N > t) = F^c_{X_i}(t)` for `i ∈ S^N(0)` and
  `ℙ₀(η_j^{N,0} > t) = F^c_{X_j}(A_j(0) + t) / F^c_{X_j}(A_j(0))` for `j ∈ I^N(0)`, with
  `F^c_{X_j}(A_j(0)) > 0`.
* Assumption 3: `𝔼₀ λ_i^N(a) = λ̄(X_i, a)` for `i ∈ S^N(0)` and
  `𝔼₀ λ_j^N(A_j(0) + t) = λ̄(X_j, A_j(0) + t) / F^c_{X_j}(A_j(0))` for `j ∈ I^N(0)`.
* Section 2.2: given `𝓕₀`, the edges `{i ∼ j}` are independent with probability `κ^N(X_i, X_j)`.
* Assumption 4: the weights vanish off the edges, are square integrable (so that conditional
  variances exist), have conditional mean `γ^N(X_i, X_j)` on the edges given `𝓕₀` and the graph;
  the weights of different edges are independent given `𝓕₀` and the graph (the pair
  `(ω(i, j), ω(j, i))` forms the weight of the edge `{i, j}`), and the infectivity functions are
  independent of the graph given `𝓕₀`, and of the weights given `𝓕₀` and the graph. The
  infectivity functions are independent of each other given `𝓕₀`.
* The `Q_i` are standard Poisson random measures, mutually independent and independent of
  everything else (`𝓕₀`, the graph, the weights and the infectivity functions). -/
structure IsModel {X : Type*} [MeasurableSpace X] {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (π : Population X N Ω) (P : Measure Ω) (prof : InfectivityProfile X) (c : Contacts X) :
    Prop where
  /-- Assumption 1: the infectivities are bounded by `λ*`. -/
  infectivity_le : ∀ᵐ ω ∂P, ∀ i a, π.infectivity i ω a ≤ prof.lstar
  /-- No `λ_i^N` is identically `0`. -/
  infectivity_ne_zero : ∀ᵐ ω ∂P, ∀ i, ∃ a, 0 < π.infectivity i ω a
  /-- For `j ∈ I^N(0)`, `a ↦ λ_j^N(A_j^N(0) + a)` is not identically `0` on `(0, ∞)`. -/
  initial_infectivity_ne_zero : ∀ᵐ ω ∂P, ∀ j, π.compartment0 j ω = .infected →
    ∃ a, 0 < a ∧ 0 < π.infectivity j ω (π.age0 j ω + a)
  /-- Assumption 2: for `i ∈ S^N(0)`, `ℙ₀(η_i^N > t) = F^c_{X_i}(t)` for `t > 0`. -/
  duration_survival : ∀ (i : Fin N) (t : ℝ≥0), 0 < t → ∀ᵐ ω ∂P,
    π.compartment0 i ω = .susceptible →
      (P[{ω | (t : ℝ≥0∞) < π.duration i ω}.indicator (fun _ => (1 : ℝ)) | π.initialSigma]) ω =
        prof.Fc (π.char i ω) t
  /-- Assumption 2: for `j ∈ I^N(0)`,
  `ℙ₀(η_j^{N,0} > t) = F^c_{X_j}(A_j(0) + t) / F^c_{X_j}(A_j(0))`. -/
  initial_duration_survival : ∀ (j : Fin N) (t : ℝ≥0), 0 < t → ∀ᵐ ω ∂P,
    π.compartment0 j ω = .infected →
      (P[{ω | (t : ℝ≥0∞) < π.initialDuration j ω}.indicator (fun _ => (1 : ℝ)) |
          π.initialSigma]) ω =
        (prof.Fc (π.char j ω) (π.age0 j ω + t) : ℝ) / (prof.Fc (π.char j ω) (π.age0 j ω) : ℝ)
  /-- `F^c_{X_j}(A_j(0)) > 0` for `j ∈ I^N(0)`. -/
  initial_survival_pos : ∀ j : Fin N, ∀ᵐ ω ∂P, π.compartment0 j ω = .infected →
    0 < prof.Fc (π.char j ω) (π.age0 j ω)
  /-- Assumption 3: `𝔼₀ λ_i^N(a) = λ̄(X_i, a)` for `i ∈ S^N(0)`. -/
  mean_infectivity : ∀ (i : Fin N) (a : ℝ≥0), ∀ᵐ ω ∂P, π.compartment0 i ω = .susceptible →
    (P[fun ω => (π.infectivity i ω a : ℝ) | π.initialSigma]) ω = prof.lbar (π.char i ω) a
  /-- Assumption 3: for `j ∈ I^N(0)`,
  `𝔼₀ λ_j^N(A_j(0) + t) = λ̄(X_j, A_j(0) + t) / F^c_{X_j}(A_j(0))`. -/
  mean_initial_infectivity : ∀ (j : Fin N) (t : ℝ≥0), ∀ᵐ ω ∂P, π.compartment0 j ω = .infected →
    (P[fun ω => (π.infectivity j ω (π.age0 j ω + t) : ℝ) | π.initialSigma]) ω =
      (prof.lbar (π.char j ω) (π.age0 j ω + t) : ℝ) / (prof.Fc (π.char j ω) (π.age0 j ω) : ℝ)
  /-- Equation (2.4): `ℙ₀(i ∼ j) = κ^N(X_i, X_j)` for `i ≠ j`. -/
  edge_probability : ∀ (i j : Fin N), i ≠ j → ∀ᵐ ω ∂P,
    (P[{ω | (π.graph ω).Adj i j}.indicator (fun _ => (1 : ℝ)) | π.initialSigma]) ω =
      c.κ (π.char i ω) (π.char j ω)
  /-- The edges `{i, j}` (`i < j`) are independent given `𝓕₀`. -/
  edges_condIndep : CondIndepGiven P π.initialSigma
    (fun p : {p : Fin N × Fin N // p.1 < p.2} =>
      MeasurableSpace.comap (fun ω => (π.graph ω).Adj p.1.1 p.1.2) inferInstance)
  /-- Assumption 4: `𝔼[ω^N(i, j) | 𝓕₀, E^N] = γ^N(X_i, X_j)` on the edges, `0` off them. -/
  weight_mean : ∀ i j : Fin N, ∀ᵐ ω ∂P,
    (P[fun ω => (π.weight i j ω : ℝ) | π.initialSigma ⊔ π.edgeSigma]) ω =
      if (π.graph ω).Adj i j then c.γ (π.char i ω) (π.char j ω) else 0
  /-- The weights are square integrable. -/
  weight_memLp : ∀ i j : Fin N, MemLp (fun ω => (π.weight i j ω : ℝ)) 2 P
  /-- The weights `(ω(i, j), ω(j, i))` of different edges are independent given `𝓕₀` and the
  graph. -/
  weights_condIndep : CondIndepGiven P (π.initialSigma ⊔ π.edgeSigma)
    (fun p : {p : Fin N × Fin N // p.1 < p.2} =>
      MeasurableSpace.comap (fun ω => (π.weight p.1.1 p.1.2 ω, π.weight p.1.2 p.1.1 ω))
        inferInstance)
  /-- The infectivity functions of different individuals are independent given `𝓕₀`. -/
  infectivities_condIndep : CondIndepGiven P π.initialSigma
    (fun i : Fin N =>
      MeasurableSpace.comap (π.infectivity i) (inferInstance : MeasurableSpace (ℝ≥0 → ℝ≥0)))
  /-- The graph and the infectivity functions are independent given `𝓕₀`. -/
  edges_indep_infectivity : CondIndepGiven P π.initialSigma
    (fun b : Bool => if b then π.edgeSigma else π.infectivitySigma)
  /-- The weights and the infectivity functions are independent given `𝓕₀` and the graph. -/
  weights_indep_infectivity : CondIndepGiven P (π.initialSigma ⊔ π.edgeSigma)
    (fun b : Bool => if b then π.weightSigma else π.infectivitySigma)
  /-- Each `Q_i` is a standard Poisson random measure on `ℝ₊ × ℝ₊`. -/
  noise_poisson : ∀ i : Fin N, IsStandardPoissonRandomMeasure P (π.noise i)
  /-- The `Q_i` are mutually independent and independent of `𝓕₀`, the graph, the weights and
  the infectivity functions. -/
  noise_indep : iIndep (fun k : Option (Fin N) =>
    match k with
    | none => π.environmentSigma
    | some i => MeasurableSpace.comap (π.noise i) inferInstance) P

/-! ### The limiting system -/

/-- The limiting distribution `μ̄_X = μ̄_0^S + ⟨μ̄_0^I(dx, ·), 1⟩ + μ̄_0^R` of the characteristics
in the whole population. -/
noncomputable def limitCharacteristics {X : Type*} [MeasurableSpace X] (μS0 : Measure X)
    (μI0 : Measure (X × ℝ≥0)) (μR0 : Measure X) : Measure X :=
  μS0 + μI0.map Prod.fst + μR0

/-- A path `F : ℝ₊ → (X → ℝ≥0)` of bounded functions is càdlàg for the supremum norm: right
continuous, with a left limit at every `t > 0`, uniformly in `x`. -/
def IsUniformlyCadlag {X : Type*} (F : ℝ≥0 → X → ℝ≥0) : Prop :=
  (∀ t : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ≥0, 0 < δ ∧ ∀ s : ℝ≥0, t ≤ s → s < t + δ →
    ∀ x, |(F s x : ℝ) - F t x| ≤ ε) ∧
  (∀ t : ℝ≥0, 0 < t → ∃ L : X → ℝ≥0, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ t ∧
    ∀ s : ℝ≥0, t - δ < s → s < t → ∀ x, |(F s x : ℝ) - L x| ≤ ε)

/-- `(μS, F)` solves the limiting system (3.1)–(3.2), in the class in which the source states
uniqueness: `μS` is a càdlàg path of finite measures (weak topology) with `μS t (X) ≤ 1`, and
`F t` is a bounded measurable function `X → ℝ≥0`, locally bounded in `t` and càdlàg for the
supremum norm, with
`μS t = μS0 - ∫_0^t F(s, x) μS s (dx) ds` (tested against measurable sets) and
`F(t, x) = ∫ ω̄(x, x') λ̄(x', a' + t) / F^c_{x'}(a') μI0(dx', da') +
  ∫_0^t ∫ ω̄(x, x') λ̄(x', t - s) F(s, x') μS s (dx') ds`
(real division, so `0` where `F^c_{x'}(a') = 0`). -/
structure IsLimitSolution {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] (prof : InfectivityProfile X) (μS0 : Measure X)
    (μI0 : Measure (X × ℝ≥0)) (wbar : X → X → ℝ≥0) (μS : ℝ≥0 → FiniteMeasure X)
    (F : ℝ≥0 → X → ℝ≥0) : Prop where
  /-- `μS` is càdlàg for the weak topology of finite measures. -/
  isCadlag_measure : IsCadlag μS
  /-- `μS t (X) ≤ 1`. -/
  mass_le_one : ∀ t, (μS t : Measure X) univ ≤ 1
  /-- `F t` is measurable. -/
  measurable_force : ∀ t, Measurable (F t)
  /-- `F` is bounded on `[0, T] × X` for every `T`. -/
  bounded_force : ∀ T : ℝ≥0, ∃ C : ℝ≥0, ∀ t ≤ T, ∀ x, F t x ≤ C
  /-- `t ↦ F t` is càdlàg for the supremum norm. -/
  isUniformlyCadlag_force : IsUniformlyCadlag F
  /-- Equation (3.1), tested against measurable sets. -/
  measure_eq : ∀ (t : ℝ≥0) (A : Set X), MeasurableSet A →
    ((μS t : Measure X) A).toReal = (μS0 A).toReal -
      ∫ s in Ioc 0 t, ∫ x in A, (F s x : ℝ) ∂(μS s : Measure X) ∂lebesgue
  /-- Equation (3.2). -/
  force_eq : ∀ (t : ℝ≥0) (x : X), (F t x : ℝ) =
    (∫ p, (wbar x p.1 : ℝ) * ((prof.lbar p.1 (p.2 + t) : ℝ) / (prof.Fc p.1 p.2 : ℝ)) ∂μI0) +
      ∫ s in Ioc 0 t, ∫ x', (wbar x x' : ℝ) * prof.lbar x' (t - s) * F s x'
        ∂(μS s : Measure X) ∂lebesgue

/-- `μI` is the limiting infected measure (3.3): for every bounded continuous `ψ` on
`X × ℝ₊` and `t ≥ 0`, `∫ ψ d(μI t)` is
`∫ ψ(x, a + t) F^c_x(a + t) / F^c_x(a) μI0(dx, da) +
  ∫_0^t ∫ ψ(x, t - s) F^c_x(t - s) F(s, x) μS s (dx) ds`. -/
structure IsLimitInfected {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] (prof : InfectivityProfile X) (μI0 : Measure (X × ℝ≥0))
    (μS : ℝ≥0 → FiniteMeasure X) (F : ℝ≥0 → X → ℝ≥0) (μI : ℝ≥0 → Measure (X × ℝ≥0)) :
    Prop where
  isFiniteMeasure : ∀ t, IsFiniteMeasure (μI t)
  integral_eq : ∀ (t : ℝ≥0) (ψ : X × ℝ≥0 →ᵇ ℝ), ∫ p, ψ p ∂(μI t) =
    (∫ p, ψ (p.1, p.2 + t) * ((prof.Fc p.1 (p.2 + t) : ℝ) / (prof.Fc p.1 p.2 : ℝ)) ∂μI0) +
      ∫ s in Ioc 0 t, ∫ x, ψ (x, t - s) * (prof.Fc x (t - s) : ℝ) * (F s x : ℝ)
        ∂(μS s : Measure X) ∂lebesgue

/-- `μR` is the limiting recovered measure (3.4): for every bounded continuous `φ` on `X` and
`t ≥ 0`, `∫ φ d(μR t)` is
`∫ φ dμR0 + ∫ φ(x) (1 - F^c_x(a + t) / F^c_x(a)) μI0(dx, da) +
  ∫_0^t ∫ φ(x) (1 - F^c_x(t - s)) F(s, x) μS s (dx) ds`. -/
structure IsLimitRecovered {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] (prof : InfectivityProfile X) (μR0 : Measure X)
    (μI0 : Measure (X × ℝ≥0)) (μS : ℝ≥0 → FiniteMeasure X) (F : ℝ≥0 → X → ℝ≥0)
    (μR : ℝ≥0 → Measure X) : Prop where
  isFiniteMeasure : ∀ t, IsFiniteMeasure (μR t)
  integral_eq : ∀ (t : ℝ≥0) (φ : X →ᵇ ℝ), ∫ x, φ x ∂(μR t) =
    (∫ x, φ x ∂μR0) +
      (∫ p, φ p.1 * (1 - (prof.Fc p.1 (p.2 + t) : ℝ) / (prof.Fc p.1 p.2 : ℝ)) ∂μI0) +
      ∫ s in Ioc 0 t, ∫ x, φ x * (1 - (prof.Fc x (t - s) : ℝ)) * (F s x : ℝ)
        ∂(μS s : Measure X) ∂lebesgue

/-- A test function of class `C^{0,1}` on `X × ℝ₊`: a bounded continuous `ψ` whose derivative in
the age variable exists (one-sided at `a = 0`) and is the bounded continuous function `dψ`. -/
structure AgeTestFunction (X : Type*) [TopologicalSpace X] where
  /-- The function `ψ(x, a)`. -/
  ψ : X × ℝ≥0 →ᵇ ℝ
  /-- Its age derivative `∂_a ψ`. -/
  dψ : X × ℝ≥0 →ᵇ ℝ
  hasDerivWithinAt : ∀ (x : X) (a : ℝ≥0),
    HasDerivWithinAt (fun s : ℝ => ψ (x, s.toNNReal)) (dψ (x, a)) (Ici 0) (a : ℝ)

/-- `ν` is a weak solution of the transport equation `∂_t ν + ∂_a ν = -h ν` with boundary influx
`F(t, x) μS t (dx)` at age `0` and initial condition `μI0`: a weakly continuous path of finite
measures with `ν 0 = μI0` such that, for every `C^{0,1}` test function `ψ` and `t > 0`,
`d/dt ⟨ν t, ψ⟩ = ⟨ν t, ∂_a ψ - h ψ⟩ + ∫ ψ(x, 0) F(t, x) μS t (dx)`. -/
structure IsTransportSolution {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] (h : X → ℝ≥0 → ℝ) (μI0 : Measure (X × ℝ≥0))
    (μS : ℝ≥0 → FiniteMeasure X) (F : ℝ≥0 → X → ℝ≥0) (ν : ℝ≥0 → Measure (X × ℝ≥0)) :
    Prop where
  isFiniteMeasure : ∀ t, IsFiniteMeasure (ν t)
  initial : ν 0 = μI0
  continuous : ∀ ψ : X × ℝ≥0 →ᵇ ℝ, Continuous fun t : ℝ≥0 => ∫ p, ψ p ∂(ν t)
  hasDerivAt : ∀ (φ : AgeTestFunction X) (t : ℝ≥0), 0 < t →
    HasDerivAt (fun s : ℝ => ∫ p, φ.ψ p ∂(ν s.toNNReal))
      ((∫ p, (φ.dψ p - h p.1 p.2 * φ.ψ p) ∂(ν t)) +
        ∫ x, φ.ψ (x, 0) * (F t x : ℝ) ∂(μS t : Measure X)) (t : ℝ)

/-- `f` is a density for the infection-duration distributions `F_x = 1 - F^c_x`, each absolutely
continuous with `F^c_x(a) > 0` for all `a`, whose hazard rate `f_x / F^c_x` is continuous on
`X × ℝ₊` and bounded uniformly in `x` and `a`. -/
structure IsHazardDensity {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    (prof : InfectivityProfile X) (f : X → ℝ → ℝ) : Prop where
  nonneg : ∀ x (u : ℝ), 0 ≤ u → 0 ≤ f x u
  integrableOn : ∀ x, IntegrableOn (f x) (Ioi 0)
  cdf : ∀ (x : X) (a : ℝ≥0), 1 - (prof.Fc x a : ℝ) = ∫ u in Ioc (0 : ℝ) a, f x u
  survival_pos : ∀ x a, 0 < prof.Fc x a
  continuous_hazard : Continuous fun p : X × ℝ≥0 => f p.1 p.2 / (prof.Fc p.1 p.2 : ℝ)
  bounded_hazard : ∃ H : ℝ, ∀ (x : X) (a : ℝ≥0), |f x a / (prof.Fc x a : ℝ)| ≤ H

/-- **Functional law of large numbers for the infection-age SIR epidemic on heterogeneous random
graphs** (Pang–Pardoux–Velleret, Theorem 3.1 and Proposition 4.3).

Let `X` be a Polish metric space, `prof` the infection-duration and mean-infectivity data,
`contacts N` the contact kernels `κ^N, γ^N`, and `π N` with `hmodel N` the `N`-individual models on
probability spaces `(Ω N, P N)` with epidemic dynamics `dyn N`. Assume that the initial empirical
measures converge in probability to finite measures `μS0, μI0, μR0` (Assumption 5); that
`ω̄^N = N κ^N γ^N → ω̄` uniformly with `ω̄` measurable and `μ̄_X ⊗ μ̄_X`-almost everywhere
continuous, `μI0 ≪ μ̄_X ⊗ Leb`, `F^c_x(a) > 0` for `μI0`-almost every `(x, a)` (stated explicitly
here, since the limits (3.2)–(3.4) divide by `F^c_x(a)`), and `(x, a) ↦ F_x(a)` and `λ̄` are
`μ̄_X ⊗ Leb`-almost everywhere continuous (Assumption 6, which asks this of `F` only `μI0`-almost
everywhere; see the module docstring); that `ω̄^N ≤ ω*` (Assumption 7); and that `γ̄^N → 0` and
`Υ^N → 0` in probability (Assumption 8).

Then the limiting system has a unique solution `(μS, F)` (in the class of
`IsLimitSolution`), with explicit limiting infected and recovered measures `μI`, `μR`, and the
three measure-valued processes `(μ̄^{S,N}, μ̄^{I,N}, μ̄^{R,N})` converge in probability to
`(μS, μI, μR)` in the Skorokhod spaces `D(ℝ₊, M(X)) × D(ℝ₊, M(X × ℝ₊)) × D(ℝ₊, M(X))`, with the
Lévy–Prokhorov metric on the finite measures (for a deterministic limit, joint convergence in
probability is convergence of each component). If moreover the durations have densities `f`
with continuous, uniformly bounded hazard rate `f / F^c`, and `μI0(X × {0}) = 0`, then `μI` is
the unique weak solution of the transport equation `∂_t μI + ∂_a μI = -h μI` with boundary
influx `F(t, x) μS t (dx)` at age `0`.

Source: G. Pang, É. Pardoux and A. Velleret, "Stochastic Heterogeneous SIR Model with
Infection-Age Dependent Infectivity on Large Random Graphs", Mathematical Physics, Analysis and
Geometry 29 (2026), 44, https://doi.org/10.1007/s11040-026-09582-y; numbering as in
arXiv:2502.04225: Section 2 (model, Assumptions 1–8), Theorem 3.1, Propositions 4.1 and 4.3. -/
theorem_wanted functional_law_of_large_numbers
    {X : Type*} [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (prof : InfectivityProfile X) (contacts : ℕ → Contacts X)
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (P N)]
    (π : ∀ N, Population X N (Ω N)) (hmodel : ∀ N, IsModel (π N) (P N) prof (contacts N))
    (dyn : ∀ N, Dynamics (π N) (P N))
    (μS0 μR0 : Measure X) (μI0 : Measure (X × ℝ≥0)) (wbar : X → X → ℝ≥0) (ωstar : ℝ≥0)
    [IsFiniteMeasure μS0] [IsFiniteMeasure μI0] [IsFiniteMeasure μR0]
    (hS0 : TendstoInProbabilityWeak P (fun N ω => (π N).initialS ω) μS0)
    (hI0 : TendstoInProbabilityWeak P (fun N ω => (π N).initialI ω) μI0)
    (hR0 : TendstoInProbabilityWeak P (fun N ω => (π N).initialR ω) μR0)
    (hwbar : Measurable (Function.uncurry wbar))
    (hwbar_tendsto : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x y,
      |(N : ℝ) * (contacts N).κ x y * (contacts N).γ x y - wbar x y| ≤ ε)
    (μX : Measure X) (hμX : μX = limitCharacteristics μS0 μI0 μR0)
    (hwbar_ae : ∀ᵐ p ∂(μX.prod μX), ContinuousAt (Function.uncurry wbar) p)
    (hI0_ac : μI0 ≪ μX.prod lebesgue)
    (hFc0 : ∀ᵐ p ∂μI0, 0 < prof.Fc p.1 p.2)
    (hF_ae : ∀ᵐ p ∂(μX.prod lebesgue),
      ContinuousAt (fun q : X × ℝ≥0 => 1 - (prof.Fc q.1 q.2 : ℝ)) p)
    (hlbar_ae : ∀ᵐ p ∂(μX.prod lebesgue), ContinuousAt (Function.uncurry prof.lbar) p)
    (hωstar : ∀ (N : ℕ) (x y : X), (N : ℝ) * (contacts N).κ x y * (contacts N).γ x y ≤ ωstar)
    (hgammaBar : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N => P N {ω | ε < (π N).gammaBar (contacts N).γ ω}) atTop (𝓝 0))
    (hupsilon : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N => P N {ω | ε < (π N).upsilon (P N) ω}) atTop (𝓝 0)) :
    ∃ (μS : ℝ≥0 → FiniteMeasure X) (F : ℝ≥0 → X → ℝ≥0)
      (μI : ℝ≥0 → Measure (X × ℝ≥0)) (μR : ℝ≥0 → Measure X),
      IsLimitSolution prof μS0 μI0 wbar μS F ∧
      (∀ (μS' : ℝ≥0 → FiniteMeasure X) (F' : ℝ≥0 → X → ℝ≥0),
        IsLimitSolution prof μS0 μI0 wbar μS' F' → μS' = μS ∧ F' = F) ∧
      IsLimitInfected prof μI0 μS F μI ∧
      IsLimitRecovered prof μR0 μI0 μS F μR ∧
      TendstoInProbabilityJ1 P levyProkhorovEDist
        (fun N ω t => (π N).muS (dyn N).D ω t) (fun t => (μS t : Measure X)) ∧
      TendstoInProbabilityJ1 P levyProkhorovEDist
        (fun N ω t => (π N).muI (dyn N).D ω t) μI ∧
      TendstoInProbabilityJ1 P levyProkhorovEDist
        (fun N ω t => (π N).muR (dyn N).D ω t) μR ∧
      (∀ f : X → ℝ → ℝ, IsHazardDensity prof f → μI0 (univ ×ˢ {0}) = 0 →
        IsTransportSolution (fun x a => f x a / (prof.Fc x a : ℝ)) μI0 μS F μI ∧
          ∀ ν : ℝ≥0 → Measure (X × ℝ≥0),
            IsTransportSolution (fun x a => f x a / (prof.Fc x a : ℝ)) μI0 μS F ν → ν = μI)

end WantedExt.Biology.Epidemiology.InfectionAgeSIRRandomGraphWanted
