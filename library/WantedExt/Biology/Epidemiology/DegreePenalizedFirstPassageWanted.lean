/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Growth regimes of degree-penalized first passage percolation on spatial scale-free graphs

Komjáthy, Lapinskas, Lengler and Schaller study one-dependent first passage percolation on three
spatial random graph models with power-law degrees (their Definitions 1.1–1.2). Fix `d ≥ 1`,
`τ ∈ (2, 3)`, `α > 1`, constants `c̲ > 0` and `c̄`, and a measurable connection function
`h : ℝ^d × ℝ × ℝ → [0, 1]`, symmetric (`h(-z, w₂, w₁) = h(z, w₁, w₂)`), with
`c̲ min{1, w₁ w₂ / |z|^d}^α ≤ h(z, w₁, w₂) ≤ c̄ min{1, w₁ w₂ / |z|^d}^α` for `z ≠ 0` and
`w₁, w₂ ≥ 1`. Each vertex `v` gets an independent weight `W_v ≥ 1` with
`P(W > w) = ℓ(w) / w^(τ-1)` for `w ≥ 1`, `ℓ` slowly varying; given the positions and weights,
each unordered pair `{u, v}` of vertices is an edge independently with probability
`h(u - v, W_u, W_v)`, and each edge gets the transmission cost `L_uv (W_u W_v)^μ`, `μ > 0`, with
`L_uv` i.i.d. and `c₁ t^β ≤ P(L ≤ t) ≤ c₂ t^β` for `t ∈ [0, t₀]`, where `β, c₁, t₀ > 0`. The
cost distance `d_C(u, v)` is the infimum of the total costs of the paths from `u` to `v` (`∞` when
there is none).

* **Scale-free percolation** (SFP) has vertex set `ℤ^d` (`sfpGraph`, law `sfpMeasure`).
* The **infinite geometric inhomogeneous random graph** (IGIRG) has as vertices a Poisson point
  process of intensity one on `ℝ^d`. It is built here cube by cube: each unit cube
  `k + [0, 1]^d` (`k ∈ ℤ^d`) gets an independent Poisson(1) number of independent uniform points
  (the mixed binomial construction on each cube, superposed; `girgMeasure`, `girgPresent`,
  `girgPos`). The source's probabilities for two vertices at `0` and `x` are conditioned on
  `0, x ∈ 𝒱`: their law is that of the graph on the Poisson points together with two planted
  vertices at `0` and `x`, with their own independent weights (the vertices `inl 0` and `inl 1`
  for `P = Fin 2`).
  For `x ≠ 0` this is the two-point Palm law at `0` and `x`.
* The finite **geometric inhomogeneous random graph** (GIRG) `G_n` is the subgraph of an IGIRG
  induced by the vertices in the cube `Q_n` of volume `n` centred at `0` (`cube`).

The edges are decided by independent uniform variables `U_uv ∈ [0, 1]`: `{u, v}` is an edge when
`U_uv < h(u - v, W_u, W_v)` (the same condition with `u` and `v` exchanged, `h` being symmetric).
Given the rest, this happens with probability `h(u - v, W_u, W_v)`, since a uniform variable on
`[0, 1]` lies below `a ∈ [0, 1]` with probability `a`. With
`μ_expl = (3 - τ) / (2β)`, `μ_log = (3 - τ) / β`, `μ_pol,α = (α - (τ - 1)) / (d (α - 2))`,
`μ_pol = 1/d + (3 - τ) / min{β, d (α - 2)}`,
`Δ₀ = 1 / (1 - log₂ min{α, τ - 1 + μβ})` and `η₀ = 1` for `μ > μ_pol`,
`η₀ = min{d (μ - μ_log), μ / μ_pol,α}` otherwise, their Theorems 1.4 and 1.6, Corollary 1.7
(whose lower bound is proved in their companion paper) and Theorem 1.9 state the following.

1. If `α ∈ (1, 2)` or `μ ∈ (μ_expl, μ_log)`, then for every `ε > 0`,
   `P(d_C(0, x) ≤ (log |x|)^(Δ₀ + ε) | 0, x ∈ 𝒞_∞) → 1` as `|x| → ∞`, on SFP and on IGIRG.
2. If `α > 2` and `μ > μ_log`, then for every `ε > 0`,
   `P(|x|^(η₀ - ε) ≤ d_C(0, x) ≤ |x|^(η₀ + ε) | 0, x ∈ 𝒞_∞) → 1`, on SFP and on IGIRG; and
   `η₀ < 1` when `μ < μ_pol`.
3. On the GIRG `G_n`, for two vertices `u_n, v_n` chosen independently and uniformly from the
   vertices in `Q_n`, and for every `ε > 0`,
   `P(d_C^{G_n}(u_n, v_n) ≤ b(|u_n - v_n|) | u_n, v_n ∈ 𝒞_max^(n)) → 1` as `n → ∞`, with
   `b(r) = (log r)^(Δ₀ + ε)` under the hypotheses of 1 and `b(r) = r^(η₀ + ε)` under those of 2.

Here `𝒞_∞` is the source's unique infinite component and `𝒞_max^(n)` the largest component of
`G_n`. Cost distances are `SimpleGraph.weightedDist` of the edge costs, with value
`∞` between vertices joined by no path.

Sources: J. Komjáthy, J. Lapinskas, J. Lengler and U. Schaller, "Four universal growth regimes in
degree-dependent first passage percolation on spatial random graphs", Forum Math. Sigma 14 (2026),
e22, <https://doi.org/10.1017/fms.2025.10161>; numbering as in arXiv:2309.11840: Definitions
1.1–1.2, Assumption 1.3, Theorems 1.4, 1.6 and 1.9, Corollary 1.7 and Setting 6.1 (the
conditioning on `0, x ∈ 𝒱`); the lower bound of Corollary 1.7 is proved in their companion paper
arXiv:2309.11880.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.SimpleGraph.WeightedDistance
public import MathlibExt.Probability.RegularVariation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProductMeasure

@[expose] public section

namespace WantedExt.Biology.Epidemiology.DegreePenalizedFirstPassageWanted

open MeasureTheory ProbabilityTheory Filter Topology
open MathlibExt.Probability.RegularVariation
open scoped NNReal ENNReal

/-! ### Spatial random graphs and cost distances -/

/-- The point of `ℝ^d` with integer coordinates `k`. -/
noncomputable def latticePoint {d : ℕ} (k : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i => (k i : ℝ)

/-- **A spatial inhomogeneous random graph from its ingredients.** On a vertex index type `V`,
the vertices present are those `v` with `A v`, at positions `x v ∈ ℝ^d` and with weights `W v`.
An unordered pair `{u, v}` of distinct present vertices is an edge when
`U {u, v} < h (x u - x v) (W u) (W v)`, or the same with `u` and `v` exchanged
(`SimpleGraph.fromRel`); when `h (-z) w₂ w₁ = h z w₁ w₂`, the two conditions agree. For a
uniform `U {u, v} ∈ [0, 1]` independent of the rest, the pair is then an edge with probability
`h (x u - x v) (W u) (W v)`. Indices `v` without `A v` are isolated. -/
def spatialGraph {d : ℕ} {V : Type*} (h : EuclideanSpace ℝ (Fin d) → ℝ → ℝ → unitInterval)
    (A : V → Prop) (x : V → EuclideanSpace ℝ (Fin d)) (W : V → ℝ) (U : Sym2 V → unitInterval) :
    SimpleGraph V :=
  SimpleGraph.fromRel fun u v => A u ∧ A v ∧ (U s(u, v) : ℝ) < h (x u - x v) (W u) (W v)

/-- **Transmission cost of a pair.** The cost `L e (W u W v)^μ` of the unordered pair
`e = {u, v}`, as a nonnegative real (`Real.toNNReal`, which leaves it unchanged when `L e ≥ 0`
and `W u W v > 0`). -/
noncomputable def edgeCost {V : Type*} (μ : ℝ) (W : V → ℝ) (L : Sym2 V → ℝ) (e : Sym2 V) :
    ℝ≥0 :=
  (L e * Sym2.lift ⟨fun u v => W u * W v, fun u v => mul_comm (W u) (W v)⟩ e ^ μ).toNNReal

/-- The vertices `u` and `v` of `G` lie in one connected component of `G`, and it is infinite. -/
def InCommonInfiniteComponent {V : Type*} (G : SimpleGraph V) (u v : V) : Prop :=
  G.Reachable u v ∧ {w | G.Reachable u w}.Infinite

/-- The vertices `u` and `v` of `G` lie in one connected component of `G`, and no vertex of `S`
has a component of larger size, sizes being `Set.ncard` of the vertex sets: the number of vertices
of a finite component, and `0` for an infinite one. -/
def InCommonLargestComponent {V : Type*} (G : SimpleGraph V) (S : Set V) (u v : V) : Prop :=
  G.Reachable u v ∧ ∀ w ∈ S, {z | G.Reachable w z}.ncard ≤ {z | G.Reachable u z}.ncard

/-! ### Scale-free percolation -/

/-- **Sample space of scale-free percolation with transmission costs.** A point `ω` holds the
vertex weights `ω.1 : ℤ^d → ℝ`, the uniform variables `ω.2.1` that decide the edges, and the
transmission factors `ω.2.2`, both indexed by the unordered pairs of points of `ℤ^d`. -/
abbrev SFPSpace (d : ℕ) : Type :=
  ((Fin d → ℤ) → ℝ) × (Sym2 (Fin d → ℤ) → unitInterval) × (Sym2 (Fin d → ℤ) → ℝ)

/-- **Law of scale-free percolation with transmission costs.** For probability measures `νW` and
`νL` (otherwise `Measure.infinitePi` gives `0`): the weights are i.i.d. with law `νW`, the uniform
variables are i.i.d. uniform on `[0, 1]`, the transmission factors are i.i.d. with law `νL`, and
the three families are independent. -/
noncomputable def sfpMeasure (d : ℕ) (νW νL : Measure ℝ) : Measure (SFPSpace d) :=
  (Measure.infinitePi fun _ => νW).prod
    ((Measure.infinitePi fun _ => (volume : Measure unitInterval)).prod
      (Measure.infinitePi fun _ => νL))

/-- **Scale-free percolation** on `ℤ^d` with connection function `h`, at the sample point `ω`:
every lattice point is a vertex, at its own position, with weight `ω.1`; a pair `{u, v}` is an
edge when `ω.2.1 {u, v} < h (u - v) (W u) (W v)` or the same with `u` and `v` exchanged
(`spatialGraph`; the two conditions agree for symmetric `h`). -/
noncomputable def sfpGraph {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ → ℝ → unitInterval)
    (ω : SFPSpace d) : SimpleGraph (Fin d → ℤ) :=
  spatialGraph h (fun _ => True) latticePoint ω.1 ω.2.1

/-- **Cost distance in scale-free percolation.** The infimum of the total costs
`∑ L_e (W_u W_v)^μ` (each as in `edgeCost`) of the walks from `u` to `v` in `sfpGraph h ω`, with
weights `ω.1` and transmission factors `ω.2.2`; it is `∞` when no walk joins them. -/
noncomputable def sfpCostDist {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ → ℝ → unitInterval)
    (μ : ℝ) (ω : SFPSpace d) (u v : Fin d → ℤ) : ℝ≥0∞ :=
  (sfpGraph h ω).weightedDist (edgeCost μ ω.1 ω.2.2) u v

/-- **Conditional law of the cost distance in scale-free percolation.** For measurable events
under the model, this is the conditional probability that `d_C(0, x)` satisfies `E` given that
`0` and `x` lie in a common infinite component (the source's event `0, x ∈ 𝒞_∞` for its unique
infinite component `𝒞_∞`). The value is zero when the conditioning event has probability zero. -/
noncomputable def sfpCondProb {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ → ℝ → unitInterval)
    (μ : ℝ) (νW νL : Measure ℝ) (E : ℝ≥0∞ → Prop) (x : Fin d → ℤ) : ℝ≥0∞ :=
  (sfpMeasure d νW νL)[{ω | E (sfpCostDist h μ ω 0 x)} |
    {ω | InCommonInfiniteComponent (sfpGraph h ω) 0 x}]

/-! ### Infinite and finite geometric inhomogeneous random graphs -/

/-- **Vertex indices of a geometric inhomogeneous random graph with planted vertices `P`**: a
planted vertex `inl p`, or `inr (k, i)`, the `i`-th Poisson point of the unit cube
`k + [0, 1]^d`. -/
abbrev GIRGVertex (d : ℕ) (P : Type) : Type :=
  P ⊕ ((Fin d → ℤ) × ℕ)

/-- **Sample space of a geometric inhomogeneous random graph with transmission costs.** A point
`ω` holds the number `ω.1 k` of Poisson points of each unit cube `k + [0, 1]^d`, their offsets
`ω.2.1 (k, i) ∈ [0, 1]^d` in the cube, the vertex weights `ω.2.2.1`, the uniform variables
`ω.2.2.2.1` that decide the edges and the transmission factors `ω.2.2.2.2`. -/
abbrev GIRGSpace (d : ℕ) (P : Type) : Type :=
  ((Fin d → ℤ) → ℕ) × (((Fin d → ℤ) × ℕ) → (Fin d → unitInterval)) × (GIRGVertex d P → ℝ) ×
    (Sym2 (GIRGVertex d P) → unitInterval) × (Sym2 (GIRGVertex d P) → ℝ)

/-- **Law of a geometric inhomogeneous random graph with transmission costs.** For probability
measures `νW` and `νL` (otherwise `Measure.infinitePi` gives `0`): the counts of the unit cubes are
i.i.d. Poisson with mean `1`; the offsets are i.i.d. uniform on `[0, 1]^d`, so that, given the
counts, the points of each cube are i.i.d. uniform in it (the mixed binomial construction of a
Poisson point process of intensity one on each cube); the weights are i.i.d. with law `νW`, the
uniform variables i.i.d. uniform on `[0, 1]`, the transmission factors i.i.d. with law `νL`, and
the five families are independent. -/
noncomputable def girgMeasure (d : ℕ) (P : Type) (νW νL : Measure ℝ) : Measure (GIRGSpace d P) :=
  (Measure.infinitePi fun _ => poissonMeasure 1).prod
    ((Measure.infinitePi fun _ => (volume : Measure (Fin d → unitInterval))).prod
      ((Measure.infinitePi fun _ => νW).prod
        ((Measure.infinitePi fun _ => (volume : Measure unitInterval)).prod
          (Measure.infinitePi fun _ => νL))))

/-- The vertex indices present at `ω`: every planted vertex, and the `i`-th point of the cube
`k + [0, 1]^d` when `i` is less than the number `ω.1 k` of Poisson points of that cube. -/
def girgPresent {d : ℕ} {P : Type} (ω : GIRGSpace d P) : GIRGVertex d P → Prop
  | .inl _ => True
  | .inr (k, i) => i < ω.1 k

/-- The positions at `ω`: `q p` for the planted vertex `p`, and `k + ω.2.1 (k, i)` for the
`i`-th point of the cube `k + [0, 1]^d`. -/
noncomputable def girgPos {d : ℕ} {P : Type} (q : P → EuclideanSpace ℝ (Fin d))
    (ω : GIRGSpace d P) : GIRGVertex d P → EuclideanSpace ℝ (Fin d)
  | .inl p => q p
  | .inr (k, i) => latticePoint k + WithLp.toLp 2 fun j => (ω.2.1 (k, i) j : ℝ)

/-- The vertices at `ω` with positions in `B`: the present indices whose position lies in `B`. -/
def girgVertices {d : ℕ} {P : Type} (q : P → EuclideanSpace ℝ (Fin d))
    (B : Set (EuclideanSpace ℝ (Fin d))) (ω : GIRGSpace d P) : Set (GIRGVertex d P) :=
  {v | girgPresent ω v ∧ girgPos q ω v ∈ B}

/-- **A geometric inhomogeneous random graph restricted to `B`**, with connection function `h`
and planted vertices at the positions `q`, at the sample point `ω`: the subgraph induced by the
vertices with positions in `B` (`girgVertices`), the other indices being isolated. For
`B = Set.univ` it is the infinite graph (IGIRG); with `P` empty, the active vertices in the
cube `Q_n` give the finite GIRG `G_n`. -/
noncomputable def girgGraph {d : ℕ} {P : Type}
    (h : EuclideanSpace ℝ (Fin d) → ℝ → ℝ → unitInterval) (q : P → EuclideanSpace ℝ (Fin d))
    (B : Set (EuclideanSpace ℝ (Fin d))) (ω : GIRGSpace d P) : SimpleGraph (GIRGVertex d P) :=
  spatialGraph h (· ∈ girgVertices q B ω) (girgPos q ω) ω.2.2.1 ω.2.2.2.1

/-- **Cost distance in a geometric inhomogeneous random graph restricted to `B`.** The infimum of
the total costs `∑ L_e (W_u W_v)^μ` (each as in `edgeCost`) of the walks from `u` to `v` in
`girgGraph h q B ω`, with weights `ω.2.2.1` and transmission factors `ω.2.2.2.2`; it is `∞` when
no walk joins them. -/
noncomputable def girgCostDist {d : ℕ} {P : Type}
    (h : EuclideanSpace ℝ (Fin d) → ℝ → ℝ → unitInterval) (μ : ℝ)
    (q : P → EuclideanSpace ℝ (Fin d)) (B : Set (EuclideanSpace ℝ (Fin d))) (ω : GIRGSpace d P)
    (u v : GIRGVertex d P) : ℝ≥0∞ :=
  (girgGraph h q B ω).weightedDist (edgeCost μ ω.2.2.1 ω.2.2.2.2) u v

/-- **Conditional law of the cost distance in the infinite GIRG.** On the infinite geometric
inhomogeneous random graph with two planted vertices at `0` (`inl 0`) and `x` (`inl 1`), the
source's graph conditioned on `0, x ∈ 𝒱`: the probability that the cost distance between them
satisfies `E`, given that they lie in a common infinite component (the source's event
`0, x ∈ 𝒞_∞`, for its unique infinite component `𝒞_∞`).
For `x ≠ 0` the two planted vertices represent the two-point Palm law. The value is this conditional
probability when the events are measurable under the model, and zero when the conditioning event has
probability zero. -/
noncomputable def igirgCondProb {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ → ℝ → unitInterval)
    (μ : ℝ) (νW νL : Measure ℝ) (E : ℝ≥0∞ → Prop) (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  (girgMeasure d (Fin 2) νW νL)[{ω | E (girgCostDist h μ ![0, x] Set.univ ω (.inl 0) (.inl 1))} |
    {ω | InCommonInfiniteComponent (girgGraph h ![0, x] Set.univ ω) (.inl 0) (.inl 1)}]

/-- The cube `Q_n = [-n^(1/d)/2, n^(1/d)/2]^d` of `ℝ^d`, of volume `n` (for `d ≥ 1`), centred
at `0`. -/
def cube (d n : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∀ i, |y i| ≤ (n : ℝ) ^ (1 / (d : ℝ)) / 2}

/-- **Probability of an event of two uniform vertices.** For a probability measure `P` and a
measurable pair fraction, the probability of `E ω u v` for `ω ∼ P` and two vertices chosen
independently and uniformly from the finite set `S ω` is the mean of the fraction
`#{(u, v) ∈ S ω × S ω | E ω u v} / #(S ω)²`, taken as `0` when `S ω` is empty. -/
noncomputable def pairProb {Ω V : Type*} [MeasurableSpace Ω] (P : Measure Ω) (S : Ω → Set V)
    (E : Ω → V → V → Prop) : ℝ≥0∞ :=
  ∫⁻ ω, ({p : V × V | p.1 ∈ S ω ∧ p.2 ∈ S ω ∧ E ω p.1 p.2}.ncard : ℝ≥0∞) /
    ((S ω).ncard : ℝ≥0∞) ^ 2 ∂P

/-- **Conditional law of the cost distance in the finite GIRG.** On the GIRG `G_n`, the subgraph of
an infinite geometric inhomogeneous random graph (with no planted vertex) induced by its vertices
in the cube `Q_n`, let `u_n, v_n` be chosen independently and uniformly from these vertices.
For measurable events under the model, this is the conditional probability that the cost
distance `d_C^{G_n}(u_n, v_n)` and the Euclidean distance `|u_n - v_n|` satisfy `E` given that
`u_n` and `v_n` lie in a common largest component of `G_n` (the event `u_n, v_n ∈ 𝒞_max^(n)`).
The value is zero when the conditioning event has probability zero. -/
noncomputable def girgCondProb {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ → ℝ → unitInterval)
    (μ : ℝ) (νW νL : Measure ℝ) (E : ℝ≥0∞ → ℝ → Prop) (n : ℕ) : ℝ≥0∞ :=
  pairProb (girgMeasure d Empty νW νL) (girgVertices Empty.elim (cube d n))
      (fun ω u v => InCommonLargestComponent (girgGraph h Empty.elim (cube d n) ω)
          (girgVertices Empty.elim (cube d n) ω) u v ∧
        E (girgCostDist h μ Empty.elim (cube d n) ω u v)
          ‖girgPos Empty.elim ω u - girgPos Empty.elim ω v‖) /
    pairProb (girgMeasure d Empty νW νL) (girgVertices Empty.elim (cube d n))
      (fun ω u v => InCommonLargestComponent (girgGraph h Empty.elim (cube d n) ω)
        (girgVertices Empty.elim (cube d n) ω) u v)

/-! ### The growth exponents -/

/-- The explosion threshold `μ_expl = (3 - τ) / (2β)` of the penalty strength. -/
noncomputable def muExpl (τ β : ℝ) : ℝ := (3 - τ) / (2 * β)

/-- For `α > 2`, the threshold `μ_log = (3 - τ) / β` between polylogarithmic and polynomial
growth. -/
noncomputable def muLog (τ β : ℝ) : ℝ := (3 - τ) / β

/-- For `α > 2`, the threshold `μ_pol,α = (α - (τ - 1)) / (d (α - 2))`. -/
noncomputable def muPolAlpha (d : ℕ) (τ α : ℝ) : ℝ := (α - (τ - 1)) / (d * (α - 2))

/-- For `α > 2`, the threshold `μ_pol = 1/d + (3 - τ) / min{β, d (α - 2)}` between strictly
sublinear and linear polynomial growth. -/
noncomputable def muPol (d : ℕ) (τ α β : ℝ) : ℝ := 1 / d + (3 - τ) / min β (d * (α - 2))

/-- The polylogarithmic growth exponent `Δ₀ = 1 / (1 - log₂ min{α, τ - 1 + μβ})`. -/
noncomputable def delta0 (τ α β μ : ℝ) : ℝ := 1 / (1 - Real.logb 2 (min α (τ - 1 + μ * β)))

/-- The polynomial growth exponent: `η₀ = 1` if `μ > μ_pol`, and
`η₀ = min{d (μ - μ_log), μ / μ_pol,α}` if `μ ≤ μ_pol`. -/
noncomputable def eta0 (d : ℕ) (τ α β μ : ℝ) : ℝ :=
  if muPol d τ α β < μ then 1 else min (d * (μ - muLog τ β)) (μ / muPolAlpha d τ α)

/-! ### The growth regimes -/

/-- **Growth regimes of degree-penalized first passage percolation** (Komjáthy, Lapinskas,
Lengler and Schaller, Theorems 1.4, 1.6 and 1.9 and Corollary 1.7). Let `d ≥ 1`, `τ ∈ (2, 3)`,
`α > 1`, `c̲ > 0` and `c̄` real. Let `h : ℝ^d × ℝ × ℝ → [0, 1]` be measurable and symmetric
(`h (-z) w₂ w₁ = h z w₁ w₂`, so that the pair `{u, v}` is an edge with probability
`h (u - v) (W_u) (W_v)`), with
`c̲ min{1, w₁ w₂ / |z|^d}^α ≤ h z w₁ w₂ ≤ c̄ min{1, w₁ w₂ / |z|^d}^α` for `z ≠ 0` and
`w₁, w₂ ≥ 1`. Let the weight law `νW` be a probability measure on `[1, ∞)` with
`νW (w, ∞) = ℓ(w) / w^(τ-1)` for `w ≥ 1`, `ℓ` slowly varying. Let `β, c₁, t₀ > 0` and `c₂`
real, and let the transmission law `νL` be a probability measure with
`c₁ t^β ≤ νL (-∞, t] ≤ c₂ t^β` for `t ∈ [0, t₀]` (so the transmission factors are positive almost
surely). Let `μ > 0`. Write `μ_expl`, `μ_log`, `μ_pol`, `Δ₀` and `η₀` for `muExpl τ β`,
`muLog τ β`, `muPol d τ α β`, `delta0 τ α β μ` and `eta0 d τ α β μ`. Write `d_C(0, x)` for the
cost distance between the vertices at `0` and `x` of scale-free percolation (`sfpCostDist`), or
of the infinite GIRG with two vertices planted at `0` and `x` (`girgCostDist`), and
`0, x ∈ 𝒞_∞` for the event that they lie in a common infinite component. On the finite GIRG
`G_n`, induced on the cube `Q_n` of volume `n`, write `u_n, v_n` for two independent uniform
vertices, `d_C^{G_n}` for the cost distance in `G_n` and `u_n, v_n ∈ 𝒞_max^(n)` for the event
that they lie in a common largest component of `G_n` (`girgCondProb`). Then:

1. If `α < 2` or `μ_expl < μ < μ_log`, then for every `ε > 0`, as `|x| → ∞`, the probability that
   `d_C(0, x) ≤ (log |x|)^(Δ₀ + ε)` given `0, x ∈ 𝒞_∞` tends to `1` on scale-free percolation
   (`x ∈ ℤ^d`) and on the infinite GIRG (`x ∈ ℝ^d`); and on the finite GIRG `G_n`, as `n → ∞`,
   the probability that `d_C^{G_n}(u_n, v_n) ≤ (log |u_n - v_n|)^(Δ₀ + ε)` given
   `u_n, v_n ∈ 𝒞_max^(n)` tends to `1`.
2. If `α > 2` and `μ > μ_log`, then for every `ε > 0` the probability that
   `|x|^(η₀ - ε) ≤ d_C(0, x) ≤ |x|^(η₀ + ε)` given `0, x ∈ 𝒞_∞` tends to `1` on scale-free
   percolation and on the infinite GIRG (the lower bound is proved in the source's companion
   paper); the probability that `d_C^{G_n}(u_n, v_n) ≤ |u_n - v_n|^(η₀ + ε)` given
   `u_n, v_n ∈ 𝒞_max^(n)` tends to `1`; and `η₀ < 1` when `μ < μ_pol` (strictly sublinear
   growth), while `η₀ = 1` for `μ > μ_pol` by definition.

The constants `c̄` and `c₂` need no sign condition (the bounds force `c̄ ≥ c̲` and `c₂ ≥ c₁`). For
`α < 2` no lower bound on `μ` beyond `μ > 0` is assumed: the source's Theorem 1.4 assumes
`τ ∈ (2, 3)`, `α > 1` and `μ > 0`, and `α ∈ (1, 2)` or `μ ∈ (μ_expl, μ_log)`. The graph page
restricts both regimes to `μ > μ_expl`. Part 1 also asks for all three bounds when `1 < α < 2` and
`0 < μ ≤ μ_expl`, with the same exponent `Δ₀ + ε` for every `ε > 0`.

Source: J. Komjáthy, J. Lapinskas, J. Lengler and U. Schaller, Forum Math. Sigma 14 (2026), e22,
<https://doi.org/10.1017/fms.2025.10161> (arXiv:2309.11840), Theorems 1.4, 1.6 and 1.9 and
Corollary 1.7; the lower bound of Corollary 1.7 is from their companion paper
arXiv:2309.11880. -/
theorem_wanted growth_regimes (d : ℕ) (hd : 0 < d) (τ α cl cu : ℝ) (hτ : 2 < τ ∧ τ < 3)
    (hα : 1 < α) (hcl : 0 < cl) (h : EuclideanSpace ℝ (Fin d) → ℝ → ℝ → unitInterval)
    (hmeas : Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ × ℝ => h p.1 p.2.1 p.2.2)
    (hsymm : ∀ z w₁ w₂, h (-z) w₂ w₁ = h z w₁ w₂)
    (hbound : ∀ z : EuclideanSpace ℝ (Fin d), z ≠ 0 → ∀ w₁ w₂ : ℝ, 1 ≤ w₁ → 1 ≤ w₂ →
      cl * min 1 (w₁ * w₂ / ‖z‖ ^ d) ^ α ≤ (h z w₁ w₂ : ℝ) ∧
        (h z w₁ w₂ : ℝ) ≤ cu * min 1 (w₁ * w₂ / ‖z‖ ^ d) ^ α)
    (νW : Measure ℝ) [IsProbabilityMeasure νW] (ℓ : ℝ → ℝ) (hℓ : IsSlowlyVarying ℓ)
    (hW : νW (Set.Iio 1) = 0) (hWtail : ∀ w, 1 ≤ w → νW.real (Set.Ioi w) = ℓ w / w ^ (τ - 1))
    (νL : Measure ℝ) [IsProbabilityMeasure νL] (β c₁ c₂ t₀ : ℝ) (hβ : 0 < β) (hc₁ : 0 < c₁)
    (ht₀ : 0 < t₀)
    (hL : ∀ t ∈ Set.Icc 0 t₀, c₁ * t ^ β ≤ νL.real (Set.Iic t) ∧ νL.real (Set.Iic t) ≤ c₂ * t ^ β)
    (μ : ℝ) (hμ : 0 < μ) :
    ((α < 2 ∨ (muExpl τ β < μ ∧ μ < muLog τ β)) → ∀ ε > 0,
      Tendsto (fun x : Fin d → ℤ => sfpCondProb h μ νW νL
          (· ≤ ENNReal.ofReal (Real.log ‖latticePoint x‖ ^ (delta0 τ α β μ + ε))) x)
        (comap (fun x => ‖latticePoint x‖) atTop) (𝓝 1) ∧
      Tendsto (fun x : EuclideanSpace ℝ (Fin d) => igirgCondProb h μ νW νL
          (· ≤ ENNReal.ofReal (Real.log ‖x‖ ^ (delta0 τ α β μ + ε))) x)
        (comap norm atTop) (𝓝 1) ∧
      Tendsto (girgCondProb h μ νW νL
          (fun D r => D ≤ ENNReal.ofReal (Real.log r ^ (delta0 τ α β μ + ε))))
        atTop (𝓝 1)) ∧
    ((2 < α ∧ muLog τ β < μ) → (∀ ε > 0,
      Tendsto (fun x : Fin d → ℤ => sfpCondProb h μ νW νL
          (fun D => ENNReal.ofReal (‖latticePoint x‖ ^ (eta0 d τ α β μ - ε)) ≤ D ∧
            D ≤ ENNReal.ofReal (‖latticePoint x‖ ^ (eta0 d τ α β μ + ε))) x)
        (comap (fun x => ‖latticePoint x‖) atTop) (𝓝 1) ∧
      Tendsto (fun x : EuclideanSpace ℝ (Fin d) => igirgCondProb h μ νW νL
          (fun D => ENNReal.ofReal (‖x‖ ^ (eta0 d τ α β μ - ε)) ≤ D ∧
            D ≤ ENNReal.ofReal (‖x‖ ^ (eta0 d τ α β μ + ε))) x)
        (comap norm atTop) (𝓝 1) ∧
      Tendsto (girgCondProb h μ νW νL
          (fun D r => D ≤ ENNReal.ofReal (r ^ (eta0 d τ α β μ + ε))))
        atTop (𝓝 1)) ∧
      (μ < muPol d τ α β → eta0 d τ α β μ < 1))

end WantedExt.Biology.Epidemiology.DegreePenalizedFirstPassageWanted
