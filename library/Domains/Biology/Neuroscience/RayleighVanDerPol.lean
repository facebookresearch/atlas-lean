/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-!
# Rayleigh–van der Pol oscillators with diffusion in both coordinates

The network is specified by a simple graph, a parameter tuple at each vertex and a coupling
strength. The coupling uses the degree of the receiving vertex; the synchronization error,
in contrast, gives each vertex the same weight. Time starts at zero. The synchronization
criteria concern connected graphs with at least two vertices.

The model, the trajectory-level synchronization criterion and the quantities in the
Lyapunov bound and contraction criterion follow the ATLAS roadmap entry *Bounded
synchronization of heterogeneous Rayleigh–van der Pol oscillators*, Model, Lyapunov and
contraction theorems. Its reference is F. Alderisio, B. G. Bardy and M. di Bernardo,
*Entrainment and synchronization in networks of Rayleigh–van der Pol oscillators with
diffusive and Haken–Kelso–Bunz couplings*, Biological Cybernetics 110 (2016), 151–169,
Definitions 1–6, Theorems 1–2 and Corollary 1, Eqs. 8, 25, 36–46 (not read; unverified).
-/

public section

namespace Domains.Biology.Neuroscience.RayleighVanDerPol

noncomputable section

open scoped BigOperators

/-- The four real coefficients of a single hybrid oscillator: the two nonlinear damping
coefficients, the linear velocity gain and the frequency parameter, respectively. -/
structure Parameters where
  α : ℝ
  β : ℝ
  γ : ℝ
  ω : ℝ

/-- An HKB oscillator at position `p` and velocity `v`, with external acceleration `u`.
Its derivatives are `v` and `(γ - α p² - β v²) v - ω² p + u`. -/
abbrev hkbField (θ : Parameters) (z : ℝ × ℝ) (u : ℝ) : ℝ × ℝ :=
  (z.2, (θ.γ - θ.α * z.1 ^ 2 - θ.β * z.2 ^ 2) * z.2 - θ.ω ^ 2 * z.1 + u)

variable {ι : Type*} [Fintype ι]

/-- The random-walk Laplacian: divide row `i` of `D - A` by its degree. For nonisolated
vertices the diagonal is one and the neighbour entries are `-1 / degree i`. An isolated
vertex gives a zero row (division by zero in the reals is zero). -/
abbrev degreeNormalizedLaplacian [DecidableEq ι] (G : SimpleGraph ι) [DecidableRel G.Adj] :
    Matrix ι ι ℝ :=
  Matrix.of fun i j => G.lapMatrix ℝ i j / G.degree i

/-- On a connected graph with at least two vertices, the second eigenvalue of the
row-normalized Laplacian is specified as its least strictly positive real eigenvalue. -/
abbrev IsAlgebraicConnectivity [DecidableEq ι] (G : SimpleGraph ι) [DecidableRel G.Adj]
    (μ : ℝ) : Prop :=
  IsLeast {r : ℝ | 0 < r ∧ r ∈ spectrum ℝ (degreeNormalizedLaplacian G)} μ

/-- Diffusion at vertex `i` with strength `c`: the sum of the neighbour states minus the
local state once per neighbour, scaled by `c / degree i`. It is zero at isolated vertices. -/
abbrev diffusiveCoupling (G : SimpleGraph ι) [DecidableRel G.Adj] (c : ℝ)
    (x : ι → ℝ × ℝ) (i : ι) : ℝ × ℝ :=
  (c / G.degree i) • ∑ j ∈ G.neighborFinset i, (x j - x i)

/-- Network vector field: each node follows its own unforced oscillator and receives
position and velocity diffusion with the same gain `c`. -/
abbrev fullStateField (G : SimpleGraph ι) [DecidableRel G.Adj] (θ : ι → Parameters) (c : ℝ)
    (x : ι → ℝ × ℝ) (i : ι) : ℝ × ℝ :=
  hkbField (θ i) (x i) 0 + diffusiveCoupling G c x i

/-- Arithmetic means of the four parameters over the nodes, including the mean of the
frequencies themselves. For an empty network all four components are zero. -/
abbrev meanParameters (θ : ι → Parameters) : Parameters where
  α := 𝔼 i, (θ i).α
  β := 𝔼 i, (θ i).β
  γ := 𝔼 i, (θ i).γ
  ω := 𝔼 i, (θ i).ω

-- The roadmap specifies averaged parameters and the nodes as particular solutions, but
-- gives no virtual ODE. We keep the parameter mismatch as an input evaluated on x, not z.
-- At z = xᵢ the input restores the local field and the i-th diffusion summand vanishes.
/-- Virtual oscillator driven by the complete network `x` at time `t`. Its intrinsic field
uses the mean parameters, its acceleration input is the difference of the local and mean
accelerations at node `i`, and its diffusion is `c / (N - 1)` times the sum of `xⱼ - z`
over all nodes. The diffusion term is zero for a single node. -/
abbrev virtualField (θ : ι → Parameters) (c : ℝ) (x : ℝ → ι → ℝ × ℝ) (i : ι)
    (t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  let avg := meanParameters θ
  let u := (hkbField (θ i) (x t i) 0).2 - (hkbField avg (x t i) 0).2
  hkbField avg z u + (c / (Fintype.card ι - 1 : ℝ)) • ∑ j, (x t j - z)

/-- The error `η` is the Euclidean length of all deviations from the arithmetic mean state,
without dividing the sum of squares by the number of vertices. The empty sum gives zero. -/
abbrev synchronizationError (x : ι → ℝ × ℝ) : ℝ :=
  let p := 𝔼 i, (x i).1
  let v := 𝔼 i, (x i).2
  Real.sqrt (∑ i, (((x i).1 - p) ^ 2 + ((x i).2 - v) ^ 2))

/-- A strictly positive tolerance `ε` bounds the synchronization error of `x` at every time
strictly after some nonnegative transient. Both the tolerance and transient are allowed to
depend on the trajectory. -/
abbrev IsSynchronizedWithin (x : ℝ → ι → ℝ × ℝ) (ε : ℝ) : Prop :=
  0 < ε ∧ ∃ T ≥ (0 : ℝ), ∀ t > T, synchronizationError (x t) ≤ ε

/-- The trajectory `x` achieves bounded synchronization if its Euclidean error about the
arithmetic mean is at most some positive tolerance after a finite transient. -/
abbrev BoundedSynchronization (x : ℝ → ι → ℝ × ℝ) : Prop :=
  ∃ ε, IsSynchronizedWithin x ε

/-- `m` is the finite least upper bound of the absolute value of one coordinate of `x`
over all vertices and all nonnegative times. -/
abbrev IsComponentSupremum (x : ℝ → ι → ℝ × ℝ) (coord : ℝ × ℝ → ℝ) (m : ℝ) : Prop :=
  IsLUB {a : ℝ | ∃ t ≥ (0 : ℝ), ∃ i, a = |coord (x t i)|} m

/-- For position and velocity suprema `p` and `v`, the estimate `M` for the part of the
unforced field left after removing the common linear velocity gain. Each parameter maximum
is taken independently over the nonempty vertex set and uses absolute values. -/
abbrev heterogeneityBound [Nonempty ι] (θ : ι → Parameters) (p v : ℝ) : ℝ :=
  let a := Finset.univ.sup' Finset.univ_nonempty fun i => |(θ i).α|
  let b := Finset.univ.sup' Finset.univ_nonempty fun i => |(θ i).β|
  let w := Finset.univ.sup' Finset.univ_nonempty fun i => |(θ i).ω|
  (1 + a * p ^ 2 + b * v ^ 2) * v + w ^ 2 * p

/-- Positive diagonal entries `p₁`, `p₂` of the Lyapunov weight and the positive first
entry `w` of the QUAD weight. The latter's second entry is `γ p₂` for common gain `γ`. -/
structure QuadWeights where
  p₁ : ℝ
  p₂ : ℝ
  w : ℝ
  p₁_pos : 0 < p₁
  p₂_pos : 0 < p₂
  w_pos : 0 < w

/-- Excess of the weighted diffusion rate over the larger diagonal entry of the QUAD
weight, for common gain `γ`, algebraic connectivity `μ` and coupling strength `c`. -/
abbrev QuadWeights.margin (q : QuadWeights) (γ μ c : ℝ) : ℝ :=
  c * μ * min q.p₁ q.p₂ - max q.w (γ * q.p₂)

/-- Candidate error bound for `N` oscillators with heterogeneity estimate `M`. Only
positive margins are admissible; the formula returns zero at a zero denominator. -/
abbrev QuadWeights.errorBound (q : QuadWeights) (N : ℕ) (M γ μ c : ℝ) : ℝ :=
  Real.sqrt N * M * max q.p₁ q.p₂ / q.margin γ μ c

end

end Domains.Biology.Neuroscience.RayleighVanDerPol
