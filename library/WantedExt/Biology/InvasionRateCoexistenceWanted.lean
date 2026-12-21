/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationDynamics.InvasionRateCoexistence
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# From boundary repulsion to an interior stationary law

These are ordinary invariant laws, without conditioning on survival. The joint
transition law is tied to the ecological coefficients by their martingale problem.
-/

@[expose] public section

namespace PopulationDynamics.Invasion

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Matrix

/-- The per-capita drifts `fᵢ(x,k)`, noise amplitudes `gᵢ(x,k)`, Brownian factor `Γ`
(covariance `ΓᵀΓ`), and environmental rate matrix `q(x)` for `n` species and `m` environments.
The regularity and sign restrictions are hypotheses, not part of these data.

Sources: Hening and Li, *Stationary distributions of persistent ecological systems*,
arXiv:2003.04398v2, (2.1), (3.1)–(3.2), (4.1)–(4.2). -/
structure EcologicalCoefficients (n m : ℕ) where
  /-- Per-capita deterministic drift by species and joint state.
Sources: Hening and Li, arXiv:2003.04398v2, (4.1). -/
  f : Fin n → State n m → ℝ
  /-- Per-capita noise amplitude by species and joint state.
Sources: Hening and Li, arXiv:2003.04398v2, (4.1). -/
  g : Fin n → State n m → ℝ
  /-- Factor taking independent Brownian coordinates to environmental noise via its transpose.
Sources: Hening and Li, arXiv:2003.04398v2, (2.1), (4.1). -/
  Γ : Matrix (Fin n) (Fin n) ℝ
  /-- Environmental switching rates, indexed by origin and destination environment.
Sources: Hening and Li, arXiv:2003.04398v2, (3.2), (4.2). -/
  q : (Fin n → ℝ≥0) → Matrix (Fin m) (Fin m) ℝ

namespace EcologicalCoefficients

variable {n m : ℕ}

/-- For environmental covariance `Σ = ΓᵀΓ`, the generator acts on a test `φ(x,k)` by drift
`∑ᵢ xᵢ fᵢ ∂ᵢφ`, diffusion `½ ∑ᵢⱼ xᵢ xⱼ gᵢ gⱼ σᵢⱼ ∂ᵢⱼφ`, and switching `∑ₗ qₖₗ φ(x,l)`.
Derivatives are of ambient real test functions. In the model they are tested only on compactly
supported functions twice continuously differentiable in the densities for each environment.

Sources: Hening and Li, arXiv:2003.04398v2, (2.1), (4.1)–(4.2), Appendix A, (A.2). -/
noncomputable def generator (d : EcologicalCoefficients n m) (φ : Fin m → (Fin n → ℝ) → ℝ)
    (z : State n m) : ℝ :=
  let x : Fin n → ℝ := fun i => z.1 i
  let σ := d.Γ.transpose * d.Γ
  (∑ i, x i * d.f i z * fderiv ℝ (φ z.2) x (Pi.single i 1)) +
    (∑ i, ∑ j, x i * x j * d.g i z * d.g j z * σ i j *
      fderiv ℝ (fun y => fderiv ℝ (φ z.2) y (Pi.single i 1)) x (Pi.single j 1)) / 2 +
    ∑ l, d.q z.1 z.2 l * φ l x

/-- `K` is a Markov transition semigroup, initially the identity, realized from each `x` by
`Z` under a probability law `P x` on a filtered space. The adapted joint process starts at `x`,
has continuous densities and right-continuous environmental paths with finitely many jumps on
bounded intervals. Its time marginals are `K t x`. For each compactly supported, modewise `C²`
test, its increment minus its integrated generator is a martingale for the specified filtration.

Sources: Hening and Li, arXiv:2003.04398v2, (2.1), (3.1)–(3.2), (4.1)–(4.2), Appendix A;
Ethier and Kurtz, *Markov Processes: Characterization and Convergence*, ch. 4, §3. -/
def Realizes (d : EcologicalCoefficients n m) {Ω : Type*} [MeasurableSpace Ω]
    (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (P : State n m → Measure Ω)
    (Z : ℝ≥0 → Ω → State n m) (K : ℝ≥0 → Kernel (State n m) (State n m)) : Prop :=
  (∀ t, IsMarkovKernel (K t)) ∧ K 0 = Kernel.id ∧ (∀ s t, K (s + t) = K t ∘ₖ K s) ∧
  (∀ t, StronglyMeasurable[ℱ t] (Z t)) ∧ ∀ x, IsProbabilityMeasure (P x) ∧
    (∀ t, (P x).map (Z t) = K t x) ∧
    (∀ᵐ ω ∂P x, Z 0 ω = x ∧ Continuous (fun t => (Z t ω).1) ∧
      (∀ t, ContinuousWithinAt (fun s => (Z s ω).2) (Ici t) t) ∧
      ∀ T : ℝ≥0, ∃ J : Finset ℝ≥0, ∀ t ≤ T, t ∉ J → ContinuousAt (fun s => (Z s ω).2) t) ∧
    ∀ φ : Fin m → (Fin n → ℝ) → ℝ, (∀ k, ContDiff ℝ 2 (φ k) ∧ HasCompactSupport (φ k)) →
      Martingale (fun (t : ℝ≥0) ω => φ (Z t ω).2 (fun i => ((Z t ω).1 i : ℝ)) -
        φ (Z 0 ω).2 (fun i => ((Z 0 ω).1 i : ℝ)) -
        ∫ s in (0 : ℝ)..(t : ℝ), d.generator φ (Z s.toNNReal ω)) ℱ (P x)

/-- Uniform version over the finite environments of the tail inequality (A.1): there are
positive `cᵢ, γ, η` and a radius outside which the generator of `log(1 + c·x)` plus
`γ (1 + ∑ᵢ (|fᵢ| + gᵢ²))` is at most `−η`. There is no switching correction to a function
independent of the environment. For one mode this is exactly the strict negative limsup in (A.1).

Sources: Hening and Li, arXiv:2003.04398v2, Assumption A.1(3) and Appendix A.3(1). -/
def Dissipative (d : EcologicalCoefficients n m) : Prop :=
  ∃ c : Fin n → ℝ, (∀ i, 0 < c i) ∧ ∃ γ η R : ℝ, 0 < γ ∧ 0 < η ∧
    ∀ z : State n m, let x : Fin n → ℝ := fun i => z.1 i
      let u := 1 + ∑ i, c i * x i
      let σ := d.Γ.transpose * d.Γ
      R ≤ ‖x‖ → (∑ i, c i * x i * d.f i z) / u -
        (∑ i, ∑ j, σ i j * c i * c j * x i * x j * d.g i z * d.g j z) / (2 * u ^ 2) +
        γ * (1 + ∑ i, (|d.f i z| + d.g i z ^ 2)) ≤ -η

/-- For a PDMP the noise is identically zero and the drift of a positive linear function `c·x`
is negative outside a bounded set in every environment. The strict inequality is a tail
condition, not a condition at the absorbing zero density.

Sources: Hening and Li, arXiv:2003.04398v2, Appendix A.2, compact trapping after (A.2). -/
def TrappingPDMP (d : EcologicalCoefficients n m) : Prop :=
  (∀ i z, d.g i z = 0) ∧ ∃ c : Fin n → ℝ, (∀ i, 0 < c i) ∧ ∃ R : ℝ,
    ∀ z : State n m, R ≤ ‖fun i => (z.1 i : ℝ)‖ → ∑ i, c i * (z.1 i : ℝ) * d.f i z < 0

/-- At each nonnegative density and each mode the per-capita diffusion matrix with entries
`gᵢ gⱼ (ΓᵀΓ)ᵢⱼ` is positive definite. The factors `xᵢ` multiplying the population SDE are not
part of this condition, which also applies on faces of the orthant.

Sources: Hening and Li, arXiv:2003.04398v2, Assumption A.1(1). -/
def Nondegenerate (d : EcologicalCoefficients n m) : Prop :=
  ∀ z : State n m, Matrix.PosDef (fun i j => d.g i z * d.g j z * (d.Γ.transpose * d.Γ) i j)

/-- There is a strictly interior state accessible from every interior start (every open
neighborhood can be reached with positive probability), and a neighborhood on which all kernels
at one common positive time dominate the same nonzero measure.

Sources: Benaïm, *Stochastic persistence*, arXiv:1806.08450, (27), Theorem 4.10 and
Corollary 6.3; Hening and Li, arXiv:2003.04398v2, Appendices A.2–A.3. -/
def AccessibleDoeblin (K : ℝ≥0 → Kernel (State n m) (State n m)) : Prop :=
  ∃ z : State n m, (∀ i, 0 < z.1 i) ∧
    (∀ x : State n m, (∀ i, 0 < x.1 i) → ∀ U : Set (State n m), IsOpen U → z ∈ U →
      ∃ t : ℝ≥0, 0 < K t x U) ∧
    ∃ U ∈ 𝓝 z, ∃ t : ℝ≥0, 0 < t ∧ ∃ ξ : Measure (State n m), ξ ≠ 0 ∧ ∀ x ∈ U, ξ ≤ K t x

/-- **Invasion-rate criterion for stochastic coexistence.** For positive finite numbers of
species and modes let `K` be realized by the population martingale problem with coefficients
`f, g, Γ, q`, initialized at each joint state. Assume modewise locally Lipschitz `fᵢ,gᵢ` and
bounded continuous switching rates with nonnegative off-diagonals, zero row sums and irreducible
positive-rate graph at every density. Use (A.1) and positive definite per-capita diffusion for
one-mode SDEs, compact trapping for PDMPs, or the uniform (A.1) tail condition for switching
SDEs. Suppose some corrected invasion rate is strictly positive for every invariant boundary
probability, including mixtures. Then for each `ε > 0` a single `δ > 0` gives asymptotic lower
probability at least `1 − ε` of every density being at least `δ`, from every interior start.

Under an accessible Doeblin point, or in the one-mode nondegenerate diffusion case, there is
exactly one invariant probability carried by the interior and transition laws approach it in
total variation from every interior state. A common positive exponential rate, with a prefactor
that may depend on the initial state, is stated only for the one-mode nondegenerate diffusion
(Theorem 2.1). Theorems 3.1 and 4.1 also give exponential rates under their additional
irreducibility assumptions; for switching models this statement includes convergence but not
those rate estimates. The accessible Doeblin point expresses probabilistic irreducibility; the
accessible strong bracket of Appendix A.2 supplies it for smooth PDMP fields. Appendix A.3 allows
other return-to-compact conditions; here its explicitly suggested (A.1) alternative is used.

Sources: Hening and Li, *Stationary distributions of persistent ecological systems*,
arXiv:2003.04398v2, Theorems 2.1, 3.1, 4.1, (2.2)–(2.3), (3.3)–(3.4), (4.3)–(4.4), Appendix A;
Benaïm, *Stochastic persistence*, arXiv:1806.08450, Theorem 4.10 and Corollary 6.3. -/
theorem_wanted coexistence_of_invasion {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (d : EcologicalCoefficients n m) {Ω : Type*} [MeasurableSpace Ω]
    (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (P : State n m → Measure Ω)
    (Z : ℝ≥0 → Ω → State n m) (K : ℝ≥0 → Kernel (State n m) (State n m))
    (hmodel : d.Realizes ℱ P Z K)
    (hcoeff : ∀ i k, LocallyLipschitz (fun x => d.f i (x, k)) ∧
      LocallyLipschitz (fun x => d.g i (x, k)))
    (hswitch : ∀ k l, Continuous (fun x => d.q x k l) ∧
      (∃ B : ℝ, ∀ x, |d.q x k l| ≤ B) ∧ (k ≠ l → ∀ x, 0 ≤ d.q x k l))
    (hrows : ∀ x k, ∑ l, d.q x k l = 0)
    (hchain : ∀ x k l, Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < d.q x a b) k l)
    (htail : d.TrappingPDMP ∨ (d.Dissipative ∧ (m = 1 → d.Nondegenerate)))
    (hrepel : ∀ μ, IsBoundaryLaw K μ → ∃ i, 0 < invasionRate (logGrowth d.f d.g
      (d.Γ.transpose * d.Γ)) μ i) :
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x : State n m, (∀ i, 0 < x.1 i) →
      1 - ε ≤ liminf (fun t : ℝ≥0 => (K t x).real {z | ∀ i, δ ≤ (z.1 i : ℝ)}) atTop) ∧
    ((AccessibleDoeblin K ∨ (m = 1 ∧ d.Nondegenerate)) →
      ∃ π : Measure (State n m), IsProbabilityMeasure π ∧ π {z | ∀ i, 0 < z.1 i} = 1 ∧
        (∀ t, (K t).Invariant π) ∧
        (∀ ν : Measure (State n m), IsProbabilityMeasure ν → ν {z | ∀ i, 0 < z.1 i} = 1 →
          (∀ t, (K t).Invariant ν) → ν = π) ∧
        (∀ x : State n m, (∀ i, 0 < x.1 i) → Tendsto (fun t => tvDist (K t x) π) atTop (𝓝 0)) ∧
        ((m = 1 ∧ d.Nondegenerate) → ∃ α : ℝ, 0 < α ∧ ∀ x : State n m, (∀ i, 0 < x.1 i) →
          ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ≥0, tvDist (K t x) π ≤ C * Real.exp (-α * (t : ℝ))))

/-- **Two competitors in two switching environments.** In each mode `k` suppose species `i` has
per-capita drift `ℓᵢ(k) − ∑ⱼ aᵢⱼ(k)xⱼ` with all competition coefficients strictly positive,
no diffusion, and constant positive switching rates `r` (zero to one) and `s` (one to zero).
The joint laws realize this PDMP. Assume each species' intrinsic growth averaged under the
environmental weights `(s/(r+s), r/(r+s))` is positive. For each species take an invariant
probability carried by its positive single-species axis. If both missing species have positive
invasion rates at the opposite axis laws, then both persist in probability and there is a unique
invariant probability carried by the interior, approached weakly from every interior start.
No total-variation assertion is made here without the extra irreducibility of Theorem 3.1.

Sources: Hening and Li, *Stationary distributions of persistent ecological systems*,
arXiv:2003.04398v2, (3.3), (6.4) and Theorem 6.1. -/
theorem_wanted switching_competitors_coexist
    (ℓ : Fin 2 → Fin 2 → ℝ) (a : Fin 2 → Fin 2 → Fin 2 → ℝ) (ha : ∀ i j k, 0 < a i j k)
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s)
    (d : EcologicalCoefficients 2 2)
    (hf : ∀ i z, d.f i z = ℓ i z.2 - ∑ j, a i j z.2 * (z.1 j : ℝ))
    (hg : ∀ i z, d.g i z = 0)
    (hq : ∀ x, d.q x 0 0 = -r ∧ d.q x 0 1 = r ∧ d.q x 1 0 = s ∧ d.q x 1 1 = -s)
    {Ω : Type*} [MeasurableSpace Ω] (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (P : State 2 2 → Measure Ω) (Z : ℝ≥0 → Ω → State 2 2)
    (K : ℝ≥0 → Kernel (State 2 2) (State 2 2)) (hmodel : d.Realizes ℱ P Z K)
    (hsolo : ∀ i, 0 < s / (r + s) * ℓ i 0 + r / (r + s) * ℓ i 1)
    (μ : Fin 2 → Measure (State 2 2)) (hprob : ∀ i, IsProbabilityMeasure (μ i))
    (hinv : ∀ i t, (K t).Invariant (μ i))
    (haxis : ∀ i, (μ i) {z | 0 < z.1 i ∧ ∀ j, j ≠ i → z.1 j = 0} = 1)
    (hmutual : 0 < invasionRate d.f (μ 1) 0 ∧ 0 < invasionRate d.f (μ 0) 1) :
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x : State 2 2, (∀ i, 0 < x.1 i) →
      1 - ε ≤ liminf (fun t : ℝ≥0 => (K t x).real {z | ∀ i, δ ≤ (z.1 i : ℝ)}) atTop) ∧
    ∃ π : Measure (State 2 2), IsProbabilityMeasure π ∧ π {z | ∀ i, 0 < z.1 i} = 1 ∧
      (∀ t, (K t).Invariant π) ∧
      (∀ ν : Measure (State 2 2), IsProbabilityMeasure ν → ν {z | ∀ i, 0 < z.1 i} = 1 →
        (∀ t, (K t).Invariant ν) → ν = π) ∧
      ∀ x : State 2 2, (∀ i, 0 < x.1 i) → ∀ φ : BoundedContinuousFunction (State 2 2) ℝ,
        Tendsto (fun t => ∫ z, φ z ∂K t x) atTop (𝓝 (∫ z, φ z ∂π))

end EcologicalCoefficients

end PopulationDynamics.Invasion
