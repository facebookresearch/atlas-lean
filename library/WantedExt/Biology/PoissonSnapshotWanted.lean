/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Process.PoissonProcess
public import MathlibExt.Probability.Diffusion.FokkerPlanckGradient
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Poisson snapshots of birth–diffusion–death particles

The population is constructed from independent clocks and diffusion paths before its law
and absorbing stationary intensity are stated.
-/

@[expose] public section

namespace WantedExt.Biology.PoissonSnapshotWanted

open MeasureTheory ProbabilityTheory Set
open MathlibExt.Probability.FokkerPlanck
open scoped NNReal ENNReal BigOperators Topology

/-- Points of `ℝ^d`, written as functions `Fin d → ℝ`, with Lebesgue measure as volume. -/
abbrev Space (d : ℕ) := Fin d → ℝ

/-- A sample of the population's randomness: four sequences indexed by `ℕ`, of birth clocks (real
numbers), initial positions (points of `Space d`), diffusion seeds (elements of `S`) and degradation
clocks (real numbers). -/
abbrev Noise (d : ℕ) (S : Type*) :=
  (ℕ → ℝ) × (ℕ → Space d) × (ℕ → S) × (ℕ → ℝ)

/-- The law of the noise: birth clocks and degradation clocks are i.i.d. with the unit exponential
law, initial positions are i.i.d. with law `source`, and diffusion seeds are i.i.d. with law `Q`,
the four families being independent (a product of infinite product measures). -/
noncomputable def noiseLaw {d : ℕ} {S : Type*} [MeasurableSpace S]
    (source : Measure (Space d)) [IsProbabilityMeasure source]
    (Q : Measure S) [IsProbabilityMeasure Q] : Measure (Noise d S) := by
  letI : IsProbabilityMeasure (expMeasure 1) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  exact (Measure.infinitePi fun _ : ℕ => expMeasure 1).prod
    ((Measure.infinitePi fun _ : ℕ => source).prod
      ((Measure.infinitePi fun _ : ℕ => Q).prod
        (Measure.infinitePi fun _ : ℕ => expMeasure 1)))

/-- The age at time zero of particle `i`: the sum of its first `i + 1` birth clocks divided by the
birth rate, `(ω.1 0 + ⋯ + ω.1 i) / birthRate`. The particle's birth time is the negative of this
value. -/
noncomputable def age {d : ℕ} {S : Type*} (birthRate : ℝ≥0) (ω : Noise d S) (i : ℕ) : ℝ :=
  PoissonProcess.arrivalTime (fun k (_ : Unit) => ω.1 k / birthRate) (i + 1) ()

/-- The degradation lifetime of particle `i`: its degradation clock divided by the degradation rate,
`ω.2.2.2 i / μ` (as an extended nonnegative real), and `∞` when `μ = 0`. -/
noncomputable def lifetime {d : ℕ} {S : Type*} (μ : ℝ≥0)
    (ω : Noise d S) (i : ℕ) : ℝ≥0∞ :=
  if μ = 0 then ∞ else ENNReal.ofReal (ω.2.2.2 i / μ)

/-- The first exit time of `path` from `Ω`: the infimum of the times `t ≥ 0` with `path t ∉ Ω`, and
`∞` when there is none. Particle paths are indexed by the time since birth. -/
noncomputable def exitTime {d : ℕ} (Ω : Set (Space d))
    (path : ℝ≥0 → Space d) : ℝ≥0∞ :=
  hittingAfter (fun t (_ : Unit) => path t) Ωᶜ 0 ()

/-- The number, in `ℝ≥0∞`, of particles in `A` at time zero: particle `i` counts when its age is
below its lifetime and below the first exit time from `Ω` of its path
`t ↦ X (ω.2.1 i) t (ω.2.2.1 i)` (started at its initial position, driven by its seed), and that path
lies in `A` at time `age i`. The sum is `∞` on an infinite population. A particle whose path has
left `Ω` is not counted, even if the path re-enters. -/
noncomputable def snapshotCount {d : ℕ} {S : Type*} (Ω A : Set (Space d))
    (birthRate μ : ℝ≥0) (X : Space d → ℝ≥0 → S → Space d) (ω : Noise d S) : ℝ≥0∞ := by
  classical
  exact ∑' i : ℕ,
    if ENNReal.ofReal (age birthRate ω i) < lifetime μ ω i ∧
        ENNReal.ofReal (age birthRate ω i) <
          exitTime Ω (fun t => X (ω.2.1 i) t (ω.2.2.1 i)) ∧
        X (ω.2.1 i) (age birthRate ω i).toNNReal (ω.2.2.1 i) ∈ A
    then 1 else 0

/-- `X` solves `dX = α(X) dt + √2 dB` weakly from every starting point on `(S, Q)` with filtration
`F`: `α` is measurable and `X` is jointly measurable; the coordinates of `B` are independent
standard real Brownian motions under `Q`, `B` is adapted to `F`, and each increment `B t - B s` with
`s ≤ t` is independent of `F s`; each `X x` is progressively measurable; and for every `x`, almost
surely `t ↦ X x t` is continuous, `s ↦ α (X x s)` is integrable on every `[0, t]`, and
`X x t = x + ∫₀ᵗ α (X x s) ds + √2 B t`. -/
def IsDiffusion {d : ℕ} {S : Type*} [mS : MeasurableSpace S]
    (Q : Measure S) (F : Filtration ℝ≥0 mS) (α : Space d → Space d)
    (B : ℝ≥0 → S → Space d) (X : Space d → ℝ≥0 → S → Space d) : Prop :=
  Measurable α ∧
  Measurable (fun p : Space d × ℝ≥0 × S => X p.1 p.2.1 p.2.2) ∧
  (∀ j : Fin d, IsBrownianReal (fun t ω => B t ω j) Q) ∧
  iIndepFun (fun j : Fin d => fun ω t => B t ω j) Q ∧
  Adapted F B ∧
  (∀ s t : ℝ≥0, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) Q) ∧
  (∀ x, IsProgressive F (X x)) ∧
  ∀ x, ∀ᵐ ω ∂Q, Continuous (fun t => X x t ω) ∧
    ∀ t : ℝ≥0,
      IntervalIntegrable (fun s : ℝ => α (X x s.toNNReal ω)) volume 0 t ∧
      X x t ω = x + (∫ s in (0 : ℝ)..t, α (X x s.toNNReal ω)) +
        Real.sqrt 2 • B t ω

/-- Probabilistic boundary regularity: the diffusion started at a boundary point visits
the complement at arbitrarily small strictly positive times, almost surely. -/
def HasRegularBoundary {d : ℕ} {S : Type*} [MeasurableSpace S]
    (Ω : Set (Space d)) (Q : Measure S) (X : Space d → ℝ≥0 → S → Space d) : Prop :=
  ∀ x ∈ frontier Ω, ∀ᵐ ω ∂Q, ∀ ε : ℝ≥0, 0 < ε →
    ∃ t : ℝ≥0, 0 < t ∧ t < ε ∧ X x t ω ∉ Ω

/-- The initial-position law `source` is either Lebesgue measure on `Ω` with a density `f` that is
measurable, nonnegative on `Ω` and integrable on `Ω` with `∫_Ω f = 1`, or, in dimension one, the
point mass at some `z ∈ (0, L)` when `Ω = (0, L)` for some `L > 0` and the drift vanishes on `Ω`
(the source paper's one-dimensional model). -/
def IsSource {d : ℕ} (Ω : Set (Space d)) (α : Space d → Space d)
    (source : Measure (Space d)) : Prop :=
  (∃ f : Space d → ℝ, Measurable f ∧ (∀ x ∈ Ω, 0 ≤ f x) ∧
    IntegrableOn f Ω ∧ (∫ x in Ω, f x) = 1 ∧
    source = (volume.restrict Ω).withDensity (fun x => ENNReal.ofReal (f x))) ∨
  (∃ (hd : d = 1) (L z : ℝ),
    let j : Fin d := ⟨0, hd.symm ▸ Nat.zero_lt_one⟩
    0 < L ∧ z ∈ Ioo 0 L ∧ Ω = {x | x j ∈ Ioo 0 L} ∧
      (∀ x ∈ Ω, α x = 0) ∧ source = Measure.dirac (fun _ : Fin d => z))

/-- `u` is a nonnegative measurable function, integrable on `Ω` and zero on the boundary of `Ω`,
that solves `-div (α u) + Δu - μu = -birthRate · source` with zero boundary values in transposition
form: for every `C²` function `h` with compact support that vanishes on the boundary of `Ω`, the
function `u (∇h · α + Δh - μh)` is integrable on `Ω` and
`∫_Ω u (∇h · α + Δh - μh) = -birthRate ∫ h d(source)`, where `Δh = divergence (grad h)` is the
Laplacian. Testing against such `h` encodes the homogeneous Dirichlet condition without requiring
`u` or the source to be differentiable. For a source density `f` the right side is
`-birthRate ∫_Ω f h`; for a point mass at `z` it is `-birthRate · h z`. -/
def IsDirichletIntensity {d : ℕ} (Ω : Set (Space d)) (birthRate μ : ℝ≥0)
    (α : Space d → Space d) (source : Measure (Space d)) (u : Space d → ℝ) : Prop :=
  Measurable u ∧ (∀ x, 0 ≤ u x) ∧ IntegrableOn u Ω ∧
  (∀ x ∈ frontier Ω, u x = 0) ∧
  ∀ h : Space d → ℝ, ContDiff ℝ 2 h → HasCompactSupport h →
    (∀ x ∈ frontier Ω, h x = 0) →
    IntegrableOn (fun x => u x *
      (fderiv ℝ h x (α x) + divergence (grad h) x - μ * h x)) Ω ∧
    (∫ x in Ω, u x *
      (fderiv ℝ h x (α x) + divergence (grad h) x - μ * h x)) =
        -(birthRate : ℝ) * ∫ x, h x ∂source

/-- **Poisson snapshot theorem for birth–diffusion–death particles.** Exponential birth
gaps give stationary births of positive rate `birthRate` on the negative half-line. Initial
positions have the probability law `source`, independently of the independent SDE realizations and
rate-`μ` degradation clocks. Particles are permanently removed at their first exit.
In a positive-dimensional open domain with compact closure and diffusion-regular boundary,
the time-zero population is almost surely finite and its counts in every finite family of
disjoint Borel subsets `A` of `Ω` are independent Poisson variables with parameters
`∫ x in A, u x`.
The intensity solves `-div (α u) + Δ u - μ u = -birthRate source` with absorbing boundary
conditions, in the transposition sense `IsDirichletIntensity`. This weak formulation
avoids adding smoothness assumptions absent from the source. Counts are embedded in
`ℝ≥0∞`, so an infinite population cannot be represented as zero.

The density-source statement uses the first alternative of `IsSource`, with
`source = (volume.restrict Ω).withDensity (fun x => ENNReal.ofReal (f x))`, for a
measurable nonnegative density `f` of integral one. The second alternative covers only
the paper's one-dimensional Dirac-source specialization. In dimension one, for
`Ω = (0,L)` with `L > 0`, drift zero on `Ω`, and `source = δ_z` with `z ∈ (0,L)`, the same
`u` satisfies
`u x = birthRate / √μ * sinh (√μ * min x z) * sinh (√μ * (L - max x z)) / sinh (√μ * L)`
for `x ∈ Ω` when `μ > 0`; the general result includes `μ = 0`.

Sources: C. E. Miles, S. A. McKinley, F. Ding and R. B. Lehoucq,
"Inferring stochastic rates from heterogeneous snapshots of particle positions",
arXiv:2311.04880, Sections 2.2 (Theorem 2.1 and Remark 2.2), 3 (equations (9)–(10)),
and 4.1, https://doi.org/10.48550/arXiv.2311.04880.
Published in Bulletin of Mathematical Biology 86 (2024), 74,
https://doi.org/10.1007/s11538-024-01301-4. -/
theorem_wanted poisson_snapshot {d : ℕ} (hdim : 0 < d)
    {S : Type*} [mS : MeasurableSpace S] (Q : Measure S) [IsProbabilityMeasure Q]
    (F : Filtration ℝ≥0 mS) (Ω : Set (Space d)) (hopen : IsOpen Ω)
    (hcompact : IsCompact (closure Ω)) (birthRate μ : ℝ≥0) (hbirthRate : 0 < birthRate)
    (source : Measure (Space d)) [IsProbabilityMeasure source]
    (hsource : source Ωᶜ = 0) (α : Space d → Space d)
    (hsourceForm : IsSource Ω α source)
    (B : ℝ≥0 → S → Space d) (X : Space d → ℝ≥0 → S → Space d)
    (hdiffusion : IsDiffusion Q F α B X) (hregular : HasRegularBoundary Ω Q X) :
    (∀ᵐ ω ∂noiseLaw source Q, snapshotCount Ω Ω birthRate μ X ω < ∞) ∧
    ∃ u : Space d → ℝ, IsDirichletIntensity Ω birthRate μ α source u ∧
      (∀ (K : ℕ) (A : Fin K → Set (Space d)),
        (∀ k, MeasurableSet (A k) ∧ A k ⊆ Ω) →
        Pairwise (fun j k => Disjoint (A j) (A k)) →
        iIndepFun (fun k => snapshotCount Ω (A k) birthRate μ X) (noiseLaw source Q) ∧
        ∀ k, HasLaw (snapshotCount Ω (A k) birthRate μ X)
          (Measure.map (fun n : ℕ => (n : ℝ≥0∞))
            (poissonMeasure (Real.toNNReal (∫ x in A k, u x)))) (noiseLaw source Q)) ∧
      (∀ (hd : d = 1) (L z : ℝ), 0 < L → z ∈ Ioo 0 L → 0 < μ →
        let j : Fin d := ⟨0, hd.symm ▸ Nat.zero_lt_one⟩
        Ω = {x | x j ∈ Ioo 0 L} → (∀ x ∈ Ω, α x = 0) →
        source = Measure.dirac (fun _ : Fin d => z) →
        ∀ x ∈ Ω, u x = (birthRate : ℝ) / Real.sqrt μ *
          (Real.sinh (Real.sqrt μ * min (x j) z) *
            Real.sinh (Real.sqrt μ * (L - max (x j) z))) /
          Real.sinh (Real.sqrt μ * L))

end WantedExt.Biology.PoissonSnapshotWanted
