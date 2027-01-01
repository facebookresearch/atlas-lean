/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import MathlibExt.Probability.Process.PoissonProcess

/-!
# Fluctuation SPDE for the SIR model on a refining spatial grid

A stochastic SIR model on the grid of mesh `ε = 1 / ℓ` of the circle, with infection, recovery and
nearest-neighbour migration driven by independent Poisson clocks.
`tendstoInLaw_fluctuation` states its two central limit theorems: as the population parameter
`N → ∞` at fixed mesh, the fluctuations `√N (Z_{N,ε} - Z_ε)` around the lattice ODE converge in
law to a Gaussian diffusion; and as `ε → 0` along odd `ε⁻¹`, the normalized step fields of these
Gaussian limits converge in law to the solution of the linearized SPDE driven by independent
space-time white noises.

## References

* T. Gallouët, É. Pardoux and T. Yeo, "A SIR epidemic model on a refining spatial grid
  II-central limit theorem", Stoch. Partial Differ. Equ. Anal. Comput. (2024),
  https://doi.org/10.1007/s40072-024-00333-0; arXiv:2412.06480.
-/

@[expose] public section

namespace WantedExt.Biology.SIRRefiningGridFluctuationWanted

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-! ### The lattice model

Space is the circle `ℝ / ℤ`, written with `1`-periodic functions on `ℝ`. The grid of mesh
`ε = 1 / ℓ` has the sites `a / ℓ`, `a : ZMod ℓ`. The compartments are indexed by `Fin 3`:
`0` susceptible, `1` infected, `2` removed. -/

/-- A lattice state: the value of each compartment at each site. -/
abbrev State (ℓ : ℕ) := Fin 3 → ZMod ℓ → ℝ

/-- The events of the lattice model: an infection at a site, a recovery at a site, or a
migration of one compartment from a site to its right (`true`) or left (`false`) neighbour. -/
abbrev Event (ℓ : ℕ) := ZMod ℓ ⊕ ZMod ℓ ⊕ (Fin 3 × ZMod ℓ × Bool)

/-- The site `a / ℓ` of the grid of mesh `1 / ℓ`, as a point of `[0, 1)`. -/
noncomputable def site (ℓ : ℕ) (a : ZMod ℓ) : ℝ := (a.val : ℝ) / ℓ

/-- The cell `[a / ℓ - 1 / (2ℓ), a / ℓ + 1 / (2ℓ))` of the site `a`, taken modulo `1`. -/
def cell (ℓ : ℕ) (a : ZMod ℓ) : Set ℝ :=
  {x | ∃ m : ℤ, site ℓ a - 1 / (2 * ℓ) ≤ x - m ∧ x - m < site ℓ a + 1 / (2 * ℓ)}

/-- The cell average `ℓ ∫_{V_a} g` of a function `g` over the cell of the site `a`. -/
noncomputable def cellAverage (ℓ : ℕ) (g : ℝ → ℝ) (a : ZMod ℓ) : ℝ :=
  ℓ * ∫ x in (site ℓ a - 1 / (2 * ℓ))..(site ℓ a + 1 / (2 * ℓ)), g x

/-- The jump direction `h_e` of the event `e`: one unit leaves a compartment at a site and
enters the destination compartment or site. For `ℓ = 1` a migration returns to the same site, so
its net jump is zero. -/
def jump (ℓ : ℕ) : Event ℓ → Fin 3 → ZMod ℓ → ℝ
  | .inl a => fun J b =>
      (if J = 1 ∧ b = a then 1 else 0) - (if J = 0 ∧ b = a then 1 else 0)
  | .inr (.inl a) => fun J b =>
      (if J = 2 ∧ b = a then 1 else 0) - (if J = 1 ∧ b = a then 1 else 0)
  | .inr (.inr (K, a, right)) => fun J b =>
      (if J = K ∧ b = (if right then a + 1 else a - 1) then 1 else 0) -
        (if J = K ∧ b = a then 1 else 0)

/-- The rate `β_e(z)` of the event `e` at the state `z` (per unit of `N`): infection
`β(x_a) S I / (S + I + R)` (zero when the site is empty, as `x / 0 = 0`), recovery
`α(x_a) I`, and migration `μ_J ℓ² J` towards each neighbour. -/
noncomputable def rate (ℓ : ℕ) (μ : Fin 3 → ℝ) (β α : ℝ → ℝ) : Event ℓ → State ℓ → ℝ
  | .inl a, z => β (site ℓ a) * z 0 a * z 1 a / (z 0 a + z 1 a + z 2 a)
  | .inr (.inl a), z => α (site ℓ a) * z 1 a
  | .inr (.inr (J, a, _)), z => μ J * (ℓ : ℝ) ^ 2 * z J a

/-- The drift `b_ε(z) = ∑_e β_e(z) h_e` of the lattice model: the discrete Laplacian
`μ_J Δ_ε` plus the SIR reaction terms at each site. -/
noncomputable def drift (ℓ : ℕ) [NeZero ℓ] (μ : Fin 3 → ℝ) (β α : ℝ → ℝ) (z : State ℓ) :
    State ℓ :=
  ∑ e, rate ℓ μ β α e z • jump ℓ e

/-- `Z` solves the lattice ODE `Ż = b_ε(Z)` on `[0, ∞)` with initial value `z₀`. -/
def IsLatticeSolution (ℓ : ℕ) [NeZero ℓ] (μ : Fin 3 → ℝ) (β α : ℝ → ℝ) (z₀ : State ℓ)
    (Z : ℝ → State ℓ) : Prop :=
  ContinuousOn Z (Set.Ici 0) ∧
    ∀ t, 0 ≤ t → Z t = z₀ + ∫ r in (0)..t, drift ℓ μ β α (Z r)

/-- The random time-change equations of the stochastic model with parameter `N`: the
integer counts `X` move by `h_e` at the jumps of the unit Poisson clock `Y e` run at the
accumulated rate `N ∫₀ᵗ β_e(X(r) / N) dr`. -/
def CountDynamics {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ℓ : ℕ) [NeZero ℓ]
    (μ : Fin 3 → ℝ) (β α : ℝ → ℝ) (N : ℕ) (Y : Event ℓ → ℝ≥0 → Ω → ℕ)
    (X : ℝ → Ω → Fin 3 → ZMod ℓ → ℕ) : Prop :=
  ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → ∀ J a,
    (X t ω J a : ℝ) = X 0 ω J a + ∑ e, jump ℓ e J a *
      (Y e (Real.toNNReal (N * ∫ r in (0)..t,
        rate ℓ μ β α e (fun K b => (X r ω K b : ℝ) / N))) ω : ℝ)

/-- `Ψ` is a Gaussian limit at mesh `1 / ℓ` around the lattice solution `Z`: its values are
measurable, and almost surely its paths are continuous and
`Ψ(t) = ∫₀ᵗ ∇b_ε(Z(r)) Ψ(r) dr + M(t)` for `t ≥ 0`, where `M` is a centered Gaussian process
(all its finite families of coordinates are jointly Gaussian) with covariance
`Cov(M(s), M(t)) = ∫₀^{min s t} ∑_e h_e h_eᵀ β_e(Z(r)) dr` for `s, t ≥ 0`. -/
def IsGaussianLimit (ℓ : ℕ) [NeZero ℓ] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (μ : Fin 3 → ℝ) (β α : ℝ → ℝ) (Z : ℝ → State ℓ) (Ψ : ℝ → Ω → State ℓ) : Prop :=
  (∀ t, Measurable (Ψ t)) ∧
  ∃ M : ℝ → Ω → State ℓ,
    IsGaussianProcess (fun p : ℝ × Fin 3 × ZMod ℓ => fun ω => M p.1 ω p.2.1 p.2.2) P ∧
    (∀ t J a, ∫ ω, M t ω J a ∂P = 0) ∧
    (∀ s t, 0 ≤ s → 0 ≤ t → ∀ J a K b,
      cov[fun ω => M s ω J a, fun ω => M t ω K b; P] =
        ∫ r in (0)..(min s t), ∑ e, jump ℓ e J a * jump ℓ e K b * rate ℓ μ β α e (Z r)) ∧
    ∀ᵐ ω ∂P, Continuous (fun t => Ψ t ω) ∧
      ∀ t, 0 ≤ t → Ψ t ω = (∫ r in (0)..t, fderiv ℝ (drift ℓ μ β α) (Z r) (Ψ r ω)) + M t ω

/-! ### Convergence in law and tightness for path-valued random elements -/

/-- Convergence in law of random paths `Xₙ → X` in a set `S` of paths with an extended
distance `d`: `Xₙ` and `X` lie in `S` almost surely, and `E F(Xₙ) → E F(X)` for every bounded
functional `F` on paths that is measurable for the product σ-algebra and uniformly continuous
for `d` on `S`. -/
def TendstoInLaw {E Ω Ω' : Type*} [MeasurableSpace E] [MeasurableSpace Ω] [MeasurableSpace Ω']
    (S : Set (ℝ → E)) (d : (ℝ → E) → (ℝ → E) → ℝ≥0∞) (P : Measure Ω) (X : ℕ → Ω → ℝ → E)
    (P' : Measure Ω') (X' : Ω' → ℝ → E) : Prop :=
  (∀ n, ∀ᵐ ω ∂P, X n ω ∈ S) ∧ (∀ᵐ ω ∂P', X' ω ∈ S) ∧
  ∀ F : (ℝ → E) → ℝ, Measurable F → (∃ C, ∀ f, |F f| ≤ C) →
    (∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ f ∈ S, ∀ g ∈ S, d f g ≤ ENNReal.ofReal δ → |F f - F g| ≤ η) →
    Tendsto (fun n => ∫ ω, F (X n ω) ∂P) atTop (𝓝 (∫ ω, F (X' ω) ∂P'))

/-- Tightness of random paths `Xₙ` in a set `S` with an extended distance `d`: for every
`η > 0` some subset of `S` that is sequentially compact for `d` carries each `Xₙ` up to (outer)
probability `η`. -/
def IsTight {E Ω : Type*} [MeasurableSpace Ω] (S : Set (ℝ → E))
    (d : (ℝ → E) → (ℝ → E) → ℝ≥0∞) (P : Measure Ω) (X : ℕ → Ω → ℝ → E) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ K ⊆ S,
    (∀ u : ℕ → ℝ → E, (∀ n, u n ∈ K) → ∃ f ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => d (u (φ n)) f) atTop (𝓝 0)) ∧
    ∀ n, P {ω | X n ω ∉ K} ≤ ENNReal.ofReal η

/-- The uniform distance on `[0, T]` between paths in a pseudo-metric space. -/
noncomputable def uniformDist {E : Type*} [PseudoEMetricSpace E] (T : ℝ) (f g : ℝ → E) :
    ℝ≥0∞ :=
  ⨆ t ∈ Set.Icc 0 T, edist (f t) (g t)

/-! ### Negative Sobolev spaces on the circle

A distribution on the circle is recorded by its Fourier coefficients `c : ℤ → ℂ`, and a
triple of them by `Fin 3 → ℤ → ℂ`. For a function `u` the coefficients are
`∫₀¹ u(x) e^{-2πikx} dx`. The `H^s` norm is `(∑_k (1 + 4π²k²)^s |c_k|²)^{1/2}`; for real
distributions the square of this norm is `∑_m (⟨f, φ_m⟩² + ⟨f, ψ_m⟩²) (1 + λ_m)^s` as in the
source, with `λ_m = π² m²` over even `m` and the cosine and sine basis `φ_m, ψ_m`. -/

/-- The Fourier coefficient `∫₀¹ u(x) e^{-2πikx} dx` of a `1`-periodic function `u`, integrable on
`[0, 1]`: Mathlib's `fourierCoeffOn` on that interval (`fourierCoeffOn_eq_integral` gives the
formula). -/
noncomputable abbrev fourierCoeff01 (u : ℝ → ℝ) (k : ℤ) : ℂ :=
  fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) (fun x => (u x : ℂ)) k

/-- The pairing `⟨u, φ⟩ = ∑_k c_k conj(φ̂_k)` of a distribution with Fourier coefficients `c`
with a test function `φ`. For a real `1`-periodic `u`, integrable on `[0, 1]` and with coefficients
`c`, and a smooth `1`-periodic `φ`, it is `∫₀¹ u φ`. -/
noncomputable def pairing (c : ℤ → ℂ) (φ : ℝ → ℝ) : ℂ :=
  ∑' k : ℤ, c k * (starRingEnd ℂ) (fourierCoeff01 φ k)

/-- The squared `H^s` norm `∑_k (1 + 4π²k²)^s |c_k|²`, possibly infinite. -/
noncomputable def sobolevNormSq (s : ℝ) (c : ℤ → ℂ) : ℝ≥0∞ :=
  ∑' k : ℤ, ENNReal.ofReal ((1 + 4 * Real.pi ^ 2 * (k : ℝ) ^ 2) ^ s * ‖c k‖ ^ 2)

/-- The `(H^s)³` distance `(∑_J ‖u_J - v_J‖²_{H^s})^{1/2}`. -/
noncomputable def sobolevDist (s : ℝ) (u v : Fin 3 → ℤ → ℂ) : ℝ≥0∞ :=
  (∑ J, sobolevNormSq s (u J - v J)) ^ (1 / 2 : ℝ)

/-- The distance of `C([0, T]; (H^{-γ})³)`: the supremum over `t ∈ [0, T]` of the
`(H^{-γ})³` distance. -/
noncomputable def supSobolevDist (γ T : ℝ) (y y' : ℝ → Fin 3 → ℤ → ℂ) : ℝ≥0∞ :=
  ⨆ t ∈ Set.Icc 0 T, sobolevDist (-γ) (y t) (y' t)

/-- The distance of `L²(0, T; (H^{-1})³)`. -/
noncomputable def l2SobolevDist (T : ℝ) (y y' : ℝ → Fin 3 → ℤ → ℂ) : ℝ≥0∞ :=
  (∫⁻ t in Set.Icc 0 T, sobolevDist (-1) (y t) (y' t) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)

/-- Paths in `C([0, T]; (H^{-γ})³)`: finite `(H^{-γ})³` norm at each `t ∈ [0, T]` and
continuity on `[0, T]` for that norm. -/
def ContinuousSobolevPaths (γ T : ℝ) : Set (ℝ → Fin 3 → ℤ → ℂ) :=
  {y | ∀ t ∈ Set.Icc 0 T, sobolevDist (-γ) (y t) 0 < ⊤ ∧
    Tendsto (fun t' => sobolevDist (-γ) (y t') (y t)) (𝓝[Set.Icc 0 T] t) (𝓝 0)}

/-- Paths in `C([0, T]; (H^{-γ})³) ∩ L²(0, T; (H^{-1})³)`. -/
def SobolevPathSpace (γ T : ℝ) : Set (ℝ → Fin 3 → ℤ → ℂ) :=
  ContinuousSobolevPaths γ T ∩ {y | l2SobolevDist T y 0 < ⊤}

/-! ### The continuum limit and its fluctuation SPDE -/

/-- The SIR reaction at the point `x`: `(-β s i / a, β s i / a - α i, α i)` with
`a = s + i + r`. -/
noncomputable def reaction (β α : ℝ → ℝ) (x : ℝ) (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-(β x * z 0 * z 1 / (z 0 + z 1 + z 2)),
    β x * z 0 * z 1 / (z 0 + z 1 + z 2) - α x * z 1, α x * z 1]

/-- `X(t, x) = (s, i, r)(t, x)` is a classical, nonnegative, `1`-periodic solution of the
reaction-diffusion system `∂ₜ X_J = μ_J ∂ₓ² X_J + reaction_J(x, X)` for `t > 0`: continuous on
`[0, ∞) × ℝ` with initial value `(s₀, i₀, r₀)`, twice differentiable in `x` and differentiable
in `t` for `t > 0`, with `∂ₜ X` and `∂ₓ² X` continuous on `(0, ∞) × ℝ`. -/
def IsReactionDiffusionSolution (μ : Fin 3 → ℝ) (β α : ℝ → ℝ) (s₀ i₀ r₀ : ℝ → ℝ)
    (X : ℝ → ℝ → Fin 3 → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × ℝ => X p.1 p.2) (Set.Ici 0 ×ˢ Set.univ) ∧
  (∀ t, 0 ≤ t → ∀ x J, 0 ≤ X t x J ∧ X t (x + 1) J = X t x J) ∧
  (∀ x, X 0 x = ![s₀ x, i₀ x, r₀ x]) ∧
  (∀ J, ContinuousOn (fun p : ℝ × ℝ => deriv (fun τ => X τ p.2 J) p.1)
      (Set.Ioi 0 ×ˢ Set.univ) ∧
    ContinuousOn (fun p : ℝ × ℝ => deriv (deriv (fun y => X p.1 y J)) p.2)
      (Set.Ioi 0 ×ˢ Set.univ)) ∧
  ∀ t, 0 < t → ∀ x J, ContDiff ℝ 2 (fun y => X t y J) ∧
    HasDerivAt (fun τ => X τ x J)
      (μ J * deriv (deriv (fun y => X t y J)) x + reaction β α x (X t x) J) t

/-- The measure on `[0, ∞) × [0, 1)` (time and space) of the space-time white noises. -/
noncomputable def noiseMeasure : Measure (ℝ × ℝ) :=
  (volume : Measure (ℝ × ℝ)).restrict (Set.Ici 0 ×ˢ Set.Ico 0 1)

/-- `W` is a family of five independent standard space-time white noises: `W j h` is the
integral of `h` against the `j`-th noise, a centered Gaussian family indexed by square
integrable `h` with `Cov(W j h, W j' h') = [j = j'] ∫ h h'`. -/
def IsWhiteNoise {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Fin 5 → (ℝ × ℝ → ℝ) → Ω → ℝ) : Prop :=
  IsGaussianProcess
      (fun p : Fin 5 × {h : ℝ × ℝ → ℝ // MemLp h 2 noiseMeasure} => W p.1 p.2.1) P ∧
    (∀ j h, MemLp h 2 noiseMeasure → ∫ ω, W j h ω ∂P = 0) ∧
    ∀ j j' h h', MemLp h 2 noiseMeasure → MemLp h' 2 noiseMeasure →
      cov[W j h, W j' h'; P] = if j = j' then ∫ z, h z * h' z ∂noiseMeasure else 0

/-- The space-time integral `∫₀ᵗ ∫ g(x) σ(r, x) Ẇ_j(dr, dx)`. -/
noncomputable def noiseIntegral {Ω : Type*} (W : Fin 5 → (ℝ × ℝ → ℝ) → Ω → ℝ) (j : Fin 5)
    (t : ℝ) (g : ℝ → ℝ) (σ : ℝ → ℝ → ℝ) (ω : Ω) : ℝ :=
  W j (fun z => if z.1 ≤ t then g z.2 * σ z.1 z.2 else 0) ω

/-- The Gaussian martingales `⟨𝓜^J(t), φ⟩` of the limit:
`⟨𝓜^S(t), φ⟩ = -∫∫ φ √(β s i / a) Ẇ₁ - √(2μ_S) ∫∫ φ' √s Ẇ₂`,
`⟨𝓜^I(t), φ⟩ = ∫∫ φ √(β s i / a) Ẇ₁ + ∫∫ φ √(α i) Ẇ₃ - √(2μ_I) ∫∫ φ' √i Ẇ₄` and
`⟨𝓜^R(t), φ⟩ = -∫∫ φ √(α i) Ẇ₃ - √(2μ_R) ∫∫ φ' √r Ẇ₅`. -/
noncomputable def noiseTerm {Ω : Type*} (μ : Fin 3 → ℝ) (β α : ℝ → ℝ) (X : ℝ → ℝ → Fin 3 → ℝ)
    (W : Fin 5 → (ℝ × ℝ → ℝ) → Ω → ℝ) (J : Fin 3) (t : ℝ) (φ : ℝ → ℝ) (ω : Ω) : ℝ :=
  let inf : ℝ → ℝ → ℝ := fun r x =>
    Real.sqrt (β x * X r x 0 * X r x 1 / (X r x 0 + X r x 1 + X r x 2))
  let rec_ : ℝ → ℝ → ℝ := fun r x => Real.sqrt (α x * X r x 1)
  let mig : Fin 3 → ℝ → ℝ → ℝ := fun K r x => Real.sqrt (X r x K)
  ![-noiseIntegral W 0 t φ inf ω -
      Real.sqrt (2 * μ 0) * noiseIntegral W 1 t (deriv φ) (mig 0) ω,
    noiseIntegral W 0 t φ inf ω + noiseIntegral W 2 t φ rec_ ω -
      Real.sqrt (2 * μ 1) * noiseIntegral W 3 t (deriv φ) (mig 1) ω,
    -noiseIntegral W 2 t φ rec_ ω -
      Real.sqrt (2 * μ 2) * noiseIntegral W 4 t (deriv φ) (mig 2) ω] J

/-- `Y`, given by the Fourier coefficients of its three components, solves on `[0, T]` the
linearization around `X = (s, i, r)` of the reaction-diffusion system, driven by the
Gaussian martingales `noiseTerm` of independent white noises `W`: its paths lie in
`C([0, T]; (H^{-γ})³) ∩ L²(0, T; (H^{-1})³)` almost surely and for every smooth `1`-periodic
test function `φ`, every `t ∈ [0, T]` and every component `J`, almost surely
`⟨Y_J(t), φ⟩ = ∫₀ᵗ (μ_J ⟨Y_J(r), φ''⟩ + ∑_K ⟨Y_K(r), ∂_K reaction_J(x, X(r, x)) φ⟩) dr
+ ⟨𝓜^J(t), φ⟩`. -/
def IsFluctuationSolution (μ : Fin 3 → ℝ) (β α : ℝ → ℝ) (X : ℝ → ℝ → Fin 3 → ℝ) (γ T : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : Fin 5 → (ℝ × ℝ → ℝ) → Ω → ℝ)
    (Y : Ω → ℝ → Fin 3 → ℤ → ℂ) : Prop :=
  IsWhiteNoise P W ∧ (∀ t J k, Measurable fun ω => Y ω t J k) ∧
  (∀ᵐ ω ∂P, Y ω ∈ SobolevPathSpace γ T) ∧
  ∀ φ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → Function.Periodic φ 1 →
    ∀ t ∈ Set.Icc 0 T, ∀ J,
    ∀ᵐ ω ∂P, pairing (Y ω t J) φ =
      (∫ r in (0)..t, (μ J * pairing (Y ω r J) (deriv (deriv φ)) +
        ∑ K, pairing (Y ω r K)
          (fun x => fderiv ℝ (reaction β α x) (X r x) (Pi.single K 1) J * φ x))) +
      noiseTerm μ β α X W J t φ ω

/-- The Fourier coefficients of the normalized step field `ε^{-1/2} ∑_a ψ_J(a) 𝟙_{V_a}` of a
lattice state `ψ`, with `ε = 1 / ℓ`. -/
noncomputable def stepField (ℓ : ℕ) [NeZero ℓ] (ψ : State ℓ) : Fin 3 → ℤ → ℂ :=
  fun J => fourierCoeff01
    (fun x => Real.sqrt ℓ * ∑ a, Set.indicator (cell ℓ a) (fun _ => ψ J a) x)

/-- **Fluctuation SPDE for the SIR model on a refining spatial grid.**

1. (Central limit theorem at fixed mesh `ε = 1 / ℓ`, any `ℓ ≥ 1`.) Let the integer counts
   `X N` solve the random time-change equations with independent unit Poisson clocks (with
   right-continuous paths), from deterministic initial counts `x₀ N` with
   `√N (x₀ N / N - z₀) → 0`, where `z₀` is nonnegative with positive total at each site, and
   let `Z` solve the lattice ODE from `z₀`. Then `√N (X N / N - Z)` converges in law, locally
   uniformly in time, to the Gaussian limit `Ψ` of `IsGaussianLimit`, which exists.
2. (Functional central limit theorem as `ε → 0` along `ε⁻¹ = 2n + 1` odd.) Assume
   `s₀, i₀, r₀ ∈ C¹` nonnegative and `1`-periodic with `∫₀¹ (s₀ + i₀ + r₀) = 1` and
   `s₀ ≥ c > 0`, `α ∈ C¹`, `β ∈ C²`; let `X = (s, i, r)` be the solution of the
   reaction-diffusion system from `(s₀, i₀, r₀)`, `Zₙ` the lattice solution from the cell
   averages, and `Ψₙ` a Gaussian limit around `Zₙ`. Then the step fields
   `ε^{-1/2} ∑_a Ψₙ(t, a) 𝟙_{V_a}` are tight in `C([0, T]; (H^{-γ})³)` for every `γ > 3/2`, and
   for `3/2 < γ < 2` they converge in law in `C([0, T]; (H^{-γ})³) ∩ L²(0, T; (H^{-1})³)` to
   the solution `Y` of the linearized SPDE driven by independent white noises, which exists.

The rates `β, α` are continuous, `1`-periodic and nonnegative and the diffusion coefficients
`μ_J` are positive. Each migration has its own clock towards each neighbour, so for `ℓ = 1, 2`
the model still has the drift `μ_J Δ_ε`. The fluctuation limit is linearized in all three
variables: the partial derivatives of the infection term `β s i / a` in `s`, `i` and `r` are
`β i (i + r) / a²`, `β s (s + r) / a²` and `-β s i / a²`. The source's systems (21), (24) and (41),
and those in the proof of Theorem 3.2, omit the term with `-β s i / a²`, which the full Jacobian
`∇b_ε` of Theorem 2.1 contains; (21), (24) and (41) attach `β i (i + r) / a²` to `V` and
`β s (s + r) / a²` to `U`, the reverse of the pairing above, and (41) prints the reaction terms
with signs opposite to those of (21). This statement uses the full linearization; the source does
not prove the limit for that system. Test functions are smooth, and the limit `Y` and the Gaussian
limits are quantified over all probability spaces carrying them. Measurability of the counts is
assumed.

Source: T. Gallouët, É. Pardoux and T. Yeo, "A SIR epidemic model on a refining spatial grid
II-central limit theorem", Stoch. Partial Differ. Equ. Anal. Comput. (2024),
https://doi.org/10.1007/s40072-024-00333-0; numbering as in arXiv:2412.06480: Section 1,
Theorems 1.1-1.3 (recalled from N'zi, Pardoux and Yeo), Assumptions 1.1, 1.2 and 2.1,
Theorem 2.1, Proposition 3.1 and Theorems 3.1 and 3.2. -/
theorem_wanted tendstoInLaw_fluctuation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (μ : Fin 3 → ℝ) (hμ : ∀ J, 0 < μ J) (β α : ℝ → ℝ)
    (hβ : Continuous β) (hα : Continuous α) (hβper : Function.Periodic β 1)
    (hαper : Function.Periodic α 1) (hβnn : ∀ x, 0 ≤ β x) (hαnn : ∀ x, 0 ≤ α x) :
    (∀ (ℓ : ℕ) [NeZero ℓ] (z₀ : State ℓ) (Z : ℝ → State ℓ) (x₀ : ℕ → Fin 3 → ZMod ℓ → ℕ)
        (X : ℕ → ℝ → Ω → Fin 3 → ZMod ℓ → ℕ) (Y : ℕ → Event ℓ → ℝ≥0 → Ω → ℕ),
      (∀ J a, 0 ≤ z₀ J a) → (∀ a, 0 < z₀ 0 a + z₀ 1 a + z₀ 2 a) →
      IsLatticeSolution ℓ μ β α z₀ Z →
      Tendsto (fun N : ℕ => Real.sqrt N • ((fun J a => (x₀ N J a : ℝ) / N) - z₀)) atTop
        (𝓝 0) →
      (∀ N e, IsPoissonProcess (Y N e) 1 P) →
      (∀ N e, ∀ᵐ ω ∂P, ∀ t, ContinuousWithinAt (fun s => (Y N e s ω : ℝ)) (Set.Ici t) t) →
      (∀ N, iIndepFun (fun e ω => fun t => Y N e t ω) P) →
      (∀ N t, Measurable (X N t)) → (∀ N, ∀ᵐ ω ∂P, X N 0 ω = x₀ N) →
      (∀ N, CountDynamics P ℓ μ β α N (Y N) (X N)) →
      (∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (Ψ : ℝ → Ω' → State ℓ),
        IsProbabilityMeasure P' ∧ IsGaussianLimit ℓ P' μ β α Z Ψ) ∧
      ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') (Ψ : ℝ → Ω' → State ℓ),
        IsProbabilityMeasure P' → IsGaussianLimit ℓ P' μ β α Z Ψ → ∀ T, 0 < T →
        TendstoInLaw Set.univ (uniformDist T) P
          (fun N ω t => Real.sqrt N • ((fun J a => (X N t ω J a : ℝ) / N) - Z t))
          P' (fun ω t => Ψ t ω)) ∧
    (∀ (s₀ i₀ r₀ : ℝ → ℝ) (c : ℝ) (Xc : ℝ → ℝ → Fin 3 → ℝ)
        (Z : (n : ℕ) → ℝ → State (2 * n + 1)) (Ψ : (n : ℕ) → ℝ → Ω → State (2 * n + 1)),
      ContDiff ℝ 2 β → ContDiff ℝ 1 α →
      ContDiff ℝ 1 s₀ → ContDiff ℝ 1 i₀ → ContDiff ℝ 1 r₀ →
      Function.Periodic s₀ 1 → Function.Periodic i₀ 1 → Function.Periodic r₀ 1 →
      (∀ x, 0 ≤ i₀ x ∧ 0 ≤ r₀ x) → 0 < c → (∀ x, c ≤ s₀ x) →
      (∫ x in (0 : ℝ)..1, (s₀ x + i₀ x + r₀ x)) = 1 →
      IsReactionDiffusionSolution μ β α s₀ i₀ r₀ Xc →
      (∀ n, IsLatticeSolution (2 * n + 1) μ β α
        ![cellAverage (2 * n + 1) s₀, cellAverage (2 * n + 1) i₀,
          cellAverage (2 * n + 1) r₀] (Z n)) →
      (∀ n, IsGaussianLimit (2 * n + 1) P μ β α (Z n) (Ψ n)) →
      (∀ γ T : ℝ, 3 / 2 < γ → 0 < T →
        IsTight (ContinuousSobolevPaths γ T) (supSobolevDist γ T) P
          (fun n ω t => stepField (2 * n + 1) (Ψ n t ω))) ∧
      ∀ γ T : ℝ, 3 / 2 < γ → γ < 2 → 0 < T →
        (∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω')
            (W : Fin 5 → (ℝ × ℝ → ℝ) → Ω' → ℝ) (Y : Ω' → ℝ → Fin 3 → ℤ → ℂ),
          IsProbabilityMeasure P' ∧ IsFluctuationSolution μ β α Xc γ T P' W Y) ∧
        ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω')
          (W : Fin 5 → (ℝ × ℝ → ℝ) → Ω' → ℝ) (Y : Ω' → ℝ → Fin 3 → ℤ → ℂ),
          IsProbabilityMeasure P' → IsFluctuationSolution μ β α Xc γ T P' W Y →
          TendstoInLaw (SobolevPathSpace γ T)
            (fun y y' => supSobolevDist γ T y y' + l2SobolevDist T y y') P
            (fun n ω t => stepField (2 * n + 1) (Ψ n t ω)) P' Y)

end WantedExt.Biology.SIRRefiningGridFluctuationWanted
