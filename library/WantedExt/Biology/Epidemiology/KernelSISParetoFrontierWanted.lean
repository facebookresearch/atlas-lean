/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Pareto frontier of vaccination strategies in the kernel SIS model

Let `(Ω, ℱ, μ)` be a probability space of individual features, `γ > 0` a bounded measurable
recovery rate and `k ≥ 0` a measurable transmission kernel such that
`sup_x (∫ (k x y / γ y) ^ q μ(dy)) ^ (1 / q) < ∞` for some `q > 1` (`IsSISModel`). A vaccination
strategy is `η ∈ Δ = {η ∈ L^∞(μ) : 0 ≤ η ≤ 1}` (`Strategy`), where `η x` is the fraction of
feature-`x` individuals left unvaccinated, with the weak-* topology of `L^∞ = (L^1)*`. The infection
probability `u_t(x)` of unvaccinated feature-`x` individuals follows
`∂_t u_t = (1 - u_t) T_{kη}(u_t) - γ u_t` with `T_{kη}(g)(x) = ∫ k(x, y) η(y) g(y) μ(dy)`; its
equilibria are the zeros of the right-hand side (`IsEquilibrium`).

The two losses are the effective reproduction number `R_e(η) = ρ(T_{kη/γ})`, the spectral radius
of the effective next-generation operator acting on `L^∞` (`effectiveReproductionNumber`), and the
endemic size `𝔍(η) = ∫ g_η η dμ`, with `g_η` the maximal equilibrium (`endemicSize`). The uniform
cost is `C(η) = ∫ (1 - η) dμ` (`uniformCost`). A strategy is Pareto optimal
(`IsParetoOptimal`) if no other strategy has cost and loss both no higher with one strictly lower,
and anti-Pareto optimal (`IsAntiParetoOptimal`) if no other strategy has cost and loss both at
least as large with one strictly larger. The optimal loss, optimal cost and worst cost are
`L_⋆(c) = inf {L η | C η ≤ c}` (`optimalLoss`), `C_⋆(ℓ) = inf {C η | L η ≤ ℓ}` (`optimalCost`) and
`C^⋆(ℓ) = sup {C η | L η ≥ ℓ}` (`worstCost`).

Statements formalized here:

* the loss properties of Proposition 4.1 and Proposition 4.4 (i), (ii) of the source: `R_e` and
  `𝔍` are well defined, non-decreasing, sub-homogeneous and weak-* continuous on `Δ`, take the
  stated values at `1` and `0`, `𝔍 η > 0` iff `R_e η > 1`, and every local minimum is global,
  together with the compactness of `Δ`;
* the Pareto frontier theorem (Theorem 1.1 of the source), with the consequences for loss and cost
  minimizers (Propositions 2.6 and 2.7) and for critical Pareto optima (Remark 1.2);
* the worst strategies for monatomic and irreducible kernels (Proposition 4.6).

Conventions. A strategy is an element of `L^∞(μ)`, that is, a class of functions agreeing
`μ`-almost everywhere, so each loss is automatically well defined on `Δ`; "well defined" is
therefore formalized as the existence of the operator `T_{kη/γ}` on `L^∞(μ)` (a bounded
operator, whose spectral radius `ρ(T) = lim ‖Tⁿ‖^{1/n}` is Mathlib's `gelfandRadius`) and of the
maximal equilibrium `g_η`. "Decreasing" means strictly decreasing. Under the standing requirement
of the theorem (`R₀ > 0` for `R_e` and `R₀ > 1` for `𝔍`), the irreducible case of the worst
strategies likewise assumes `R₀ > 0`, resp. `R₀ > 1`: the kernel `k = 0` on a space where `Ω` is
an atom of `μ` (for example a one-point space) is irreducible with `C^⋆(ℓ_max) = c_max`.

Sources: Jean-François Delmas, Dylan Dronnier and Pierre-André Zitt, "Optimal vaccination
strategies for an heterogeneous SIS model", arXiv:2503.15960 (2025), Theorem 1.1, Section 2
(Propositions 2.4–2.8), Section 4 (Sections 4.1–4.6, Propositions 4.1, 4.4 and 4.6) and
Remark 1.2, <https://doi.org/10.48550/arXiv.2503.15960>. Published version: SIAM Journal on
Control and Optimization 64 (2026) 3080–3106, <https://doi.org/10.1137/25m1753942>; locators above
refer to the arXiv version.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Connected.Basic

@[expose] public section

namespace WantedExt.Biology.Epidemiology.KernelSISParetoFrontierWanted

open MeasureTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **The kernel SIS model** (Delmas, Dronnier and Zitt, Assumption 6). On the measure space
`(Ω, μ)`, the recovery rate `γ` is positive, bounded and measurable, the transmission kernel `k`
is non-negative and jointly measurable, and
`sup_x (∫ (k x y / γ y) ^ q μ(dy)) ^ (1 / q) < ∞` for some `q > 1`, the integral being read in
`[0, ∞]`. The probability measure `μ` is assumed separately by each statement. -/
structure IsSISModel (μ : Measure Ω) (γ : Ω → ℝ) (k : Ω → Ω → ℝ) : Prop where
  measurable_gamma : Measurable γ
  bddAbove_gamma : ∃ M : ℝ, ∀ x, γ x ≤ M
  gamma_pos : ∀ x, 0 < γ x
  measurable_kernel : Measurable (Function.uncurry k)
  kernel_nonneg : ∀ x y, 0 ≤ k x y
  kernel_norm_lt_top : ∃ q : ℝ, 1 < q ∧
    (⨆ x, (∫⁻ y, ENNReal.ofReal (k x y / γ y) ^ q ∂μ) ^ (1 / q)) < ⊤

/-- **Vaccination strategies** `Δ = {η ∈ L^∞(μ) : 0 ≤ η ≤ 1}`: the class `toLp` in `L^∞(μ)`
takes values in `[0, 1]` almost everywhere, and `toLp x` is the fraction of feature-`x`
individuals left unvaccinated. -/
structure Strategy (μ : Measure Ω) where
  /-- The strategy as an element of `L^∞(μ)`. -/
  toLp : Lp ℝ ∞ μ
  mem_Icc : ∀ᵐ x ∂μ, toLp x ∈ Set.Icc (0 : ℝ) 1

/-- **The weak-* topology on `Δ`**: the weakest topology on `Δ` for which every linear form
`η ↦ ∫ η f dμ`, `f ∈ L^1(μ)`, is continuous. For a probability measure `μ` one has
`L^∞(μ) = (L^1(μ))*`, and this is its weak-* topology restricted to `Δ`; for an arbitrary measure
that duality can fail. -/
noncomputable instance (μ : Measure Ω) : TopologicalSpace (Strategy μ) :=
  TopologicalSpace.induced
    (fun (η : Strategy μ) (f : Lp ℝ 1 μ) => ∫ x, η.toLp x * f x ∂μ) inferInstance

/-- **The strategy `1`**: vaccinating no one. `η` is the constant-one class, with `η.toLp x = 1` for
`μ`-almost every `x`. -/
noncomputable def Strategy.one (μ : Measure Ω) [IsProbabilityMeasure μ] : Strategy μ where
  toLp := Lp.const ∞ μ (1 : ℝ)
  mem_Icc := by
    filter_upwards [Lp.coeFn_const ∞ μ (1 : ℝ)] with x hx
    simp

/-- **Integral operator on `L^∞`.** `IsIntegralOperator μ κ K` says that the bounded linear operator
`K` of `L^∞(μ)` is the integral operator with kernel `κ`:
`(K g)(x) = ∫ κ(x, y) g(y) μ(dy)` for `μ`-almost every `x`, for every `g ∈ L^∞(μ)`. -/
def IsIntegralOperator (μ : Measure Ω) (κ : Ω → Ω → ℝ)
    (K : Lp ℝ ∞ μ →L[ℝ] Lp ℝ ∞ μ) : Prop :=
  ∀ g : Lp ℝ ∞ μ, K g =ᵐ[μ] fun x => ∫ y, κ x y * g y ∂μ

/-- **Spectral radius of an integral operator on `L^∞`.** The spectral radius
`ρ(T_κ) = lim ‖T_κⁿ‖^{1/n}` (Mathlib's `gelfandRadius`) of the bounded integral operator `T_κ`
with kernel `κ` on `L^∞(μ)`, and `0` if no such bounded operator exists. The operator is unique
when it exists, since it is determined by its action on `L^∞(μ)`. -/
noncomputable def kernelSpectralRadius (μ : Measure Ω) (κ : Ω → Ω → ℝ) : ℝ :=
  open scoped Classical in
  if h : ∃ K : Lp ℝ ∞ μ →L[ℝ] Lp ℝ ∞ μ, IsIntegralOperator μ κ K then gelfandRadius h.choose
  else 0

/-- **Basic reproduction number** `R₀ = ρ(T_{k/γ})`, the spectral radius of the next-generation
operator `T_{k/γ}` with kernel `k(x, y) / γ(y)` on `L^∞(μ)`. -/
noncomputable def basicReproductionNumber (μ : Measure Ω) (γ : Ω → ℝ) (k : Ω → Ω → ℝ) : ℝ :=
  kernelSpectralRadius μ fun x y => k x y / γ y

/-- **Effective reproduction number** `R_e(η) = ρ(T_{kη/γ})`, the spectral radius of the effective
next-generation operator with kernel `k(x, y) η(y) / γ(y)` on `L^∞(μ)`. -/
noncomputable def effectiveReproductionNumber (μ : Measure Ω) (γ : Ω → ℝ) (k : Ω → Ω → ℝ)
    (η : Strategy μ) : ℝ :=
  kernelSpectralRadius μ fun x y => k x y * η.toLp y / γ y

/-- **Equilibria of the SIS dynamics.** `IsEquilibrium μ γ κ g` says that `g ∈ L^∞(μ)` takes
values in `[0, 1]` almost everywhere and is a zero of the vector field
`g ↦ (1 - g) T_κ(g) - γ g`, where `T_κ(g)(x) = ∫ κ(x, y) g(y) μ(dy)`. With `κ = k η`, these are the
equilibria of `∂_t u_t = (1 - u_t) T_{kη}(u_t) - γ u_t`. -/
def IsEquilibrium (μ : Measure Ω) (γ : Ω → ℝ) (κ : Ω → Ω → ℝ) (g : Lp ℝ ∞ μ) : Prop :=
  (∀ᵐ x ∂μ, g x ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ᵐ x ∂μ, (1 - g x) * ∫ y, κ x y * g y ∂μ - γ x * g x = 0

/-- **Maximal equilibrium.** `IsMaximalEquilibrium μ γ k η g` says that `g` is an equilibrium of
the SIS dynamics with vaccination strategy `η` (kernel `k η`) that dominates, almost everywhere,
every other equilibrium. -/
def IsMaximalEquilibrium (μ : Measure Ω) (γ : Ω → ℝ) (k : Ω → Ω → ℝ) (η : Strategy μ)
    (g : Lp ℝ ∞ μ) : Prop :=
  IsEquilibrium μ γ (fun x y => k x y * η.toLp y) g ∧
    ∀ h : Lp ℝ ∞ μ, IsEquilibrium μ γ (fun x y => k x y * η.toLp y) h → ∀ᵐ x ∂μ, h x ≤ g x

/-- **The maximal equilibrium `g_η`** of the SIS dynamics with vaccination strategy `η`, as an
element of `L^∞(μ)`, and `0` if there is none. It is unique when it exists. -/
noncomputable def maximalEquilibrium (μ : Measure Ω) (γ : Ω → ℝ) (k : Ω → Ω → ℝ)
    (η : Strategy μ) : Lp ℝ ∞ μ :=
  open scoped Classical in
  if h : ∃ g : Lp ℝ ∞ μ, IsMaximalEquilibrium μ γ k η g then h.choose else 0

/-- **Endemic size** `𝔍(η) = ∫ g_η η dμ`, with `g_η` the maximal equilibrium under the vaccination
strategy `η`. For a probability measure `μ` and an SIS model `(γ, k)` (`IsSISModel μ γ k`) it is the
fraction of infected individuals at that equilibrium. -/
noncomputable def endemicSize (μ : Measure Ω) (γ : Ω → ℝ) (k : Ω → Ω → ℝ) (η : Strategy μ) : ℝ :=
  ∫ x, maximalEquilibrium μ γ k η x * η.toLp x ∂μ

/-- **Endemic size without vaccination** `𝔍₀ = ∫ g dμ`, where `g = g_1` is the maximal equilibrium
without vaccination. -/
noncomputable def endemicSizeWithoutVaccination (μ : Measure Ω) [IsProbabilityMeasure μ]
    (γ : Ω → ℝ) (k : Ω → Ω → ℝ) : ℝ :=
  ∫ x, maximalEquilibrium μ γ k (Strategy.one μ) x ∂μ

/-- **Uniform cost** `C(η) = ∫ (1 - η) dμ`. For a probability measure `μ` it is the fraction of
vaccinated individuals. -/
noncomputable def uniformCost (μ : Measure Ω) (η : Strategy μ) : ℝ :=
  ∫ x, (1 - η.toLp x) ∂μ

/-- **Pareto optimal strategy.** `η` is Pareto optimal for the cost `C` and the loss `L` if no
other strategy has cost and loss both no higher, with one of them strictly lower. -/
def IsParetoOptimal {μ : Measure Ω} (C L : Strategy μ → ℝ) (η : Strategy μ) : Prop :=
  ∀ η' : Strategy μ, C η' ≤ C η → L η' ≤ L η → C η' = C η ∧ L η' = L η

/-- **Anti-Pareto optimal strategy.** `η` is anti-Pareto optimal for the cost `C` and the loss `L`
if it is Pareto optimal for maximizing both: no other strategy has cost and loss both at least as
large, with one of them strictly larger. -/
def IsAntiParetoOptimal {μ : Measure Ω} (C L : Strategy μ → ℝ) (η : Strategy μ) : Prop :=
  ∀ η' : Strategy μ, C η ≤ C η' → L η ≤ L η' → C η' = C η ∧ L η' = L η

/-- **Pareto frontier** `𝓕 = {(C η, L η) : η Pareto optimal}`. -/
def paretoFrontier {μ : Measure Ω} (C L : Strategy μ → ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ η : Strategy μ, IsParetoOptimal C L η ∧ p = (C η, L η)}

/-- **Optimal loss** `L_⋆(c) = inf {L η : C η ≤ c}`, with the convention of `sInf` on `ℝ`. -/
noncomputable def optimalLoss {μ : Measure Ω} (C L : Strategy μ → ℝ) (c : ℝ) : ℝ :=
  sInf {l | ∃ η : Strategy μ, C η ≤ c ∧ L η = l}

/-- **Optimal cost** `C_⋆(ℓ) = inf {C η : L η ≤ ℓ}`, with the convention of `sInf` on `ℝ`. -/
noncomputable def optimalCost {μ : Measure Ω} (C L : Strategy μ → ℝ) (l : ℝ) : ℝ :=
  sInf {c | ∃ η : Strategy μ, L η ≤ l ∧ C η = c}

/-- **Worst cost** `C^⋆(ℓ) = sup {C η : L η ≥ ℓ}`, with the convention of `sSup` on `ℝ`. -/
noncomputable def worstCost {μ : Measure Ω} (C L : Strategy μ → ℝ) (l : ℝ) : ℝ :=
  sSup {c | ∃ η : Strategy μ, l ≤ L η ∧ C η = c}

/-- **Invariant set.** A measurable set `A` is invariant for the kernel `k` if
`∫_{Aᶜ × A} k(z, y) μ(dz) μ(dy) = 0`: the sub-population `A` does not infect `Aᶜ`. -/
def IsInvariant (μ : Measure Ω) (k : Ω → Ω → ℝ) (A : Set Ω) : Prop :=
  MeasurableSet A ∧ ∫⁻ p in Aᶜ ×ˢ A, ENNReal.ofReal (k p.1 p.2) ∂(μ.prod μ) = 0

/-- **The `σ`-field `ℱ_inv`** generated by the invariant sets. -/
@[instance_reducible]
def invariantSigmaField (μ : Measure Ω) (k : Ω → Ω → ℝ) : MeasurableSpace Ω :=
  MeasurableSpace.generateFrom {A | IsInvariant μ k A}

/-- **Non-zero atom.** `A` is a non-zero atom of `μ` in `ℱ_inv`: it is `ℱ_inv`-measurable with
`μ A > 0`, every `ℱ_inv`-measurable subset `B ⊆ A` satisfies `B = ∅` or `B = A` almost surely, and
the kernel `k` restricted to `A × A` is non-zero. -/
def IsNonzeroAtom (μ : Measure Ω) (k : Ω → Ω → ℝ) (A : Set Ω) : Prop :=
  MeasurableSet[invariantSigmaField μ k] A ∧ 0 < μ A ∧
    (∀ B : Set Ω, MeasurableSet[invariantSigmaField μ k] B → B ⊆ A → μ B = 0 ∨ μ (A \ B) = 0) ∧
    0 < ∫⁻ p in A ×ˢ A, ENNReal.ofReal (k p.1 p.2) ∂(μ.prod μ)

/-- **Monatomic kernel.** The kernel `k` has a unique non-zero atom of `μ` in `ℱ_inv`, unique up
to almost sure equality. -/
def IsMonatomic (μ : Measure Ω) (k : Ω → Ω → ℝ) : Prop :=
  ∃ A : Set Ω, IsNonzeroAtom μ k A ∧ ∀ B : Set Ω, IsNonzeroAtom μ k B → A =ᵐ[μ] B

/-- **Irreducible kernel.** Every invariant set has measure `0` or `1`. -/
def IsIrreducible (μ : Measure Ω) (k : Ω → Ω → ℝ) : Prop :=
  ∀ A : Set Ω, IsInvariant μ k A → μ A = 0 ∨ μ A = 1

-- An open statement keeps a section instance only if it uses it, so each statement below assumes
-- `[IsProbabilityMeasure μ]` itself.
variable {μ : Measure Ω} {γ : Ω → ℝ} {k : Ω → Ω → ℝ}

/-- **The set `Δ` of vaccination strategies is weak-* compact** (Delmas, Dronnier and Zitt,
Section 4.4, by Alaoglu's theorem). On a probability space `(Ω, μ)`, the space `Δ` with the
weak-* topology is compact; no further assumption is needed. -/
theorem_wanted compactSpace_strategy [IsProbabilityMeasure μ] : CompactSpace (Strategy μ)

/-- **The losses are well defined** (Delmas, Dronnier and Zitt, Sections 4.1–4.5). Under
Assumption 6 (`IsSISModel μ γ k`) on a probability space `(Ω, μ)`, for every strategy `η`, the
effective next-generation operator `T_{kη/γ}` is a bounded operator on `L^∞(μ)` (so `R_e η` is
defined; Section 4.1, after Assumption 6, and Section 4.3) and the SIS dynamics with strategy `η`
has a maximal equilibrium `g_η` (so `𝔍 η` is defined; Sections 4.2 and 4.3, recalled from the
source's earlier paper). The representative-independence that Section 4.5 and Proposition 4.1 (i)
call "well defined" is automatic here, since strategies are classes in `L^∞(μ)`; this statement
records the existence that the definitions of `R_e` and `𝔍` need. -/
theorem_wanted losses_well_defined [IsProbabilityMeasure μ] (h : IsSISModel μ γ k)
    (η : Strategy μ) :
    (∃ K : Lp ℝ ∞ μ →L[ℝ] Lp ℝ ∞ μ,
      IsIntegralOperator μ (fun x y => k x y * η.toLp y / γ y) K) ∧
    ∃ g : Lp ℝ ∞ μ, IsMaximalEquilibrium μ γ k η g

/-- **The losses are non-decreasing** (Delmas, Dronnier and Zitt, Proposition 4.1 (i)). Under
Assumption 6 (`IsSISModel μ γ k`) on a probability space `(Ω, μ)`: for `L ∈ {R_e, 𝔍}`, `η ≤ η'`
almost everywhere implies `L η ≤ L η'`. -/
theorem_wanted loss_monotone [IsProbabilityMeasure μ] (h : IsSISModel μ γ k) (L : Strategy μ → ℝ)
    (hL : L = effectiveReproductionNumber μ γ k ∨ L = endemicSize μ γ k)
    (η η' : Strategy μ) (hηη' : ∀ᵐ x ∂μ, η.toLp x ≤ η'.toLp x) :
    L η ≤ L η'

/-- **The losses are sub-homogeneous** (Delmas, Dronnier and Zitt, Proposition 4.1 (i)). Under
Assumption 6 (`IsSISModel μ γ k`) on a probability space `(Ω, μ)`: for `L ∈ {R_e, 𝔍}`,
`λ ∈ [0, 1]` and strategies with `η' = λ η` in `L^∞(μ)`, `L η' ≤ λ L η`. -/
theorem_wanted loss_subhomogeneous [IsProbabilityMeasure μ] (h : IsSISModel μ γ k)
    (L : Strategy μ → ℝ)
    (hL : L = effectiveReproductionNumber μ γ k ∨ L = endemicSize μ γ k)
    (η η' : Strategy μ) (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) (hη' : η'.toLp = c • η.toLp) :
    L η' ≤ c * L η

/-- **The losses are weak-* continuous** (Delmas, Dronnier and Zitt, Proposition 4.1 (i)). Under
Assumption 6 (`IsSISModel μ γ k`) on a probability space `(Ω, μ)`: for `L ∈ {R_e, 𝔍}`, `L` is
continuous on `Δ` for the weak-* topology. -/
theorem_wanted loss_continuous [IsProbabilityMeasure μ] (h : IsSISModel μ γ k) (L : Strategy μ → ℝ)
    (hL : L = effectiveReproductionNumber μ γ k ∨ L = endemicSize μ γ k) :
    Continuous L

/-- **Values of the losses** (Delmas, Dronnier and Zitt, Proposition 4.1 (ii) and (iii)), on a
probability space `(Ω, μ)`: `R_e(1) = R₀`, `R_e(0) = 0` and `𝔍(1) = 𝔍₀`, where `1` and `0` are
strategies equal almost everywhere to the constants `1` and `0`. The source states these under
Assumption 6; the statement needs no hypothesis on `γ` and `k`, as the values follow from the
definitions. -/
theorem_wanted loss_values [IsProbabilityMeasure μ] :
    (∀ η : Strategy μ, (∀ᵐ x ∂μ, η.toLp x = 1) →
      effectiveReproductionNumber μ γ k η = basicReproductionNumber μ γ k) ∧
    (∀ η : Strategy μ, (∀ᵐ x ∂μ, η.toLp x = 0) → effectiveReproductionNumber μ γ k η = 0) ∧
    endemicSize μ γ k (Strategy.one μ) = endemicSizeWithoutVaccination μ γ k

/-- **The endemic size is positive exactly above the threshold** (Delmas, Dronnier and Zitt,
Proposition 4.1 (iii)). Under Assumption 6 (`IsSISModel μ γ k`) on a probability space `(Ω, μ)`:
`𝔍 η > 0` if and only if `R_e η > 1`. -/
theorem_wanted endemicSize_pos_iff [IsProbabilityMeasure μ] (h : IsSISModel μ γ k)
    (η : Strategy μ) :
    0 < endemicSize μ γ k η ↔ 1 < effectiveReproductionNumber μ γ k η

/-- **Local minima of the losses are global** (Delmas, Dronnier and Zitt, Proposition 4.4 (ii)).
Under Assumption 6 (`IsSISModel μ γ k`) on a probability space `(Ω, μ)`: every local minimum on
`Δ`, for the weak-* topology, of `R_e` or of `𝔍` is a global minimum. -/
theorem_wanted loss_isLocalMin_isMinOn [IsProbabilityMeasure μ] (h : IsSISModel μ γ k)
    (L : Strategy μ → ℝ)
    (hL : L = effectiveReproductionNumber μ γ k ∨ L = endemicSize μ γ k)
    (η : Strategy μ) (hη : IsLocalMin L η) :
    IsMinOn L Set.univ η

/-- **Pareto frontier of vaccination strategies in the kernel SIS model** (Delmas, Dronnier and
Zitt, Theorem 1.1). Under Assumption 6 (`IsSISModel μ γ k`) on a probability space `(Ω, μ)`, let
`L ∈ {R_e, 𝔍}`, with `R₀ > 0` if `L = R_e` and `R₀ > 1` if `L = 𝔍`, take
the uniform cost `C`, and let `ℓ_max = L(1)` and `c_max = 1`. Then
1. `C_⋆` is continuous and decreasing on `[0, ℓ_max]`;
2. `L_⋆` is continuous on `[0, c_max]`, decreasing on `[0, C_⋆(0)]` and zero on
   `[C_⋆(0), c_max]`;
3. the Pareto frontier is compact, connected and equal to both graphs
   `{(c, L_⋆(c)) : c ∈ [0, C_⋆(0)]} = {(C_⋆(ℓ), ℓ) : ℓ ∈ [0, ℓ_max]}`;
4. the set of Pareto optimal strategies is compact in `Δ`. -/
theorem_wanted paretoFrontier_properties [IsProbabilityMeasure μ] (h : IsSISModel μ γ k)
    (L : Strategy μ → ℝ)
    (hL : (L = effectiveReproductionNumber μ γ k ∧ 0 < basicReproductionNumber μ γ k) ∨
      (L = endemicSize μ γ k ∧ 1 < basicReproductionNumber μ γ k)) :
    (ContinuousOn (optimalCost (uniformCost μ) L) (Set.Icc 0 (L (Strategy.one μ))) ∧
      StrictAntiOn (optimalCost (uniformCost μ) L) (Set.Icc 0 (L (Strategy.one μ)))) ∧
    (ContinuousOn (optimalLoss (uniformCost μ) L) (Set.Icc 0 1) ∧
      StrictAntiOn (optimalLoss (uniformCost μ) L) (Set.Icc 0 (optimalCost (uniformCost μ) L 0)) ∧
      ∀ c ∈ Set.Icc (optimalCost (uniformCost μ) L 0) 1, optimalLoss (uniformCost μ) L c = 0) ∧
    (IsCompact (paretoFrontier (uniformCost μ) L) ∧ IsConnected (paretoFrontier (uniformCost μ) L) ∧
      paretoFrontier (uniformCost μ) L =
        (fun c => (c, optimalLoss (uniformCost μ) L c)) ''
          Set.Icc 0 (optimalCost (uniformCost μ) L 0) ∧
      paretoFrontier (uniformCost μ) L =
        (fun l => (optimalCost (uniformCost μ) L l, l)) '' Set.Icc 0 (L (Strategy.one μ))) ∧
    IsCompact {η : Strategy μ | IsParetoOptimal (uniformCost μ) L η}

/-- **Loss minimizers under a budget are the Pareto optima of that cost** (Delmas, Dronnier and
Zitt, Propositions 2.6 and 2.7, in the setting of Theorem 1.1: Assumption 6 (`IsSISModel μ γ k`)
on a probability space `(Ω, μ)`, with `R₀ > 0` if `L = R_e` and `R₀ > 1` if `L = 𝔍`). For every
`c ∈ [0, C_⋆(0)]`, a strategy minimizes the loss under the budget `C η ≤ c`
(`C η ≤ c` and `L η = L_⋆(c)`) if and only if it is Pareto optimal of cost exactly `c`. For every
`ℓ ∈ [0, ℓ_max]`, each strategy minimizing the cost under `L η ≤ ℓ` (`L η ≤ ℓ` and
`C η = C_⋆(ℓ)`) has loss exactly `ℓ` and is Pareto optimal. -/
theorem_wanted paretoOptimal_iff_minimizer [IsProbabilityMeasure μ] (h : IsSISModel μ γ k)
    (L : Strategy μ → ℝ)
    (hL : (L = effectiveReproductionNumber μ γ k ∧ 0 < basicReproductionNumber μ γ k) ∨
      (L = endemicSize μ γ k ∧ 1 < basicReproductionNumber μ γ k)) :
    (∀ c ∈ Set.Icc 0 (optimalCost (uniformCost μ) L 0), ∀ η : Strategy μ,
      (uniformCost μ η ≤ c ∧ L η = optimalLoss (uniformCost μ) L c) ↔
        (IsParetoOptimal (uniformCost μ) L η ∧ uniformCost μ η = c)) ∧
    ∀ l ∈ Set.Icc 0 (L (Strategy.one μ)), ∀ η : Strategy μ,
      L η ≤ l → uniformCost μ η = optimalCost (uniformCost μ) L l →
        L η = l ∧ IsParetoOptimal (uniformCost μ) L η

/-- **Critical Pareto optima do not depend on the loss** (Delmas, Dronnier and Zitt,
Remark 1.2), under Assumption 6 (`IsSISModel μ γ k`) on a probability space `(Ω, μ)`, for the
uniform cost and `R₀ > 1`: `η` is Pareto optimal for `R_e` with
`R_e η = 1` if and only if it is Pareto optimal for `𝔍` with `𝔍 η = 0`. -/
theorem_wanted criticalParetoOptimal_iff [IsProbabilityMeasure μ] (h : IsSISModel μ γ k)
    (hR : 1 < basicReproductionNumber μ γ k) (η : Strategy μ) :
    (IsParetoOptimal (uniformCost μ) (effectiveReproductionNumber μ γ k) η ∧
        effectiveReproductionNumber μ γ k η = 1) ↔
      (IsParetoOptimal (uniformCost μ) (endemicSize μ γ k) η ∧ endemicSize μ γ k η = 0)

/-- **Worst strategy for the reproduction number** (Delmas, Dronnier and Zitt, Proposition 4.6
(ii)). Under Assumption 6 (`IsSISModel μ γ k`) on a probability space `(Ω, μ)`: if `k` is
monatomic with non-zero atom `Ω_a`, the strategy `1_{Ω_a}` (any strategy equal
almost everywhere to the indicator of a non-zero atom), which vaccinates everyone outside the
atom, is anti-Pareto optimal for `R_e` with the uniform cost, and its cost is
`C^⋆(ℓ_max) = C^⋆(R_e(1))`. -/
theorem_wanted antiParetoOptimal_atom_reproduction [IsProbabilityMeasure μ] (h : IsSISModel μ γ k)
    (hk : IsMonatomic μ k) (A : Set Ω) (hA : IsNonzeroAtom μ k A) (η : Strategy μ)
    (hη : ∀ᵐ x ∂μ, η.toLp x = A.indicator 1 x) :
    IsAntiParetoOptimal (uniformCost μ) (effectiveReproductionNumber μ γ k) η ∧
      uniformCost μ η = worstCost (uniformCost μ) (effectiveReproductionNumber μ γ k)
        (effectiveReproductionNumber μ γ k (Strategy.one μ))

/-- **Worst strategy for the endemic size** (Delmas, Dronnier and Zitt, Proposition 4.6 (iii)).
Under Assumption 6 (`IsSISModel μ γ k`) on a probability space `(Ω, μ)`: if `k` is monatomic and
`R₀ > 1`, and `g` is the maximal equilibrium without vaccination, the
strategy `1_{g > 0}` (any strategy equal almost everywhere to the indicator of `{g > 0}`), which
vaccinates exactly those who would never be infected at equilibrium, is anti-Pareto optimal for
`𝔍` with the uniform cost, and its cost is `C^⋆(ℓ_max) = C^⋆(𝔍(1))`. -/
theorem_wanted antiParetoOptimal_positiveEquilibrium_endemicSize [IsProbabilityMeasure μ]
    (h : IsSISModel μ γ k)
    (hk : IsMonatomic μ k) (hR : 1 < basicReproductionNumber μ γ k) (η : Strategy μ)
    (hη : ∀ᵐ x ∂μ,
      η.toLp x = {x | 0 < maximalEquilibrium μ γ k (Strategy.one μ) x}.indicator 1 x) :
    IsAntiParetoOptimal (uniformCost μ) (endemicSize μ γ k) η ∧
      uniformCost μ η = worstCost (uniformCost μ) (endemicSize μ γ k)
        (endemicSize μ γ k (Strategy.one μ))

/-- **Worst strategies cost nothing for irreducible kernels** (Delmas, Dronnier and Zitt,
Proposition 4.6 (i)). Under Assumption 6 (`IsSISModel μ γ k`) on a probability space `(Ω, μ)`: if
`k` is irreducible, then `C^⋆(ℓ_max) = 0` for the loss `R_e`, when
`R₀ > 0`, and for the loss `𝔍`, when `R₀ > 1`, with the uniform cost: the worst strategies at
maximal loss cost nothing. -/
theorem_wanted worstCost_irreducible [IsProbabilityMeasure μ] (h : IsSISModel μ γ k)
    (hk : IsIrreducible μ k) :
    (0 < basicReproductionNumber μ γ k →
      worstCost (uniformCost μ) (effectiveReproductionNumber μ γ k)
        (effectiveReproductionNumber μ γ k (Strategy.one μ)) = 0) ∧
    (1 < basicReproductionNumber μ γ k →
      worstCost (uniformCost μ) (endemicSize μ γ k) (endemicSize μ γ k (Strategy.one μ)) = 0)

end WantedExt.Biology.Epidemiology.KernelSISParetoFrontierWanted
