/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

namespace WantedExt.Biology.SIRClusterDualityWanted

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

/-- The three possible states at a lattice site. -/
inductive SiteState
  | susceptible
  | infectious
  | recovered
  deriving DecidableEq

instance : MeasurableSpace SiteState := ⊤

instance : MeasurableSingletonClass SiteState := ⟨fun _ => trivial⟩

/-- Spatial SIR configurations, with the product sigma-algebra. -/
abbrev Configuration := ℤ → SiteState

/-- The infectious-left and recovered-left cluster layers. -/
inductive Layer
  | G
  | J
  deriving DecidableEq

instance : MeasurableSpace Layer := ⊤

instance : MeasurableSingletonClass Layer := ⟨fun _ => trivial⟩

/-- `none` is the trap; `some (r,n,i)` has strictly positive cluster length `n`. -/
abbrev DualState := Option (ℤ × ℕ+ × Layer)

instance : MeasurableSpace DualState := ⊤

instance : MeasurableSingletonClass DualState := ⟨fun _ => trivial⟩

/-- Increase a positive cluster length by a nonnegative integer. -/
def extendLength (n : ℕ+) (k : ℕ) : ℕ+ :=
  ⟨(n : ℕ) + k, lt_of_lt_of_le n.pos (Nat.le_add_right _ _)⟩

/-- The site-state indicator `ηˣᵃ`. -/
def siteIndicator (η : Configuration) (x : ℤ) (a : SiteState) : ℝ :=
  if η x = a then 1 else 0

/-- The cluster duality function: `I Sⁿ I` on `G`, `R Sⁿ I` on `J`, and zero at the trap. -/
def dualityFunction (η : Configuration) : DualState → ℝ
  | none => 0
  | some (r, n, i) =>
      siteIndicator η (r - 1) (match i with | .G => .infectious | .J => .recovered) *
        (∏ j ∈ Finset.range (n : ℕ), siteIndicator η (r + (j : ℤ)) .susceptible) *
        siteIndicator η (r + ((n : ℕ) : ℤ)) .infectious

/-- A cylinder observable depending only on the sites of `Λ`. -/
def cylinder (Λ : Finset ℤ) (f : (Λ → SiteState) → ℝ) (η : Configuration) : ℝ :=
  f (fun x => η x)

/-- The nearest-neighbour SIR generator on cylinder observables. Each infectious neighbour
infects a susceptible site at rate `β`; infectious sites recover at rate `γ`.
Franceschini, Saada, Schütz and Velasco define this generator, (4.3), for rates `β > 0` and
`γ > 0`. -/
def sirGenerator (β γ : ℝ) (Λ : Finset ℤ) (f : (Λ → SiteState) → ℝ)
    (η : Configuration) : ℝ :=
  ∑ x ∈ Λ,
    (β * siteIndicator η x .susceptible *
      (siteIndicator η (x - 1) .infectious + siteIndicator η (x + 1) .infectious) *
      (cylinder Λ f (Function.update η x .infectious) - cylinder Λ f η) +
    γ * siteIndicator η x .infectious *
      (cylinder Λ f (Function.update η x .recovered) - cylinder Λ f η))

/-- The dual walk generator, including all four transitions and the absorbing trap.
Franceschini, Saada, Schütz and Velasco's dual walk, (4.13)–(4.14), has `β > 0` and `γ > 0`. -/
def dualGenerator (β γ : ℝ) (f : DualState → ℝ) : DualState → ℝ
  | none => 0
  | some (r, n, i) =>
      β * (f (some (r, extendLength n 1, i)) - f (some (r, n, i))) +
        match i with
        | .G => β * (f (some (r - 1, extendLength n 1, .G)) - f (some (r, n, .G))) +
            2 * γ * (f none - f (some (r, n, .G)))
        | .J => γ * (f (some (r, n, .G)) - f (some (r, n, .J)))

/-- Probability transition kernels with the initial condition and Chapman–Kolmogorov law. -/
def IsTransitionSemigroup {X : Type*} [MeasurableSpace X]
    (P : ℝ≥0 → Kernel X X) : Prop :=
  (∀ t, IsMarkovKernel (P t)) ∧ P 0 = Kernel.id ∧
    ∀ s t, P (s + t) = (P t) ∘ₖ (P s)

/-- The spatial SIR transition semigroup, characterized by its forward generator equation
for every cylinder observable. At zero the time derivative is a right derivative.
In Franceschini, Saada, Schütz and Velasco, `β > 0` and `γ > 0`. -/
def IsSIRSemigroup (β γ : ℝ) (P : ℝ≥0 → Kernel Configuration Configuration) : Prop :=
  IsTransitionSemigroup P ∧
    ∀ (Λ : Finset ℤ) (f : (Λ → SiteState) → ℝ) (η : Configuration) (t : ℝ≥0),
      HasDerivWithinAt (fun s : ℝ => ∫ ζ, cylinder Λ f ζ ∂P s.toNNReal η)
        (∫ ζ, sirGenerator β γ Λ f ζ ∂P t η) (Set.Ici 0) (t : ℝ)

/-- The dual transition semigroup, characterized by the forward generator equation on all
bounded observables. Its exit rates are uniformly bounded.
In Franceschini, Saada, Schütz and Velasco, `β > 0` and `γ > 0`. -/
def IsDualSemigroup (β γ : ℝ) (Q : ℝ≥0 → Kernel DualState DualState) : Prop :=
  IsTransitionSemigroup Q ∧
    ∀ (f : DualState → ℝ), (∃ C : ℝ, ∀ ξ, |f ξ| ≤ C) →
      ∀ (ξ : DualState) (t : ℝ≥0),
        HasDerivWithinAt (fun s : ℝ => ∫ ξ', f ξ' ∂Q s.toNNReal ξ)
          (∫ ξ', dualGenerator β γ f ξ' ∂Q t ξ) (Set.Ici 0) (t : ℝ)

/-- A cluster expectation for a fixed initial configuration. Negative times are evaluated
at zero; the result concerns nonnegative times. For the SIR semigroup and `t ≥ 0` this is
Franceschini, Saada, Schütz and Velasco's `G^η(r,n,t)` (layer `G`) or `J^η(r,n,t)` (layer
`J`). -/
noncomputable def clusterFrom (P : ℝ≥0 → Kernel Configuration Configuration)
    (η : Configuration) (r : ℤ) (n : ℕ+) (i : Layer) (t : ℝ) : ℝ :=
  ∫ ζ, dualityFunction ζ (some (r, n, i)) ∂P t.toNNReal η

/-- The cluster expectation `clusterFrom` averaged over the initial law `ν`. For the SIR
semigroup, a probability law `ν` and `t ≥ 0` this is Franceschini, Saada, Schütz and Velasco's
`G^ν(r,n,t)` or `J^ν(r,n,t)` according to the layer, (4.6) and (4.8); negative times are
evaluated at zero. -/
noncomputable def cluster (P : ℝ≥0 → Kernel Configuration Configuration)
    (ν : Measure Configuration) (r : ℤ) (n : ℕ+) (i : Layer) (t : ℝ) : ℝ :=
  ∫ η, clusterFrom P η r n i t ∂ν

/-- Invariance of the initial law under every integer translation of the lattice. -/
def IsTranslationInvariant (ν : Measure Configuration) : Prop :=
  ∀ k : ℤ, MeasurePreserving (fun η : Configuration => fun x : ℤ => η (x + k)) ν ν

/-- **Cluster duality for the one-dimensional stochastic SIR model.** For positive infection
and recovery rates, the spatial SIR process and the two-layer walk with a trap are dual in
expectation with `dualityFunction`. For a translation-invariant initial probability law the
cluster functions are independent of position, `G` has the exponential series below, and `J`
satisfies its coupled differential equation. For every deterministic initial configuration,
without translation invariance, `G` has the displayed binomial double series.

The source assumes `β > 0`, `γ > 0` and strictly positive cluster lengths. Transition kernels
are probability kernels satisfying Chapman–Kolmogorov and the SIR or dual generator equation;
these hypotheses specify the processes, without presupposing duality. The derivative at time
zero is taken from the right. The two series include index zero and both endpoints `0 ≤ a ≤ b`.

Source: C. Franceschini, E. Saada, G. M. Schütz and S. Velasco, "Duality for some models of
epidemic spreading", Stochastic Processes and their Applications 191 (2026), 104773,
https://doi.org/10.1016/j.spa.2025.104773. Numbering from https://arxiv.org/abs/2408.15613:
Section 4, Theorem 3, Proposition 7 and Theorem 4. -/
theorem_wanted cluster_duality (β γ : ℝ) (hβ : 0 < β) (hγ : 0 < γ)
    (P : ℝ≥0 → Kernel Configuration Configuration) (Q : ℝ≥0 → Kernel DualState DualState)
    (hP : IsSIRSemigroup β γ P) (hQ : IsDualSemigroup β γ Q) :
    (∀ (η : Configuration) (ξ : DualState) (t : ℝ), 0 ≤ t →
      (∫ ζ, dualityFunction ζ ξ ∂P t.toNNReal η) =
        ∫ ξ', dualityFunction η ξ' ∂Q t.toNNReal ξ) ∧
    (∀ (ν : Measure Configuration), IsProbabilityMeasure ν → IsTranslationInvariant ν →
      (∀ (r r' : ℤ) (n : ℕ+) (i : Layer) (t : ℝ), 0 ≤ t →
        cluster P ν r n i t = cluster P ν r' n i t) ∧
      (∀ (r : ℤ) (n : ℕ+) (t : ℝ), 0 ≤ t →
        cluster P ν r n .G t = Real.exp (-2 * (γ + β) * t) *
          ∑' ℓ : ℕ, (2 * β * t) ^ ℓ / (ℓ.factorial : ℝ) *
            cluster P ν r (extendLength n ℓ) .G 0) ∧
      (∀ (r : ℤ) (n : ℕ+) (t : ℝ), 0 ≤ t →
        HasDerivWithinAt (fun s : ℝ => cluster P ν r n .J s)
          (-(γ + β) * cluster P ν r n .J t +
            β * cluster P ν r (extendLength n 1) .J t + γ * cluster P ν r n .G t)
          (Set.Ici 0) t)) ∧
    (∀ (η : Configuration) (r : ℤ) (n : ℕ+) (t : ℝ), 0 ≤ t →
      clusterFrom P η r n .G t = Real.exp (-2 * (γ + β) * t) *
        ∑' b : ℕ, ∑ a ∈ Finset.range (b + 1),
          (b.choose a : ℝ) * ((2 : ℝ) ^ b)⁻¹ * (2 * β * t) ^ b / (b.factorial : ℝ) *
            clusterFrom P η (r - (a : ℤ)) (extendLength n b) .G 0)

end WantedExt.Biology.SIRClusterDualityWanted
