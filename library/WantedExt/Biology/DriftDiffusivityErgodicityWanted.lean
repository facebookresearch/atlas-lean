/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.StochasticCRNErgodicity
public import Domains.Biology.Dynamics.StochasticCRNNonExplosion
public import MathlibExt.LinearAlgebra.Matrix.MMatrix
public import Mathlib.Logic.Relation
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Drift–diffusivity criteria for stochastic reaction networks

This file states the drift–diffusivity criterion of Gupta, Briat and Khammash for a stochastic
reaction network on an irreducible set of count vectors. In the source's Condition 1, the second
bound may also have a quadratic term `c₅ ⟨v, x⟩²`; the graph page concerns the important
specialization `c₅ = 0`. In this case every polynomial moment is uniformly bounded and converges,
the time-t laws and the stationary law have exponential tails, and polynomially growing
observables satisfy both expectation convergence and the trajectory ergodic theorem.

The final statements specialize the criterion to affine (unimolecular) propensities. For one
Metzler drift matrix, Hurwitz stability provides a positive linear Lyapunov weight and hence the
full drift–diffusivity conclusions. For a parameter family, it is enough that an attained
componentwise upper drift matrix is Hurwitz, giving structural ergodicity throughout the family.

## Reference

A. Gupta, C. Briat and M. Khammash, "A scalable computational framework for establishing
long-term behavior of stochastic reaction networks", *PLoS Computational Biology* 10 (2014),
e1003669, Condition 1, Theorems 2, 3, 5, 6 and Propositions 4, 7, 8,
<https://doi.org/10.1371/journal.pcbi.1003669>.
-/

@[expose] public noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal

namespace WantedExt.Biology.DriftDiffusivityErgodicityWanted

open MathlibExt.Biology.Dynamics.StochasticCRNErgodicity
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion

variable {S ρ : Type*}

/-- The integer stoichiometric increment `prod r - src r` of reaction `r`. -/
def stoich (N : StochasticCRN S ρ) (r : ρ) (s : S) : ℤ :=
  (N.network.prod r s : ℤ) - N.network.src r s

/-- The weighted molecule count `⟨v, x⟩`. -/
def weightedSize [Fintype S] (v : S → ℝ) (x : S → ℕ) : ℝ :=
  ∑ s, v s * x s

/-- The weighted increment `⟨v, ζᵣ⟩` caused by reaction `r`. -/
def weightedIncrement [Fintype S] (N : StochasticCRN S ρ) (v : S → ℝ) (r : ρ) : ℝ :=
  ∑ s, v s * stoich N r s

/-- A positive-rate reaction step of the stochastic network. -/
def Step (N : StochasticCRN S ρ) (x y : S → ℕ) : Prop :=
  ∃ r, 0 < N.propensity r x ∧ y = N.jump r x

/-- An irreducible state space closed under every reaction that can fire. -/
def IsIrreducibleStateSpace (N : StochasticCRN S ρ) (E : Set (S → ℕ)) : Prop :=
  E.Nonempty ∧
    (∀ x ∈ E, ∀ r, 0 < N.propensity r x → N.jump r x ∈ E) ∧
    ∀ x ∈ E, ∀ y ∈ E, Relation.ReflTransGen (Step N) x y

/-- Condition DD with no quadratic diffusivity term: negative linear drift at large weighted
size and at most linear weighted jump variance. -/
def ConditionDD [Fintype S] [Fintype ρ] (N : StochasticCRN S ρ) (E : Set (S → ℕ))
    (v : S → ℝ) : Prop :=
  (∀ s, 0 < v s) ∧
    ∃ c₁ c₂ c₃ c₄ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 ≤ c₃ ∧ 0 ≤ c₄ ∧
      ∀ x ∈ E,
        (∑ r, N.propensity r x * weightedIncrement N v r) ≤
            c₁ - c₂ * weightedSize v x ∧
          (∑ r, N.propensity r x * (weightedIncrement N v r) ^ 2) ≤
            c₃ + c₄ * weightedSize v x

/-- The probability mass at `y` at time `t` for the canonical jump–hold chain started at `x`. -/
noncomputable def lawMass [Fintype S] [Fintype ρ] (N : StochasticCRN S ρ)
    (x : S → ℕ) (t : ℝ) (y : S → ℕ) : ℝ :=
  (N.inputMeasure {ω | N.path x ω t = y}).toReal

/-- The expectation of `f` at time `t` for the canonical chain started at `x`. -/
noncomputable def expectationAt [Fintype S] [Fintype ρ] (N : StochasticCRN S ρ)
    (x : S → ℕ) (t : ℝ) (f : (S → ℕ) → ℝ) : ℝ :=
  ∑' y, lawMass N x t y * f y

/-- The expectation of `f` under a probability mass function `π`. -/
noncomputable def stationaryExpectation (π : (S → ℕ) → ℝ) (f : (S → ℕ) → ℝ) : ℝ :=
  ∑' x, π x * f x

/-- A stationary probability mass function for the canonical chain, supported on `E`. -/
def IsStationaryMass [Fintype S] [Fintype ρ] (N : StochasticCRN S ρ)
    (E : Set (S → ℕ)) (π : (S → ℕ) → ℝ) : Prop :=
  (∀ x, 0 ≤ π x) ∧ HasSum π 1 ∧ (∀ x ∉ E, π x = 0) ∧
    ∀ t, 0 ≤ t → ∀ y, ∑' x, π x * lawMass N x t y = π y

open Classical in
/-- Exponential convergence of every time-t law to `π`, with one common exponential rate and
an initial-state-dependent multiplier, uniformly over measurable events. -/
def IsExponentiallyErgodic [Fintype S] [Fintype ρ] (N : StochasticCRN S ρ)
    (E : Set (S → ℕ)) (π : (S → ℕ) → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ x₀ ∈ E, ∃ B : ℝ, 0 < B ∧
    ∀ t, 0 ≤ t → ∀ A : Set (S → ℕ),
      |(∑' y, if y ∈ A then lawMass N x₀ t y else 0) -
          ∑' y, if y ∈ A then π y else 0| ≤ B * Real.exp (-c * t)

/-- The `α`-mixed moment `∏ₛ xₛ ^ αₛ` of one count vector. -/
def stateMonomial [Fintype S] (α x : S → ℕ) : ℝ :=
  ∏ s, (x s : ℝ) ^ α s

/-- The `m`-th moment of the weighted size at time `t`. -/
noncomputable def weightedMomentAt [Fintype S] [Fintype ρ] (N : StochasticCRN S ρ)
    (v : S → ℝ) (x₀ : S → ℕ) (m : ℕ) (t : ℝ) : ℝ :=
  expectationAt N x₀ t fun x => (weightedSize v x) ^ m

/-- Uniform moment bounds from each initial state, together with an asymptotic bound independent
of the initial state. -/
def HasUniformMomentBounds [Fintype S] [Fintype ρ] (N : StochasticCRN S ρ)
    (E : Set (S → ℕ)) (v : S → ℝ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ C_lim : ℝ, 0 < C_lim ∧
    ∀ x₀ ∈ E, ∃ C₀ : ℝ, 0 < C₀ ∧
      (∀ t, 0 ≤ t →
        Summable (fun y => lawMass N x₀ t y * (weightedSize v y) ^ m) ∧
          weightedMomentAt N v x₀ m t ≤ C₀) ∧
      ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧
        ∀ t, T ≤ t → weightedMomentAt N v x₀ m t ≤ C_lim + ε

/-- Tightness of the time-t laws, expressed by a finite set carrying all but `δ` mass uniformly
in time. -/
def HasTightLaws [Fintype S] [Fintype ρ] (N : StochasticCRN S ρ)
    (E : Set (S → ℕ)) : Prop :=
  ∀ x₀ ∈ E, ∀ δ : ℝ, 0 < δ → ∃ A : Finset (S → ℕ),
    (∀ y ∈ A, y ∈ E) ∧ ∀ t, 0 ≤ t → 1 - δ ≤ ∑ y ∈ A, lawMass N x₀ t y

/-- A real observable has polynomial growth in the weighted size. -/
def HasPolynomialGrowth [Fintype S] (v : S → ℝ) (f : (S → ℕ) → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ m : ℕ, ∀ x, |f x| ≤ C * (1 + weightedSize v x) ^ m

/-- Convergence of every mixed moment to its finite stationary value. -/
def HasMomentConvergence [Fintype S] [Fintype ρ] (N : StochasticCRN S ρ)
    (E : Set (S → ℕ)) (π : (S → ℕ) → ℝ) : Prop :=
  ∀ α : S → ℕ, Summable (fun x => π x * stateMonomial α x) ∧
    ∀ x₀ ∈ E,
      (∀ t, 0 ≤ t → Summable (fun y => lawMass N x₀ t y * stateMonomial α y)) ∧
        Tendsto (fun t => expectationAt N x₀ t (stateMonomial α)) atTop
          (𝓝 (stationaryExpectation π (stateMonomial α)))

/-- Expectation convergence and the almost-sure trajectory ergodic theorem for every
polynomially growing observable. -/
def HasPolynomialErgodicTheorem [Fintype S] [Fintype ρ] (N : StochasticCRN S ρ)
    (E : Set (S → ℕ)) (v : S → ℝ) (π : (S → ℕ) → ℝ) : Prop :=
  ∀ f : (S → ℕ) → ℝ, HasPolynomialGrowth v f →
    Summable (fun x => π x * f x) ∧
      ∀ x₀ ∈ E,
        (∀ t, 0 ≤ t → Summable (fun y => lawMass N x₀ t y * f y)) ∧
          Tendsto (fun t => expectationAt N x₀ t f) atTop (𝓝 (stationaryExpectation π f)) ∧
          ∀ᵐ ω ∂N.inputMeasure,
            Tendsto (fun t => occupation (fun s ω => N.path x₀ ω s) f t ω / t) atTop
              (𝓝 (stationaryExpectation π f))

/-- Uniform exponential moments from each initial state and an exponential moment under the
stationary law. -/
def HasLightTails [Fintype S] [Fintype ρ] (N : StochasticCRN S ρ)
    (E : Set (S → ℕ)) (v : S → ℝ) (π : (S → ℕ) → ℝ) : Prop :=
  (∀ x₀ ∈ E, ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ t, 0 ≤ t →
      Summable (fun y => lawMass N x₀ t y * Real.exp (ε * weightedSize v y)) ∧
        expectationAt N x₀ t (fun x => Real.exp (ε * weightedSize v x)) ≤ C) ∧
    ∃ ε : ℝ, 0 < ε ∧ Summable (fun x => π x * Real.exp (ε * weightedSize v x))

/-- The full collection of non-explosion, ergodicity, moment and tail conclusions of Condition
DD in the no-quadratic-diffusivity case. -/
def HasDriftDiffusivityConclusions [Fintype S] [Fintype ρ] (N : StochasticCRN S ρ)
    (E : Set (S → ℕ)) (v : S → ℝ) : Prop :=
  (∀ x₀ ∈ E, ∀ᵐ ω ∂N.inputMeasure, Tendsto (N.jumpTime x₀ ω) atTop atTop) ∧
    ∃ π : (S → ℕ) → ℝ,
      IsStationaryMass N E π ∧
      (∀ π', IsStationaryMass N E π' → π' = π) ∧
      IsExponentiallyErgodic N E π ∧
      HasUniformMomentBounds N E v ∧
      HasTightLaws N E ∧
      HasMomentConvergence N E π ∧
      HasPolynomialErgodicTheorem N E v π ∧
      HasLightTails N E v π

/-- **Drift–diffusivity criterion.** On an irreducible state space, Condition DD with no
quadratic diffusivity term makes the stochastic reaction network non-explosive and exponentially
ergodic, uniformly bounds every weighted moment, gives tight time-t laws, convergence of all
mixed moments and polynomially growing observables, the trajectory ergodic theorem, and uniform
and stationary exponential moments.

Source: Gupta, Briat and Khammash (2014), Condition 1 with `c₅ = 0`, Theorems 2, 3, 5, 6 and
Proposition 4. The source states the ergodic and moment conclusions; the explicit non-explosion
clause follows from DD1 because a positive weighted size has finite sublevel sets. -/
public theorem_wanted drift_diffusivity (N : StochasticCRN S ρ) [Fintype S] [Fintype ρ]
    (E : Set (S → ℕ)) (v : S → ℝ) (hE : IsIrreducibleStateSpace N E)
    (hDD : ConditionDD N E v) :
    HasDriftDiffusivityConclusions N E v

/-- The stoichiometry matrix, whose reaction column is the real stoichiometric increment. -/
def stoichMatrix (N : StochasticCRN S ρ) : Matrix S ρ ℝ :=
  fun s r => stoich N r s

/-- A real matrix is Metzler when all off-diagonal entries are nonnegative. -/
def IsMetzler (A : Matrix S S ℝ) : Prop :=
  ∀ i j, i ≠ j → 0 ≤ A i j

/-- Affine propensities `λᵣ(x) = ∑ₛ Wᵣₛ xₛ + bᵣ` on the selected state space. -/
def IsUnimolecularOn [Fintype S] (N : StochasticCRN S ρ)
    (E : Set (S → ℕ)) (W : Matrix ρ S ℝ) (b : ρ → ℝ) : Prop :=
  (∀ r, 0 ≤ b r) ∧ ∀ r, ∀ x ∈ E, N.propensity r x = ∑ s, W r s * x s + b r

/-- **Unimolecular Hurwitz criterion.** For affine propensities on an irreducible state space,
the Metzler drift matrix `A = S W` being Hurwitz provides a positive weight `v` with `vᵀA < 0`.
That weight satisfies Condition DD and therefore gives exponential ergodicity, convergence and
boundedness of all moments, and light tails.

Source: Gupta, Briat and Khammash (2014), Proposition 7, sufficient direction. -/
public theorem_wanted unimolecular_hurwitz (N : StochasticCRN S ρ) [Fintype S]
    [DecidableEq S] [Fintype ρ] (E : Set (S → ℕ)) (W : Matrix ρ S ℝ) (b : ρ → ℝ)
    (hE : IsIrreducibleStateSpace N E) (huni : IsUnimolecularOn N E W b)
    (hMetzler : IsMetzler (stoichMatrix N * W))
    (hHurwitz : (stoichMatrix N * W).IsHurwitz) :
    ∃ v : S → ℝ, (∀ s, 0 < v s) ∧ (∀ s, (v ᵥ* (stoichMatrix N * W)) s < 0) ∧
      ConditionDD N E v ∧ HasDriftDiffusivityConclusions N E v

/-- **Structural ergodicity of a unimolecular family.** Let `Amax` be a componentwise upper
bound for the Metzler drift matrices of a parameterized affine family, and suppose `Amax` is itself
attained in the family. If `Amax` is Hurwitz, then every member admits a positive
drift–diffusivity weight and has all conclusions above. This is the source's robust criterion for
rate constants ranging over a parameter box.

Source: Gupta, Briat and Khammash (2014), Proposition 8, sufficient direction. -/
public theorem_wanted robust_unimolecular_hurwitz {Θ : Type*} (N : Θ → StochasticCRN S ρ)
    [Fintype S] [DecidableEq S] [Fintype ρ] (E : Θ → Set (S → ℕ))
    (W : Θ → Matrix ρ S ℝ) (b : Θ → ρ → ℝ) (Amax : Matrix S S ℝ)
    (hE : ∀ θ, IsIrreducibleStateSpace (N θ) (E θ))
    (huni : ∀ θ, IsUnimolecularOn (N θ) (E θ) (W θ) (b θ))
    (hMetzler : ∀ θ, IsMetzler (stoichMatrix (N θ) * W θ))
    (hupper : ∀ θ i j, (stoichMatrix (N θ) * W θ) i j ≤ Amax i j)
    (hattain : ∃ θ, Amax = stoichMatrix (N θ) * W θ) (hHurwitz : Amax.IsHurwitz) :
    ∀ θ, ∃ v : S → ℝ,
      (∀ s, 0 < v s) ∧ (∀ s, (v ᵥ* (stoichMatrix (N θ) * W θ)) s < 0) ∧
        ConditionDD (N θ) (E θ) v ∧ HasDriftDiffusivityConclusions (N θ) (E θ) v

end WantedExt.Biology.DriftDiffusivityErgodicityWanted
