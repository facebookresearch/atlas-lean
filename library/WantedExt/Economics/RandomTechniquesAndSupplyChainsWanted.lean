/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Quiver.Basic

@[expose] public section

namespace MathlibExt.Economics.RandomTechniquesAndSupplyChainsWanted

open MeasureTheory ProbabilityTheory Filter unitInterval

open scoped NNReal

set_option autoImplicit false

structure EnvironmentData (Ω : Type*) where
  L : ℝ
  ε : ℝ
  α : ℝ
  M : ℝ≥0
  H : Measure ℝ
  count : Ω → I → ℕ
  supplier : Ω → I → ℕ → I
  productivity : Ω → I → ℕ → ℝ
  consumption : (ℝ → ℝ) → ℝ
  production : Ω → I → ℕ → ℝ → ℝ → ℝ
  canProduce : Ω → I → Prop

abbrev Technique {Ω : Type*} (E : EnvironmentData Ω) (ω : Ω) :=
  Σ j : I, Fin (E.count ω j)

def IsSupplyChain {Ω : Type*} (E : EnvironmentData Ω) (ω : Ω) (j : I)
    (chain : ℕ → Technique E ω) : Prop :=
  (chain 0).1 = j ∧
    ∀ k : ℕ, E.supplier ω (chain k).1 (chain k).2 = (chain (k + 1)).1

abbrev techniqueGraph {Ω : Type*} (E : EnvironmentData Ω) (ω : Ω) : Quiver I where
  Hom b s := {n : Fin (E.count ω b) // E.supplier ω b n = s}

def techniqueWeight {Ω : Type*} (E : EnvironmentData Ω) (ω : Ω)
    (φ : Technique E ω) : ℝ :=
  E.productivity ω φ.1 φ.2

inductive DrawIndex where
  | count (j : I)
  | supplier (j : I) (n : ℕ)
  | productivity (j : I) (n : ℕ)

def DrawValue : DrawIndex → Type
  | .count _ => ℕ
  | .supplier _ _ => ℝ
  | .productivity _ _ => ℝ

instance (i : DrawIndex) : MeasurableSpace (DrawValue i) :=
  match i with
  | .count _ => inferInstanceAs (MeasurableSpace ℕ)
  | .supplier _ _ => inferInstanceAs (MeasurableSpace ℝ)
  | .productivity _ _ => inferInstanceAs (MeasurableSpace ℝ)

def techniqueDraw {Ω : Type*} (E : EnvironmentData Ω) :
    (i : DrawIndex) → Ω → DrawValue i
  | .count j => fun ω ↦ E.count ω j
  | .supplier j n => fun ω ↦ (E.supplier ω j n : ℝ)
  | .productivity j n => fun ω ↦ E.productivity ω j n

/-- **Random techniques and supply chains.** The class is a predicate on freely supplied
`EnvironmentData Ω` on a probability space `(Ω,P)`, with membership equivalent to the
conditions below; the predicate does not choose an environment or its parameters.
Entrepreneurs and their differentiated goods share the index `I = [0,1]`, with unit
Lebesgue mass, so each entrepreneur is the sole producer of her indexed good.

The household supplies a fixed `L ≥ 0` units of labor inelastically. With `ε > 1`, for
every bundle `c : ℝ → ℝ` nonnegative on `[0,1]` whose inner CES integrand is Lebesgue
integrable there, consumption is
`C = (∫ j ∈ [0,1], c j ^ ((ε - 1) / ε)) ^ (ε / (ε - 1))`.
With `0 ≤ α < 1`, each available technique produces, from inputs `x,l ≥ 0`,
`z * x ^ α * l ^ (1 - α) / (α ^ α * (1 - α) ^ (1 - α))`.
Powers are `Real.rpow`, including `0 ^ 0 = 1` at `α = 0`.

Each buyer's count has law `poissonMeasure M`, with `M : ℝ≥0`. Every potential slot has
an unconditional uniform supplier law on `[0,1]` and productivity law `H`, which is a
probability measure. All counts, supplier draws and productivity draws are mutually
independent across buyers and slots, including independence between the three kinds
of draws. `HasLaw` includes almost-everywhere measurability of each coordinate; no
joint measurability in the entrepreneur index is imposed. There exist `z₀ > 0` with
`H ((-∞,z₀)) = 0` and `β > ε - 1` with
`z ^ β * (1 - cdf H z) → 0` as `z → +∞`.

In realization `ω`, the techniques are exactly pairs of a buyer `j` and a slot
`n : Fin (count ω j)`, with supplier and productivity given by the slot draws.
`IsSupplyChain E ω j chain` means the infinite sequence starts with buyer `j` and each
supplier equals the next buyer. Repetitions and cycles are allowed. Production
eligibility implies existence of such a chain. `techniqueGraph E ω` is the directed
multigraph from buyers to suppliers with one edge per available slot, retaining
parallel techniques, and `techniqueWeight E ω` gives their productivity weights.

Source: E. Oberfield, "A theory of input–output architecture", Econometrica
86(2):559–589 (2018), Section 1, https://doi.org/10.3982/ECTA10731. -/
def_wanted randomTechniquesAndSupplyChains (Ω : Type*) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    {isEnvironment : EnvironmentData Ω → Prop // ∀ E : EnvironmentData Ω,
      isEnvironment E ↔
        0 ≤ E.L ∧
        1 < E.ε ∧
        0 ≤ E.α ∧ E.α < 1 ∧
        IsProbabilityMeasure E.H ∧
        (∃ z₀ : ℝ, 0 < z₀ ∧ E.H (Set.Iio z₀) = 0) ∧
        (∃ β : ℝ, E.ε - 1 < β ∧
          Tendsto (fun z : ℝ ↦ Real.rpow z β * (1 - cdf E.H z)) atTop (nhds 0)) ∧
        (∀ j : I, HasLaw (fun ω ↦ E.count ω j) (poissonMeasure E.M) P) ∧
        (∀ (j : I) (n : ℕ), HasLaw (fun ω ↦ (E.supplier ω j n : ℝ))
          (volume.restrict (Set.Icc (0 : ℝ) 1)) P) ∧
        (∀ (j : I) (n : ℕ), HasLaw (fun ω ↦ E.productivity ω j n) E.H P) ∧
        iIndepFun (techniqueDraw E) P ∧
        (∀ c : ℝ → ℝ, (∀ j ∈ Set.Icc (0 : ℝ) 1, 0 ≤ c j) →
          IntegrableOn (fun j ↦ Real.rpow (c j) ((E.ε - 1) / E.ε))
            (Set.Icc (0 : ℝ) 1) volume →
          E.consumption c =
            Real.rpow (∫ j in Set.Icc (0 : ℝ) 1, Real.rpow (c j) ((E.ε - 1) / E.ε))
              (E.ε / (E.ε - 1))) ∧
        (∀ (ω : Ω) (φ : Technique E ω) (x l : ℝ), 0 ≤ x → 0 ≤ l →
          E.production ω φ.1 φ.2 x l =
            E.productivity ω φ.1 φ.2 * Real.rpow x E.α * Real.rpow l (1 - E.α) /
              (Real.rpow E.α E.α * Real.rpow (1 - E.α) (1 - E.α))) ∧
        ∀ (ω : Ω) (j : I), E.canProduce ω j →
          ∃ chain : ℕ → Technique E ω, IsSupplyChain E ω j chain}

end MathlibExt.Economics.RandomTechniquesAndSupplyChainsWanted
