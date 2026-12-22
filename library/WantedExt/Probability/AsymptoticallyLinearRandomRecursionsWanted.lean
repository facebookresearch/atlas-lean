/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Data.EReal.Basic

open MeasureTheory Filter
open scoped Topology

namespace WantedExt.Probability.AsymptoticallyLinearRandomRecursions

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

private abbrev End (d : ℕ) := Vec d →L[ℝ] Vec d

/-- Positive scalar multiples of elements of an orthogonal subgroup, inside the invertible
continuous linear maps. -/
private def similarityGroup {d : ℕ} (K : Subgroup (End d)ˣ) : Set (End d)ˣ :=
  {A | ∃ r : ℝ, 0 < r ∧ ∃ U : (End d)ˣ, U ∈ K ∧ (A : End d) = r • (U : End d)}

/-- The extended supremum of the finite real-moment exponents. -/
private noncomputable def momentThreshold {Θ : Type*} [MeasurableSpace Θ] {d : ℕ}
    (μ : Measure Θ) (M : Θ → (End d)ˣ) : EReal :=
  sSup ((fun s : ℝ => (s : EReal)) ''
    {s : ℝ | Integrable (fun θ => ‖(M θ : End d)‖ ^ s) μ})

/-- A stationary law for an update with a fresh, independent parameter of law `μ`. -/
private def stationary {Θ : Type*} [MeasurableSpace Θ] {d : ℕ}
    (μ : Measure Θ) (ψ : Vec d × Θ → Vec d) (ν : Measure (Vec d)) : Prop :=
  Measure.map (fun p : Θ × Vec d => ψ (p.2, p.1)) (μ.prod ν) = ν

/-- A stationary probability law of an asymptotically linear Lipschitz random recursion is its
only one, and it has a Pareto tail limit under assumptions (H1)–(H7). The limit is the
expectation of the *difference* of the two powers, divided by `α * mα`; `mα` is strictly
positive.

The stationary update and the expectation use `μ.prod ν`, encoding a parameter independent of
the stationary vector. The orthogonal subgroup is represented by invertible linear isometries,
and similarities by their positive scalar multiples. Thus `M ≠ 0` holds, and the conditional
law in (H4) is its unconditional law. Non-arithmetic means no translate of a nontrivial lattice
carries that law. The moment threshold is extended-real, allowing an infinite supremum.
Measurability of the coefficient data and almost-everywhere positivity of the Lipschitz
constant make the source's expectations and ordinary logarithms well-defined; `d > 0` is the
source's positive-dimensional Euclidean setting.

Source: M. Mirek, “Heavy tail phenomenon and convergence to stable laws for iterated Lipschitz
maps”, Probability Theory and Related Fields 151 (2011), 705–734, §1.1, Assumptions 1.6–1.7,
Theorem 1.8, equation (1.10), and the positivity observation immediately following it; the
Lipschitz, contraction and log-moment hypotheses come from the introduction, the paragraph
after (1.2).
https://doi.org/10.1007/s00440-010-0312-9 -/
public theorem_wanted asymptoticallyLinearRandomRecursionsHaveParetoTails
    {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {d : ℕ} (hd : 0 < d)
    (μ : Measure Θ) [IsProbabilityMeasure μ]
    (ψ : Vec d × Θ → Vec d) (hψ : Measurable ψ)
    (L : Θ → NNReal) (hL : Measurable L)
    (hLpos : ∀ᵐ θ ∂μ, 0 < L θ)
    (hLipschitz : ∀ θ, LipschitzWith (L θ) (fun x => ψ (x, θ)))
    (x₀ : Vec d)
    (hLog : Integrable (fun θ => |Real.log (L θ : ℝ)| +
      max (Real.log ‖ψ (x₀, θ)‖) 0) μ)
    (hContract : (∫ θ, Real.log (L θ : ℝ) ∂μ) < 0)
    (ν : Measure (Vec d)) [IsProbabilityMeasure ν]
    (hStationary : stationary μ ψ ν)
    (K : Subgroup (End d)ˣ) (hKclosed : IsClosed (K : Set (End d)ˣ))
    (hKorthogonal : ∀ U ∈ K, Isometry (fun x : Vec d => (U : End d) x))
    (M : Θ → (End d)ˣ) (hM : Measurable M)
    (hMgroup : ∀ θ, M θ ∈ similarityGroup K)
    (ψbar : Θ → Vec d → Vec d)
    (hH1limit : ∀ θ x, Tendsto (fun t : ℝ => t • ψ (t⁻¹ • x, θ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (ψbar θ x)))
    (hH1linear : ∀ θ x, x ∈ ν.support → ψbar θ x = (M θ : End d) x)
    (N : Θ → ℝ) (hN : Measurable N)
    (hH2 : ∀ θ x, x ∈ ν.support → ‖ψ (x, θ) - (M θ : End d) x‖ ≤ |N θ|)
    (hH3 : ((Subsemigroup.closure (Measure.map M μ).support).topologicalClosure :
      Set (End d)ˣ) = similarityGroup K)
    (hH4 : ∀ a b : ℝ, 0 < b →
      μ {θ | ∃ k : ℤ, Real.log ‖(M θ : End d)‖ = a + (k : ℝ) * b} < 1)
    (α : ℝ) (hαpos : 0 < α) (hαthreshold : (α : EReal) < momentThreshold μ M)
    (hH5 : (∫ θ, ‖(M θ : End d)‖ ^ α ∂μ) = 1)
    (hH6 : Integrable (fun θ => ‖(M θ : End d)‖ ^ α *
      |Real.log ‖(M θ : End d)‖|) μ)
    (hH7 : Integrable (fun θ => |N θ| ^ α) μ) :
    let mα := ∫ θ, ‖(M θ : End d)‖ ^ α * Real.log ‖(M θ : End d)‖ ∂μ
    (∀ ρ : Measure (Vec d), IsProbabilityMeasure ρ → stationary μ ψ ρ → ρ = ν) ∧
    0 < mα ∧
    Tendsto (fun t : ℝ => t ^ α * ν.real {x | t < ‖x‖}) atTop
      (nhds ((∫ p : Θ × Vec d,
        ‖ψ (p.2, p.1)‖ ^ α - ‖(M p.1 : End d) p.2‖ ^ α ∂(μ.prod ν)) / (α * mα)))

end WantedExt.Probability.AsymptoticallyLinearRandomRecursions
