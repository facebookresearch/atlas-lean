/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

/-! # Self-replicator model of dynamic resource allocation

The solution predicate `WantedExt.Biology.SelfReplicatorWanted.selfReplicatorModel` of the
self-replicator model of microbial resource allocation under a measurable allocation control,
bundled with its defining characterization. The declaration keeps the full name under which it
was stated as a wanted definition, so its page stays linked.
-/

@[expose] public section

namespace WantedExt.Biology.SelfReplicatorWanted

open MeasureTheory Set

/-- **Self-replicator model of dynamic resource allocation.** For nutrient quality `E_M > 0`,
half-saturation constant `K > 0`, an admissible allocation control `α`, and initial state
`(p₀, r₀) ∈ (0, ∞) × (0, 1)`, specify the solution predicate for precursor level `p`,
gene-expression machinery fraction `r`, and growth rate `μ` on `[0, ∞)`:
`p' = (1 - r) E_M - (1 + p) (p / (K + p)) r`,
`r' = (p / (K + p)) r (α - r)`, and `μ = (p / (K + p)) r`,
with `p(0) = p₀` and `r(0) = r₀`.

Controls are Lebesgue measurable on nonnegative time, encoded by `AEMeasurable` for restricted
volume, with values in the closed interval `[0, 1]` at every nonnegative time. For measurable
controls, solutions use the Carathéodory convention: `p` and `r` are absolutely continuous on
every finite interval `[0, T]`, satisfy the ODEs almost everywhere, and take values in the open
state space `(0, ∞) × (0, 1)`. Functions are represented on `ℝ`, with conditions restricted to
nonnegative time. The growth formula holds at every nonnegative time.

Source: N. Giordano, F. Mairet, J.-L. Gouzé, J. Geiselmann and H. de Jong,
"Dynamical allocation of cellular resources as an optimal control problem: novel insights into
microbial growth strategies", PLOS Computational Biology 12 (2016), e1004802,
https://doi.org/10.1371/journal.pcbi.1004802, Results, "Solution of the optimal control problem",
Eqs. (10)–(13); Supporting Information S3 Text, §S3.1 (state space and measurable controls). -/
@[nolint unusedArguments]
def selfReplicatorModel (E_M K : ℝ) (hE_M : 0 < E_M) (hK : 0 < K)
    (α : ℝ → ℝ) (hα_measurable : AEMeasurable α (volume.restrict (Ici 0)))
    (hα_range : ∀ t : ℝ, 0 ≤ t → α t ∈ Icc 0 1)
    (p₀ r₀ : ℝ) (hp₀ : 0 < p₀) (hr₀ : r₀ ∈ Ioo 0 1) :
    { isSolution : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → Prop //
      ∀ p r μ : ℝ → ℝ, isSolution p r μ ↔
        (∀ t : ℝ, 0 ≤ t → 0 < p t ∧ r t ∈ Ioo 0 1) ∧
        (∀ T : ℝ, 0 ≤ T →
          AbsolutelyContinuousOnInterval p 0 T ∧ AbsolutelyContinuousOnInterval r 0 T) ∧
        p 0 = p₀ ∧ r 0 = r₀ ∧
        (∀ᵐ t ∂(volume.restrict (Ici 0)),
          HasDerivWithinAt p
            ((1 - r t) * E_M - (1 + p t) * (p t / (K + p t)) * r t) (Ici 0) t ∧
          HasDerivWithinAt r ((p t / (K + p t)) * r t * (α t - r t)) (Ici 0) t) ∧
        (∀ t : ℝ, 0 ≤ t → μ t = (p t / (K + p t)) * r t) } :=
  ⟨fun p r μ =>
      (∀ t : ℝ, 0 ≤ t → 0 < p t ∧ r t ∈ Ioo 0 1) ∧
      (∀ T : ℝ, 0 ≤ T →
        AbsolutelyContinuousOnInterval p 0 T ∧ AbsolutelyContinuousOnInterval r 0 T) ∧
      p 0 = p₀ ∧ r 0 = r₀ ∧
      (∀ᵐ t ∂(volume.restrict (Ici 0)),
        HasDerivWithinAt p
          ((1 - r t) * E_M - (1 + p t) * (p t / (K + p t)) * r t) (Ici 0) t ∧
        HasDerivWithinAt r ((p t / (K + p t)) * r t * (α t - r t)) (Ici 0) t) ∧
      (∀ t : ℝ, 0 ≤ t → μ t = (p t / (K + p t)) * r t),
    fun _ _ _ => Iff.rfl⟩

end WantedExt.Biology.SelfReplicatorWanted
