/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.SelfReplicator
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.Extr

/-! # Switching and singular arcs in the self-replicator model -/

open MeasureTheory Set WantedExt.Biology.SelfReplicatorWanted

namespace Biology.SelfReplicator

/-- Let `E_M, K > 0`. On nonnegative time let `α` be a Lebesgue measurable allocation in
`[0, 1]` and `(p, r)` a self-replicator solution in `(0, ∞) × (0, 1)` starting at `(p₀, r₀)`.
Take costates `ℓp, ℓr` absolutely continuous on each `[0, T]` and a constant `ℓ₀ ≤ 0`, with
`(ℓp, ℓr, ℓ₀)` nonzero at every nonnegative time. The sign restriction `_hℓ₀` specifies the
multiplier convention; the two cases below also state their respective signs explicitly.

Write `q = p / (K + p)`, `φ = ℓr * r * q` and
`H(v) = ℓp * E_M * (1 - r) - r * q * (ℓp * (1 + p) + ℓr * r + ℓ₀) + v * φ`.
Suppose that for almost every nonnegative time the costates obey
`ℓp' = r * K / (K + p)² * (ℓp * (1 + p) + ℓr * (r - α) + ℓ₀) + r * q * ℓp` and
`ℓr' = ℓp * E_M + q * (ℓp * (1 + p) + ℓr * (2 * r - α) + ℓ₀)`,
`α` maximizes `H` over `[0, 1]` and `H(α)` equals a single constant independent of time.

Then almost everywhere `φ > 0` forces `α = 1` and `φ < 0` forces `α = 0`. A singular arc is
any interval of nonnegative times containing two distinct points with `φ` zero throughout.
For `ℓ₀ = 0` there is no such arc. For `ℓ₀ < 0` every such arc has `p = √(E_M K)` and
`r = a` everywhere and `α = a` almost everywhere, where
`a = (E_M + √(K E_M)) / (E_M + 2 √(K E_M) + 1)`.

Source: [N. Giordano et al., *Dynamical Allocation of Cellular Resources as an Optimal Control
Problem: Novel Insights into Microbial Growth Strategies* (S3 Text, §§S3.1–S3.3, pp. 1–3,
(S3.1), (S3.3)–(S3.5); Methods, (22), p. 21)][giordano2016allocation]. This formulation
requires pointwise nontriviality, assumes Hamiltonian conservation almost everywhere and
keeps the negative multiplier unnormalized. -/
theorem_wanted singular_arcs_of_extremals
    (E_M K : ℝ) (hE : 0 < E_M) (hK : 0 < K)
    (α : ℝ → ℝ) (hα : AEMeasurable α (volume.restrict (Ici 0)))
    (hRange : ∀ t : ℝ, 0 ≤ t → α t ∈ Icc 0 1)
    (p₀ r₀ : ℝ) (hp₀ : 0 < p₀) (hr₀ : r₀ ∈ Ioo 0 1)
    (p r : ℝ → ℝ)
    (hSol : (selfReplicatorModel E_M K hE hK α hα hRange p₀ r₀ hp₀ hr₀).val p r
      (fun t => p t / (K + p t) * r t))
    (ℓ₀ : ℝ) (_hℓ₀ : ℓ₀ ≤ 0) (ℓp ℓr : ℝ → ℝ)
    (hAC : ∀ T : ℝ, 0 ≤ T →
      AbsolutelyContinuousOnInterval ℓp 0 T ∧ AbsolutelyContinuousOnInterval ℓr 0 T)
    (hne : ∀ t : ℝ, 0 ≤ t → (ℓp t, ℓr t, ℓ₀) ≠ (0, 0, 0)) :
    let q := fun t => p t / (K + p t)
    let φ := fun t => ℓr t * r t * q t
    let H := fun t v => ℓp t * E_M * (1 - r t) -
      r t * q t * (ℓp t * (1 + p t) + ℓr t * r t + ℓ₀) + v * φ t
    let singular := fun I : Set ℝ =>
      I ⊆ Ici 0 ∧ I.OrdConnected ∧ I.Nontrivial ∧ ∀ t ∈ I, φ t = 0
    let a := (E_M + Real.sqrt (K * E_M)) / (E_M + 2 * Real.sqrt (K * E_M) + 1)
    (∃ c : ℝ, ∀ᵐ t ∂(volume.restrict (Ici 0)),
      HasDerivWithinAt ℓp
        (r t * (K / (K + p t) ^ 2) * (ℓp t * (1 + p t) + ℓr t * (r t - α t) + ℓ₀) +
          r t * q t * ℓp t) (Ici 0) t ∧
      HasDerivWithinAt ℓr
        (ℓp t * E_M + q t * (ℓp t * (1 + p t) + ℓr t * (2 * r t - α t) + ℓ₀)) (Ici 0) t ∧
      IsMaxOn (H t) (Icc 0 1) (α t) ∧ H t (α t) = c) →
    (∀ᵐ t ∂(volume.restrict (Ici 0)), (0 < φ t → α t = 1) ∧ (φ t < 0 → α t = 0)) ∧
    (ℓ₀ = 0 → ¬ ∃ I, singular I) ∧
    (ℓ₀ < 0 → ∀ I, singular I →
      (∀ t ∈ I, p t = Real.sqrt (E_M * K) ∧ r t = a) ∧
      (∀ᵐ t ∂(volume.restrict I), α t = a))

end Biology.SelfReplicator
