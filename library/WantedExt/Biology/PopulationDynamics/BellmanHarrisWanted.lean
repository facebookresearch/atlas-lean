/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationDynamics.BellmanHarris
public import Mathlib.Probability.Moments.Variance

/-!
# Limits for the generation numbers of a Bellman–Harris population

The two limits live on the same tree. The extra randomness for the label experiment is
introduced only in the last conclusion.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory SevastyanovTree Set
open scoped ENNReal Topology

namespace BellmanHarris

/-- **Generation and population limits.** Start with one newborn at time zero. Each individual
has an independent positive finite lifetime of law `L` and, independently, produces a number
of children of law `N` at death. Assume `L` is not concentrated on any translated lattice,
`h = E[N] > 1`, `v = E[N(N-1)]` is finite, and `α > 0` solves `h E[exp(-αL)] = 1`.
Put `m = E[L exp(-αL)]`, `c = (h-1)/(h²αm)`, `α' = 1/(h²m)` and `q = E[exp(-2αL)]`.

Almost surely the living set is finite at every nonnegative time. Write `Z(t)` for its size
and `G(t)` for the sum of the numbers of strict ancestors of its members. At each `t > 0`,
`X(t) = Z(t) exp(-αt)` and `Y(t) = G(t)/(c h α' t exp(αt))` are square integrable.
As real time tends to infinity, `X(t)` tends almost surely and in `L²` to `c WZ`, with
`E[WZ] = 1`, and `Y(t)` tends in `L²` to a nonnegative `WG` of mean one and variance
`((v+h)q-1)/(1-hq) > 0`. The limits `WZ` and `WG` are measurable, square integrable and equal
almost surely.

If the mean square error of `Y(t)` relative to `WZ` is integrable over positive time, then
`Y(t)` tends to `WZ` almost surely. If also `E[N²]` is finite, almost surely on survival
`G(t)/(t Z(t))` tends to `h α'`. Give each birth an independent uniform mark, independent of
the tree. At loss probability `p`, the founder is labelled and a child inherits its parent's
label unless its mark is below `p`; loss is permanent. Use the same marks as `p` varies.
Almost surely, if for all sufficiently small positive `p` the labelled count `Z⁺(t)` has
positive lower limit (equivalently, is eventually positive), the time limit of
`log(Z⁺(t)/Z(t))/(p t)` exists for all such sufficiently small `p` and tends to `-h α'`
as `p` decreases to zero. Real division by zero and `log 0` are zero; the survival conditions
keep these conventions out of the limiting ratios.

Source: ATLAS, *Almost-sure convergence of the average generation of a Bellman–Harris process*,
setting and all three theorem paragraphs. The page credits Gianfelice Meli, Tom S. Weber and
Ken R. Duffy, *Sample path properties of the average generation of a Bellman–Harris process*,
Journal of Mathematical Biology 79 (2019), 673–704, doi:10.1007/s00285-019-01373-0,
numbering of arXiv:1807.07031, Section 3, Proposition 2, Theorems 2–4 and Corollary 3
(not read; unverified). -/
theorem_wanted average_generation_limits (L : Measure (Ioi (0 : ℝ))) [IsProbabilityMeasure L]
    (N : Measure ℕ) [IsProbabilityMeasure N] (α : ℝ)
    (hnl : ∀ a d : ℝ, 0 < d → ¬ ∀ᵐ u ∂L, ∃ k : ℤ, u.val = a + k * d)
    (hsuper : 1 < ∫ n, (n : ℝ) ∂N)
    (hv : Integrable (fun n : ℕ ↦ (n : ℝ) * (n - 1 : ℝ)) N)
    (hα : 0 < α)
    (hroot : (∫ n, (n : ℝ) ∂N) * (∫ u, Real.exp (-α * u.val) ∂L) = 1) :
    let P := treeLaw (L.prod N)
    let h := ∫ n, (n : ℝ) ∂N
    let v := ∫ n, (n : ℝ) * (n - 1 : ℝ) ∂N
    let m := ∫ u, u.val * Real.exp (-α * u.val) ∂L
    let q := ∫ u, Real.exp (-2 * α * u.val) ∂L
    let c := (h - 1) / (h ^ 2 * α * m)
    let α' := 1 / (h ^ 2 * m)
    let X := fun (t : ℝ) (ω : Marks) ↦ population ω t * Real.exp (-α * t)
    let Y := fun (t : ℝ) (ω : Marks) ↦ totalGeneration ω t / (c * h * α' * t * Real.exp (α * t))
    (∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (edges ω t .pendant).Finite) ∧
      ∃ WZ WG : Marks → ℝ, Measurable WZ ∧ Measurable WG ∧ MemLp WZ 2 P ∧ MemLp WG 2 P ∧
        (∀ t : ℝ, 0 < t → MemLp (X t) 2 P ∧ MemLp (Y t) 2 P) ∧
        (∀ᵐ ω ∂P, Tendsto (fun t ↦ X t ω) atTop (𝓝 (c * WZ ω))) ∧
        Tendsto (fun t ↦ eLpNorm (fun ω ↦ X t ω - c * WZ ω) 2 P) atTop (𝓝 0) ∧
        (∫ ω, WZ ω ∂P) = 1 ∧
        Tendsto (fun t ↦ eLpNorm (Y t - WG) 2 P) atTop (𝓝 0) ∧
        (∀ᵐ ω ∂P, 0 ≤ WG ω) ∧ (∫ ω, WG ω ∂P) = 1 ∧
        Var[WG; P] = ((v + h) * q - 1) / (1 - h * q) ∧ 0 < Var[WG; P] ∧
        WG =ᵐ[P] WZ ∧
        ((∫⁻ t in Ioi (0 : ℝ), ∫⁻ ω, ENNReal.ofReal ((Y t ω - WZ ω) ^ 2) ∂P) < ⊤ →
          (∀ᵐ ω ∂P, Tendsto (fun t ↦ Y t ω) atTop (𝓝 (WZ ω))) ∧
          (Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) N →
            (∀ᵐ ω ∂P, survives ω →
              Tendsto (fun t ↦ totalGeneration ω t / (t * population ω t)) atTop (𝓝 (h * α'))) ∧
            let Q := Measure.infinitePi (fun _ : List ℕ ↦ (volume : Measure unitInterval))
            ∀ᵐ x ∂P.prod Q,
              (∀ᶠ p in 𝓝[>] (0 : ℝ), ∀ᶠ t in atTop, 0 < labelledPopulation x.1 x.2 p t) →
              ∃ r : ℝ → ℝ, (∀ᶠ p in 𝓝[>] (0 : ℝ),
                Tendsto (fun t ↦ Real.log (labelledPopulation x.1 x.2 p t / population x.1 t) /
                  (p * t)) atTop (𝓝 (r p))) ∧ Tendsto r (𝓝[>] 0) (𝓝 (-(h * α')))))

end BellmanHarris
