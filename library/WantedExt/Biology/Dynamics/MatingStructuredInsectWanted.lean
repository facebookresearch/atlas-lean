/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.ConsumerResourceInvasion
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Dynamics.Flow
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Basic offspring number of a mating-structured insect pest model

The four coordinates are immatures `I`, unmated females `Y`, mated females `F` and males `M`.
The male-abundance system uses `Y` as the pool available for mating throughout the orthant.
The full system uses `min Y (γ M)`, including at `Y = 0`.
-/

public section

namespace WantedExt.Biology.Dynamics.MatingStructuredInsect

open Filter Set Topology
open scoped Manifold NNReal
open Domains.Biology.Ecology.ConsumerResourceInvasion
  (IsLocallyAsymptoticallyStableOn IsLyapunovStableOn)
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix (R0)

/-- **Offspring threshold.** The ATLAS page attributes the following claims to Anguelov,
Dufourd and Dumont. All parameters are positive, with female fraction `r < 1`. On the closed
nonnegative orthant in coordinates `(I, Y, F, M)`, consider
`I' = b(1 - I/K)F - (νI + μI)I`, `Y' = r νI I - νY A + δ F - μY Y`,
`F' = νY A - (δ + μF)F`, `M' = (1 - r)νI I - μM M`. Take `A = Y` for male abundance and
`A = min(Y, γ M)` for the full model, so the fields agree when `Y < γ M`.

For male abundance, `D = (νY + μY)(δ + μF) - δ νY = νY μF + μY(δ + μF) > 0` and
`N₀ = b r νI νY / ((νI + μI) D)` is the spectral radius of the next-generation matrix at
zero for `(I, Y, F)`, counting only births into `I` as new individuals. The field has
nonnegative off-diagonal Jacobian entries for `I ≤ K`. Its solutions form a continuous
semiflow on the orthant, agreeing with every solution from the same point on each finite
forward interval. Zero is an equilibrium. For `N₀ ≤ 1` it is globally asymptotically stable.
For `N₀ > 1` it is unstable, and the unique strictly positive equilibrium is
`E = (1 - 1/N₀) K (1, r νI (δ + μF)/D, r νI νY/D, (1 - r)νI/μM)`.
This equilibrium is globally asymptotically stable off the axis `I = Y = F = 0`.
Global asymptotic stability means Lyapunov stability and convergence of every forward
solution from the indicated set.

For `N₀ > 1` and `Y < γ M` at `E`, the full model has exactly two equilibria in the orthant:
zero is unstable and `E` is locally asymptotically stable. Here instability means failure of
Lyapunov stability relative to the orthant; local asymptotic stability includes Lyapunov
stability and existence and convergence of forward solutions from sufficiently close states.

Source: [R. Anguelov, C. Dufourd and Y. Dumont, *Mathematical model for pest-insect control
using mating disruption and trapping* (§2, Theorems 1 and 3, and Appendix A)
(not read; unverified)][anguelov2016mating]. -/
theorem_wanted basicOffspringNumber_threshold (b K νI r γ νY δ μI μY μF μM : ℝ)
    (hb : 0 < b) (hK : 0 < K) (hνI : 0 < νI) (hr : r ∈ Ioo 0 1) (hγ : 0 < γ)
    (hνY : 0 < νY) (hδ : 0 < δ) (hμI : 0 < μI) (hμY : 0 < μY) (hμF : 0 < μF)
    (hμM : 0 < μM) :
    let field (available : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) :=
      let mating := νY * available (x 1) (x 3)
      ![b * (1 - x 0 / K) * x 2 - (νI + μI) * x 0,
        r * νI * x 0 - mating + δ * x 2 - μY * x 1,
        mating - (δ + μF) * x 2,
        (1 - r) * νI * x 0 - μM * x 3]
    let abundant := field fun Y _ => Y
    let full := field fun Y M => min Y (γ * M)
    let cone := Ici (0 : Fin 4 → ℝ)
    let basin := {x ∈ cone | ¬ (x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0)}
    let solution (u : ℝ → Fin 4 → ℝ) (s : Set ℝ) :=
      IsMIntegralCurveOn (I := 𝓘(ℝ, Fin 4 → ℝ)) u abundant s
    let globallyStable (S : Set (Fin 4 → ℝ)) (q : Fin 4 → ℝ) :=
      IsLyapunovStableOn abundant S q ∧
        ∀ u, solution u (Ici 0) → u 0 ∈ S → Tendsto u atTop (𝓝 q)
    let B := !![0, 0, b; 0, 0, 0; 0, 0, 0]
    let V := !![νI + μI, 0, 0; -(r * νI), νY + μY, -δ; 0, -νY, δ + μF]
    let D := (νY + μY) * (δ + μF) - δ * νY
    let N₀ := b * r * νI * νY / ((νI + μI) * D)
    let Istar := (1 - 1 / N₀) * K
    let E := ![Istar, r * νI * (δ + μF) / D * Istar, r * νI * νY / D * Istar,
      (1 - r) * νI / μM * Istar]
    D = νY * μF + μY * (δ + μF) ∧ 0 < D ∧ R0 B V = N₀ ∧
      (∀ x ∈ cone, x 1 < γ * x 3 → full x = abundant x) ∧
      (∀ x : Fin 4 → ℝ, x 0 ≤ K → ∀ i j : Fin 4, i ≠ j →
        0 ≤ fderiv ℝ abundant x (Pi.single j 1) i) ∧
      (∃ Φ : Flow ℝ≥0 cone, ∀ x : cone,
        let orbit := fun t : ℝ => (Φ t.toNNReal x).val
        solution orbit (Ici 0) ∧ ∀ T > 0, ∀ u, solution u (Icc 0 T) →
          u 0 = x.val → EqOn u orbit (Icc 0 T)) ∧
      abundant 0 = 0 ∧
      (N₀ ≤ 1 → globallyStable cone 0) ∧
      (1 < N₀ → ¬ IsLyapunovStableOn abundant cone 0 ∧
        (∀ i, 0 < E i) ∧ abundant E = 0 ∧
        (∀ x, (∀ i, 0 < x i) → abundant x = 0 → x = E) ∧ globallyStable basin E ∧
        (E 1 < γ * E 3 → (∀ x ∈ cone, full x = 0 ↔ x = 0 ∨ x = E) ∧
          ¬ IsLyapunovStableOn full cone 0 ∧ IsLocallyAsymptoticallyStableOn full cone E))

end WantedExt.Biology.Dynamics.MatingStructuredInsect
