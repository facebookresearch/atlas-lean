/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.HeterogeneousDiffusionSEIR

/-!
# Well-posedness and mobility control for heterogeneous-diffusion SEIR

Source: P. Colli, G. Gilardi and G. Marinoschi, *Global Solution and Optimal Control of an
Epidemic Propagation with a Heterogeneous Diffusion*, Applied Mathematics & Optimization 89
(2024), 28, arXiv:2308.08251v2, §§2 and 4. The state equations and adjoint use the zero-flux
variational formulation. State equality is equality of `L²` traces, not of representatives.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal
open Domains.Biology.Epidemiology.HeterogeneousDiffusionSEIR
open MathlibExt.Analysis.PDE.CylinderSobolev (cylinder)
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

namespace WantedExt.Biology.Epidemiology.HeterogeneousDiffusionSEIRWanted

/-- Colli, Gilardi and Marinoschi, arXiv:2308.08251v2.
Theorem 2.2 and estimate (2.18). Let `Ω` be a smooth bounded domain of dimension at most three and
`T > 0` (`Region.Admissible`), let the structural bounds and the constant rates be positive
(`Bounds.Admissible`, `Rates.Admissible`), and let the initial profiles be bounded and nonnegative
(`AdmissibleInitial`). For all transmission and immunity-loss coefficients within the bounds
(`Reactions.Admissible`) and all diffusivities within the elliptic interval
(`AdmissibleDiffusivity`), there exists a nonnegative, essentially bounded weak solution whose sum
of energy and essential-supremum norms is at most a positive constant. This constant is uniform over
these variable coefficients at fixed domain, time, structural bounds, constant rates, and initial
profiles. -/
theorem_wanted exists_bounded_weak_solution {d : ℕ} (D : Region d) (hD : D.Admissible)
    (b : Bounds) (hb : b.Admissible) (r : Rates) (hr : r.Admissible)
    (initial : Compartment → E d → ℝ) (hinit : AdmissibleInitial D initial) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (β : Reactions d) (κ : Diffusivity d),
      β.Admissible D b → AdmissibleDiffusivity κ D b →
      ∃ u g, IsWeakSolution D r β κ initial u g ∧ energyNorm D u + supremumNorm D u ≤ C

/-- Colli, Gilardi and Marinoschi, arXiv:2308.08251v2.
Theorem 2.3, under (2.19). Let `Ω` be a smooth bounded domain of dimension at most three and `T > 0`
(`Region.Admissible`), let the structural bounds and the constant rates be positive
(`Bounds.Admissible`, `Rates.Admissible`), and let the initial profiles be bounded and nonnegative
(`AdmissibleInitial`). Let the variable coefficients be within the bounds (`Reactions.Admissible`)
and the diffusivities within the elliptic interval (`AdmissibleDiffusivity`). When all four
diffusivities coincide almost everywhere with a function of total density alone, there exists a
bounded, nonnegative energy-class weak solution, unique as a continuous `L²` path within that
class. -/
theorem_wanted unique_state_common_diffusivity {d : ℕ} (D : Region d) (hD : D.Admissible)
    (b : Bounds) (hb : b.Admissible) (r : Rates) (hr : r.Admissible)
    (initial : Compartment → E d → ℝ) (hinit : AdmissibleInitial D initial)
    (β : Reactions d) (hβ : β.Admissible D b) (κ : Diffusivity d)
    (hκ : AdmissibleDiffusivity κ D b)
    (hcommon : ∃ k : ℝ → ℝ, ∀ᵐ q ∂volume.restrict D.box, ∀ c n, κ c q n = k n) :
    ∃ u g, IsWeakSolution D r β κ initial u g ∧
      ∀ v gv, IsWeakSolution D r β κ initial v gv → SameState D u v

/-- Colli, Gilardi and Marinoschi, arXiv:2308.08251v2.
Theorem 2.4, (2.20)–(2.21) and (2.28). Let `Ω` be a smooth bounded domain of dimension at most three
and `T > 0` (`Region.Admissible`), let the structural bounds and the constant rates be positive
(`Bounds.Admissible`, `Rates.Admissible`), and let the initial profiles be bounded and nonnegative
(`AdmissibleInitial`). Let the variable coefficients be within the bounds (`Reactions.Admissible`)
and both transmission coefficients Lipschitz in total density. For each density-independent
diffusivity within the elliptic interval (`AdmissibleDiffusivity`) there exists a bounded,
nonnegative energy-class weak solution, unique in that class as a continuous `L²` path. For two such
diffusivities with the same other coefficients and data, the energy norm of the difference of the
states is at most `C ∑_c ‖κ₁,c - κ₂,c‖_{L∞(Q)}`. This energy norm sums, over compartments, the
`L²(0,T;H¹)` norm, the supremum over time of the spatial `L²` norm, and the `L²(0,T;(H¹)′)` norm of
the time derivative, with no `L∞(Q)` term. The positive `C` is uniform at fixed domain, time,
initial data, constant rates, structural bounds, and density Lipschitz constant. -/
theorem_wanted unique_state_and_continuous_mobility {d : ℕ} (D : Region d) (hD : D.Admissible)
    (b : Bounds) (hb : b.Admissible) (r : Rates) (hr : r.Admissible)
    (initial : Compartment → E d → ℝ) (hinit : AdmissibleInitial D initial)
    (L : ℝ) (hL : 0 < L) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ β : Reactions d, β.Admissible D b → β.LipschitzInDensity D L →
      (∀ κ : Mobility d, AdmissibleDiffusivity (constantInDensity κ) D b →
        ∃ u gu, IsWeakSolution D r β (constantInDensity κ) initial u gu ∧
          ∀ v gv, IsWeakSolution D r β (constantInDensity κ) initial v gv → SameState D u v) ∧
      ∀ (κ₁ κ₂ : Mobility d) u₁ g₁ u₂ g₂,
        AdmissibleDiffusivity (constantInDensity κ₁) D b →
        AdmissibleDiffusivity (constantInDensity κ₂) D b →
        IsWeakSolution D r β (constantInDensity κ₁) initial u₁ g₁ →
        IsWeakSolution D r β (constantInDensity κ₂) initial u₂ g₂ →
        energyNorm D (fun c t x => u₁ c t x - u₂ c t x) ≤
          (C : ℝ≥0∞) * ∑ c, eLpNorm (κ₁ c - κ₂ c) ⊤ (volume.restrict D.box)

/-- Colli, Gilardi and Marinoschi, arXiv:2308.08251v2.
Theorems 4.1 and 4.3. Let `Ω` be a smooth bounded domain of dimension at most three and `T > 0`
(`Region.Admissible`), let the structural bounds and the constant rates be positive
(`Bounds.Admissible`, `Rates.Admissible`), and let the initial profiles be bounded and nonnegative
(`AdmissibleInitial`). Let the variable coefficients be within the bounds (`Reactions.Admissible`),
the transmission coefficients Lipschitz in density with Carathéodory density derivatives, and the
target a measurable subset of `Ω`. Let the density-independent diffusion be constant on each of
finitely many disjoint measurable cells `Ω_j` of positive volume that cover `Ω`, with values in a
finite product of intervals inside the elliptic interval (`ControlCells.Admissible`), and let
`α > 0` be the weight of the mobility cost. Then the quadratic cost attains its minimum. Every
minimizer admits the backward adjoint (4.35)–(4.39) with zero terminal trace. Its coefficient in
compartment `c` and cell `j` is the projection onto the allowed interval of `1 / α` times
`∫_{Q_j} ∇u_c · ∇p_c / (|Ω_j| T)`, as in (4.42)–(4.46), where `p` is the adjoint. -/
theorem_wanted exists_optimal_mobility_and_adjoint {d m : ℕ}
    (D : Region d) (hD : D.Admissible) (b : Bounds) (hb : b.Admissible)
    (r : Rates) (hr : r.Admissible) (initial : Compartment → E d → ℝ)
    (hinit : AdmissibleInitial D initial) (β : Reactions d) (hβ : β.Admissible D b)
    (L : ℝ) (hL : 0 < L) (hlip : β.LipschitzInDensity D L)
    (bi' be' : TimePoint d → ℝ → ℝ)
    (hbi' : IsDensityDerivative D β.betaInfectious bi')
    (hbe' : IsDensityDerivative D β.betaExposed be')
    (cells : ControlCells d m) (hcells : cells.Admissible D b)
    (target : Set (E d)) (htarget : MeasurableSet target) (hsubset : target ⊆ D.space)
    (α : ℝ) (hα : 0 < α) :
    let feasible := fun a u g => cells.Feasible a ∧
      IsWeakSolution D r β (constantInDensity (cells.mobility a)) initial u g
    let optimal := fun a u g => feasible a u g ∧
      ∀ a' u' g', feasible a' u' g' →
        objective D target α (cells.mobility a) u ≤ objective D target α (cells.mobility a') u'
    (∃ a u g, optimal a u g) ∧
    ∀ a u g, optimal a u g →
      ∃ adj gAdj, IsAdjoint D r β bi' be' (cells.mobility a) target u adj gAdj ∧
        ∀ c j,
          let mean := (∫ q in cylinder D.finalTime (cells.cell j),
            ∑ k, g c k q.1 q.2 * gAdj c k q.1 q.2) /
              ((volume (cells.cell j)).toReal * D.finalTime)
          a c j = max (cells.lower c j) (min (cells.upper c j) (mean / α))

end WantedExt.Biology.Epidemiology.HeterogeneousDiffusionSEIRWanted
