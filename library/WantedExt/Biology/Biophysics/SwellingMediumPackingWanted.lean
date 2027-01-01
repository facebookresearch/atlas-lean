/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Biophysics.SwellingMediumPacking

/-!
# Packing equilibrium of an incompressible swelling medium under confinement

Statements about the minimisation problem of `Domains.Biology.Biophysics.SwellingMediumPacking`
under its `Assumptions`:

* `exists_unique_threshold`: there is a unique threshold `U_N` for which the sublevel set holds
  exactly `N` particles;
* `saturated_isMinimizer`: the saturated packing state of the threshold `U_N` minimises the
  confinement energy;
* `minimizer_ae_eq`: every minimiser equals it almost everywhere, so the minimiser is unique.

The bang-bang property (`n τ = 1` or `n = 0` almost everywhere) of every minimiser follows from
`minimizer_ae_eq` and `bangBang_of_ae_eq_saturated`, proved in the `Domains` module.

## References

* P. Degond, M. A. Ferreira, S. Merino-Aceituno and M. Nahon, *A new continuum theory for
  incompressible swelling materials*, Multiscale Modeling & Simulation 18 (2020); preprint
  arXiv:1707.02166v2, whose numbering is used: Section 3, Theorem 3.1 and Lemma 3.2.
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.SwellingMediumPackingWanted

open MeasureTheory
open scoped ENNReal
open Domains.Biology.Biophysics.SwellingMediumPacking

variable {d : ℕ}

/-- **The threshold.** Under the assumptions, there is a unique `U_N` with `P(U_N) = N`, where
`P(u) = ∫_{W ≤ u} τ⁻¹` is the number of particles of the packed sublevel set.

Source: Degond et al. (2020), Theorem 3.1 (the solution `U_N` of `P(U_N) = N`). -/
theorem_wanted exists_unique_threshold {W τ : EuclideanSpace ℝ (Fin d) → ℝ} {N : ℝ}
    (h : Assumptions W τ N) : ∃! U : ℝ, sublevelMass W τ U = ENNReal.ofReal N

/-- **The saturated packing state minimises the confinement energy.** Under the assumptions, if
`P(U) = N` then the saturated packing state `τ⁻¹ 1_{W ≤ U}` minimises `∫ W n` among the admissible
densities.

Source: Degond et al. (2020), Theorem 3.1. -/
theorem_wanted saturated_isMinimizer {W τ : EuclideanSpace ℝ (Fin d) → ℝ} {N U : ℝ}
    (h : Assumptions W τ N) (hU : sublevelMass W τ U = ENNReal.ofReal N)
    (m : EuclideanSpace ℝ (Fin d) → ℝ) (hm : IsFeasible τ N m) :
    energy W (saturated W τ U) ≤ energy W m

/-- **The minimiser is unique.** Under the assumptions, if `P(U) = N` then every admissible density
that minimises the confinement energy equals the saturated packing state of the threshold `U`
almost everywhere.

Source: Degond et al. (2020), Theorem 3.1 and Lemma 3.2. -/
theorem_wanted minimizer_ae_eq {W τ : EuclideanSpace ℝ (Fin d) → ℝ} {N U : ℝ}
    (h : Assumptions W τ N) (hU : sublevelMass W τ U = ENNReal.ofReal N)
    (n : EuclideanSpace ℝ (Fin d) → ℝ) (hn : IsFeasible τ N n)
    (hmin : ∀ m, IsFeasible τ N m → energy W n ≤ energy W m) :
    n =ᵐ[volume] saturated W τ U

end WantedExt.Biology.Biophysics.SwellingMediumPackingWanted
