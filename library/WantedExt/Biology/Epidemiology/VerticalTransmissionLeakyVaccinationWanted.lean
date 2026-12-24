/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.VerticalTransmissionLeakyVaccination

/-!
# Global stability in the mumps model with vertical transmission and leaky vaccination

The SVEIL model, its feasible region `Ω`, the disease-free equilibrium `P₀`, the threshold
theorem (Theorem 1) and the unique endemic equilibrium for `R₀ > 1` (Proposition 1) are in
`Domains.Biology.Epidemiology.VerticalTransmissionLeakyVaccination`. Theorem 2 below concerns
the global asymptotic stability of `P₀` in `Ω` for `R₀ ≤ 1`. Theorem 3, on global stability of
the endemic equilibrium, is proved in
`Domains.Biology.Epidemiology.VerticalTransmissionLeakyVaccinationEndemicGloballyStable`.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.VerticalTransmissionLeakyVaccinationWanted

open Filter Topology
open Domains.Biology.Epidemiology.VerticalTransmissionLeakyVaccination

/-- **Theorem 2, global stability of the disease-free equilibrium.** For admissible parameters with
`R₀ ≤ 1`, the disease-free equilibrium `P₀` is stable for forward solutions in `Ω` (for every
`η > 0` there is `δ > 0` such that a forward solution starting in `Ω` within `δ` of `P₀` stays
within `η` of `P₀`), and every forward solution starting in `Ω` tends to `P₀`.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 3, Theorem 2 and
Appendix B. -/
theorem_wanted dfe_globallyStable {p : Params} (hp : p.IsAdmissible) (hR : R0 p ≤ 1) :
    (∀ η > 0, ∃ δ > 0, ∀ x : ℝ → State, IsSolution p x → x 0 ∈ feasible →
      ‖x 0 - dfe p‖ < δ → ∀ t, 0 ≤ t → ‖x t - dfe p‖ < η) ∧
    ∀ x : ℝ → State, IsSolution p x → x 0 ∈ feasible → Tendsto x atTop (𝓝 (dfe p))

end WantedExt.Biology.Epidemiology.VerticalTransmissionLeakyVaccinationWanted
