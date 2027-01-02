/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.Biophysics.JarzynskiEqualityWanted

/-! # Jarzynski equality for the isolated system -/

@[expose] public section

namespace WantedExt.Biology.JarzynskiEqualityIsolatedWanted

open MeasureTheory WantedExt.Biology.Biophysics.JarzynskiEqualityWanted

/-- **Jarzynski equality for the isolated system.** On `ℝ^d × ℝ^d`, for any natural number `d`,
assume joint `C²` regularity of `H`, positive inverse temperature `β` and switching time `t_s`,
a flow of the switched Hamiltonian system on `[0, t_s]` starting at each initial point with
surjective time slices, and integrable endpoint Boltzmann factors (`Hypotheses`). With
`Z_λ = partitionFunction H β λ` and `F_λ = -β⁻¹ ln Z_λ` for `λ ∈ {0, 1}`, set
`ΔF = F_1 - F_0` and let `W = work H t_s φ` be the trajectory work. Then `Z_0 > 0`, `Z_1 > 0` and
`∫ Z_0⁻¹ exp(-β H_0(z₀)) exp(-β W(z₀)) dz₀ = Z_1 / Z_0 = exp(-β ΔF)`, where
`ΔF = -β⁻¹ ln Z_1 + β⁻¹ ln Z_0`. All phase-space integrals use Lebesgue measure.

Source: C. Jarzynski, "Nonequilibrium equality for free energy differences", Physical Review
Letters 78 (1997), 2690–2693; arXiv:cond-mat/9610209v1, Eqs. (2a), (3), and (6)–(8). -/
public theorem_wanted jarzynski_equality_isolated {d : ℕ} (H : ℝ → PhaseSpace d → ℝ)
    (β ts : ℝ) (φ : ℝ → PhaseSpace d → PhaseSpace d) (h : Hypotheses H β ts φ) :
    let Z₀ := partitionFunction H β 0
    let Z₁ := partitionFunction H β 1
    let F := fun l : ℝ => -β⁻¹ * Real.log (partitionFunction H β l)
    let ΔF := F 1 - F 0
    0 < Z₀ ∧ 0 < Z₁ ∧
      (∫ z₀ : PhaseSpace d,
        Z₀⁻¹ * Real.exp (-β * H 0 z₀) * Real.exp (-β * work H ts φ z₀)) = Z₁ / Z₀ ∧
      Z₁ / Z₀ = Real.exp (-β * ΔF) ∧
      ΔF = -β⁻¹ * Real.log Z₁ + β⁻¹ * Real.log Z₀

end WantedExt.Biology.JarzynskiEqualityIsolatedWanted
