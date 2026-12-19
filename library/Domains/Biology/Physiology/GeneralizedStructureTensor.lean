/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.Basic

/-! # Generalized structure tensor of a dispersed fibre family

The generalized structure tensor
`WantedExt.Biology.GeneralizedStructureTensorWanted.generalizedStructureTensor` of a dispersed
collagen fibre family, and its dispersion parameter
`WantedExt.Biology.GeneralizedStructureTensorWanted.dispersionParameter`, bundled with the tensor
formula. The declarations keep the full names under which they were stated with the wanted
definition, so their pages stay linked.
-/

@[expose] public section

namespace WantedExt.Biology.GeneralizedStructureTensorWanted

open MeasureTheory intervalIntegral

@[nolint docBlame]
noncomputable def dispersionParameter (ρ : ℝ → ℝ) : ℝ :=
  (1 / 4) * ∫ Θ in 0..Real.pi, ρ Θ * (Real.sin Θ) ^ 3

/-- The generalized structure tensor of a dispersed fibre family with mean direction `a₀`
(a unit vector in `Fin 3 → ℝ`) and orientation density `ρ : ℝ → ℝ`: with the dispersion
parameter `κ = dispersionParameter ρ = (1 / 4) * ∫ Θ in 0..π, ρ Θ * (sin Θ)^3`, the tensor is
`H = κ • 1 + (1 - 3 * κ) • Matrix.vecMulVec a₀ a₀`. The density satisfies `0 ≤ ρ Θ` on
`[0, π]` and the normalization `∫ Θ in 0..π, ρ Θ * sin Θ = 2`; `ρ` is interval integrable on
`[0, π]` as the source calls it integrable, and integrability of the weighted integrands
`ρ Θ * sin Θ` and `ρ Θ * (sin Θ)^3` follows since the sine factors are bounded.
The source also requires its density $\rho(\mathbf{M})$ of fibre orientations $\mathbf{M}$ to obey
the symmetry requirement $\rho(\mathbf{M}) \equiv \rho(-\mathbf{M})$ (Section 3.4, before equation
(3.13)); this definition does not assume it.

Source: T. C. Gasser, R. W. Ogden and G. A. Holzapfel, "Hyperelastic modelling of arterial
layers with distributed collagen fibre orientations", Journal of the Royal Society Interface 3
(2006), 15–35, https://doi.org/10.1098/rsif.2005.0073, Section 4.1, pp. 24–25, equations (4.1)
and (4.2). -/
@[nolint unusedArguments]
noncomputable def generalizedStructureTensor
    (a₀ : Fin 3 → ℝ) (ρ : ℝ → ℝ)
    (ha : ∑ i, a₀ i ^ 2 = 1)
    (hρ_nonneg : ∀ Θ ∈ Set.Icc 0 Real.pi, 0 ≤ ρ Θ)
    (hρ_int : IntervalIntegrable ρ volume 0 Real.pi)
    (hρ_norm : ∫ Θ in 0..Real.pi, ρ Θ * Real.sin Θ = 2) :
    { H : Matrix (Fin 3) (Fin 3) ℝ //
      H = dispersionParameter ρ • 1 +
        (1 - 3 * dispersionParameter ρ) • Matrix.vecMulVec a₀ a₀ } :=
  ⟨_, rfl⟩

end WantedExt.Biology.GeneralizedStructureTensorWanted
