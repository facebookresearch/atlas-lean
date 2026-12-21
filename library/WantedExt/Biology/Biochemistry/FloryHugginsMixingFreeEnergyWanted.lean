/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Flory–Huggins mixing free energy of a swollen network -/

namespace FloryHuggins

/-- **Flory–Huggins mixing free energy of a swollen network.** Let `v > 0` be the
solvent volume per molecule, `T > 0` the absolute temperature, `k > 0` Boltzmann's
constant, and `χ` a real, dimensionless interaction parameter. The positivity of `T` and `k` is
physical; the formulas are algebraically valid without it. All logarithms are natural. The energy
`W` is per unit dry polymer volume and is constrained only at positive solvent concentrations
`C` (number of molecules per unit dry polymer volume).

Molecular incompressibility gives the determinant of the deformation gradient from
the dry state directly as `J = 1 + v * C`. Then `J > 1` and the polymer volume
fraction `φ = 1 / J` lies in `(0, 1)`. The mixing energy is
`-(k * T / v) * (v * C * log (1 + 1 / (v * C)) + χ / (1 + v * C))`. This differs
from `(k * T / v) * ((J - 1) * log (1 - 1 / J) + χ * (1 - 1 / J))` by the additive
constant `-χ * k * T / v`. With molar `C` and `v`, use the molar gas constant for `k`.

The derivative of `W` with respect to `C`, holding `v`, `T`, `k` and `χ` fixed, is
the mixing contribution to the solvent chemical potential. It is
`k * T * (log (v * C / (1 + v * C)) + 1 / (1 + v * C) + χ / (1 + v * C)^2)`,
equivalently `k * T * (log (1 - φ) + φ + χ * φ^2)`.

Sources: W. Hong, X. Zhao, J. Zhou and Z. Suo, *A theory of coupled diffusion and large
deformation in polymeric gels*, §3, Eqs. (16), (20), (22) and (24),
https://doi.org/10.1016/j.jmps.2007.11.010; S. Kolle et al., *On the mechanism of marine
fouling-prevention performance of oil-containing silicone elastomers*, Results,
“Applying Flory–Rehner theory to PDMS gel swelling”, https://doi.org/10.1038/s41598-022-15553-4. -/
public def_wanted mixingFreeEnergy (v T k χ : ℝ) (hv : 0 < v) (_hT : 0 < T) (_hk : 0 < k) :
    { W : ℝ → ℝ // ∀ C > 0,
      let J := 1 + v * C
      let φ := 1 / J
      let μ := k * T * (Real.log (v * C / (1 + v * C)) + 1 / (1 + v * C) +
        χ / (1 + v * C) ^ 2)
      1 < J ∧ φ ∈ Set.Ioo 0 1 ∧
      W C = -(k * T / v) * (v * C * Real.log (1 + 1 / (v * C)) + χ / (1 + v * C)) ∧
      W C = k * T / v * ((J - 1) * Real.log (1 - 1 / J) + χ * (1 - 1 / J)) -
        χ * k * T / v ∧
      HasDerivAt W μ C ∧ μ = k * T * (Real.log (1 - φ) + φ + χ * φ ^ 2) }

end FloryHuggins
