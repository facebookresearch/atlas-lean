/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.TwoPopulationFreeBoundary

/-!
# Travelling waves of a two-population free-boundary cell-mechanics model

Statements about the free-boundary problem of
`Domains.Biology.CancerGenomics.TwoPopulationFreeBoundary` under the corrected `Assumptions`:

* `exists_solution`: existence of a solution on `[0, T]` for every `T > 0` and compatible initial
  data, if the derivatives of the diffusion coefficients stay bounded near the equilibrium densities
  (a modification of Theorem 3.3);
* `exists_travelingWave`: for every mass `M > 0` of population `B` there are a speed `c > 0`, a
  width `ℓ > 0` and a travelling wave with `ρ_A → ρ^M` at `-∞`, with the monotonicity and the
  bounds on the densities, and the sign of the density jump at the interface when `F_A = F_B`
  (a modification of Theorem 4.1).

## Corrections of the source

* The condition `F_l ∈ H¹(0, ∞)` of Assumption 3.1 (i) is dropped: it contradicts the lower bound
  `D_l ≥ d_l > 0` on `(ρ_l^eq, ∞)` and neither proof uses it.
* `F_l'(1/ρ) = 0` is required for `ρ < ρ_l^eq` only: a derivative has no jump discontinuity, so it
  cannot vanish at `ρ_l^eq` while `D_l ≥ d_l > 0` above it.
* Assumption 3.1 (iii) is printed with `G' < 0` on `(0, ρ^M]`, which is incompatible with
  `G ∈ C³(ℝ)` and `G = 0` on `[ρ^M, ∞)` (they force `G'(ρ^M) = 0`); the open interval `(0, ρ^M)`
  is used.
* `exists_solution` assumes in addition that `D_l'` is bounded on `(ρ_l^eq, R]` for every `R`.
  Assumption 3.1 bounds `D_l` there, but not its derivative, and then a solution with
  `∂ₜρ_l, ∂ₓ²ρ_l ∈ L²` need not exist: the equation makes `D_l'(ρ_l) (∂ₓρ_l)²` square integrable,
  which fails for the force `F(1/ρ) = ∫₀^{(ρ-1)₊} (2 + sin(v⁻²)) dv` and an initial density `ρ_B⁰`
  equal to `1 + x²` near an interior point.

## References

* T. Lorenzi, P. J. Murray and M. Ptashnyk, *From individual-based mechanical models of
  multicellular systems to free-boundary problems*, Interfaces and Free Boundaries 22 (2020),
  205–244, <https://doi.org/10.4171/ifb/439>; preprint arXiv:1903.06590v2 (January 2020, before
  publication), whose numbering is used: Assumption 3.1, Definition 3.2, Theorem 3.3 and
  Theorem 4.1.
-/

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.TwoPopulationFreeBoundaryWanted

open Set
open Domains.Biology.CancerGenomics.TwoPopulationFreeBoundary

/-- **Modified existence target.** Use the corrected force and growth hypotheses `Assumptions`:
no global `H¹` condition on the forces, `F_l'(1/ρ) = 0` required only for `0 < ρ < ρ_l^eq`, and
`G' < 0` required only on `(0, ρ^M)`. For every `R`, assume separately that `D_A'` is bounded
on `(ρ_A^eq, R]` and `D_B'` on `(ρ_B^eq, R]`. For every `T > 0`, take `s₀ < s₁* < s₂*` and
initial densities `ρ_A⁰`, `ρ_B⁰` satisfying `InitialData`, including the boundary and interface
compatibility conditions at time zero. Then the problem has a solution on `[0, T]` (`IsSolution`):
`s₁, s₂ ∈ W^{1,3}(0, T)`, `ρ_l ∈ H¹(0, T; L²) ∩ L²(0, T; H²)` on the moving domains and
`ρ_l ≥ ρ_l^eq`.

Source: adapted from Lorenzi–Murray–Ptashnyk (2020), Theorem 3.3, with the corrections above,
initial compatibility and the additional bounds on `D_A'` and `D_B'`. -/
theorem_wanted exists_solution (p : Params) (hp : Assumptions p)
    (hDA : ∀ R : ℝ, ∃ C : ℝ, ∀ ρ ∈ Ioc p.ρeqA R, |deriv p.DA ρ| ≤ C)
    (hDB : ∀ R : ℝ, ∃ C : ℝ, ∀ ρ ∈ Ioc p.ρeqB R, |deriv p.DB ρ| ≤ C)
    {T s1 s2 : ℝ} (hT : 0 < T)
    {ρA0 ρB0 : ℝ → ℝ} (h0 : InitialData p s1 s2 ρA0 ρB0) :
    ∃ (s₁ s₂ : ℝ → ℝ) (ρA ρB : ℝ → ℝ → ℝ), IsSolution p T s1 s2 ρA0 ρB0 s₁ s₂ ρA ρB

/-- **Travelling waves under corrected hypotheses.** The forces need not be globally `H¹`, and
`F_l'(1/ρ) = 0` is required only for `0 < ρ < ρ_l^eq`. The growth derivative is required to be
negative only on `(0, ρ^M)`. Under these corrected `Assumptions`, for every mass `M > 0` of `B`
there are a speed `c > 0`, a width `ℓ > 0` and a travelling-wave solution (`IsTravelingWave`) with
`ρ_A → ρ^M` at `-∞` and `∫₀^ℓ ρ_B = M`, such that `ρ_A` is decreasing on `(-∞, 0]` with
`ρ_A^eq < ρ_A(0) < ρ_A(z) < ρ^M` for `z < 0`, and `ρ_B` is decreasing on `[0, ℓ]` with
`ρ_B^eq < ρ_B(ℓ) < ρ_B(z) < ρ_B(0)` for `0 < z < ℓ`. If `F_A = F_B`, then
`sgn (ρ_A(0) - ρ_B(0)) = sgn (η_A - η_B)`.

Source: adapted from Lorenzi–Murray–Ptashnyk (2020), Theorem 4.1. -/
theorem_wanted exists_travelingWave (p : Params) (hp : Assumptions p) {M : ℝ} (hM : 0 < M) :
    ∃ (c ℓ : ℝ) (ρA ρB : ℝ → ℝ), IsTravelingWave p c ℓ M ρA ρB ∧
      StrictAntiOn ρA (Iic 0) ∧
      (∀ z < 0, p.ρeqA < ρA 0 ∧ ρA 0 < ρA z ∧ ρA z < p.ρM) ∧
      StrictAntiOn ρB (Icc 0 ℓ) ∧
      (∀ z ∈ Ioo 0 ℓ, p.ρeqB < ρB ℓ ∧ ρB ℓ < ρB z ∧ ρB z < ρB 0) ∧
      (p.FA = p.FB → SignType.sign (ρA 0 - ρB 0) = SignType.sign (p.ηA - p.ηB))

end WantedExt.Biology.CancerGenomics.TwoPopulationFreeBoundaryWanted
