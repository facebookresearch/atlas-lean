/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import MathlibExt.Analysis.Ramanujan.ReciprocalPiSeries
import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.Russell29K
import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.FiniteCertificateReduction

/-!
# Ramanujan's 1103 formula for the reciprocal of π

`hasSum_ramanujan1103_inv_pi`: the series with terms
`(4n)! (1103 + 26390n) / ((n!)⁴ 396^(4n))`, scaled by `2√2/9801`, sums to `1/π`.

The analytic and arithmetic arguments use the same Russell polynomial, its tangent field, and
the same polynomial in the first three derivatives of the sum and product coordinates.

The supporting modules are in `MathlibExt.Analysis.Ramanujan.ReciprocalPi1103`:
* `ClausenFormal`, `ClausenAnalytic`, `Legendre`, `Cusp`: Clausen's square, the normalized
  Wronskian (Legendre relation) and the logarithmic expansion at `0` for `₂F₁(1/4, 3/4; 1; ·)`.
* `Russell29`, `RussellCuspGeneric`, `RussellCusp`, `BranchSelector`: the printed degree-29
  polynomial, the cusp and local coordinates, and the selection of the analytic branch.
* `PolyCert`, `RussellKData`, `Russell29K`: the exact polynomial divisibility
  `K = P · Q`, with all witness arithmetic checked by the kernel.
* `RussellKPullback`, `CuspKTransfer`, `RussellKAssembly`: the algebraic identity forces the
  differential equation and the hypergeometric transformation on the correct branch.
* `HypergeometricReduction`, `Specialization`: termwise differentiation and the conversion to
  the factorial series at the singular value.

Sources: S. Ramanujan, *Modular equations and approximations to π* (1914), equation (44);
J. Guillera, *The fastest series for 1/π due to Ramanujan. Proofs from modular polynomials*,
https://arxiv.org/abs/1911.03968v13, §§1–4 and Appendix I.
-/

@[expose] public section

namespace MathlibExt.Analysis.Ramanujan

/-- **Ramanujan's 1103 formula for the reciprocal of π.** The series with terms
`(4n)! (1103 + 26390n) / ((n!)⁴ 396^(4n))`, scaled by `2√2/9801`, sums to `1/π`.

Source: S. Ramanujan, *Modular equations and approximations to π* (1914), equation (44).
The proof follows J. Guillera, *The fastest series for 1/π due to Ramanujan. Proofs from modular
polynomials*, §§1–4 and Appendix I, arXiv:1911.03968v13. -/
theorem hasSum_ramanujan1103_inv_pi :
    HasSum (fun n : ℕ => (2 * Real.sqrt 2 / 9801) * ramanujan1103Term n) Real.pi⁻¹ :=
  ReciprocalPi1103.Ramanujan1103.hasSum_1103_of_tangent_vanishing
    ReciprocalPi1103.Guillera1103.Russell29K.RussellK_vanishes_on_P

end MathlibExt.Analysis.Ramanujan
