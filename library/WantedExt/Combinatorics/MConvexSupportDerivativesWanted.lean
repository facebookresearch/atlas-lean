/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.LorentzianPolynomials

/-!
# Partial differentiation and M-convexity of polynomial supports
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LorentzianPolynomialsWanted.LorentzianPolynomials

/-- For natural numbers `n` and `d`, `M n d` consists of homogeneous real polynomials of
degree `d` in `n` variables with nonnegative coefficients and M-convex support. It contains
the zero polynomial (the empty support is M-convex) and every coordinate partial derivative
of every polynomial in `M n (d + 1)`.

Source: [P. Brändén and J. Huh, *Lorentzian polynomials* (arXiv:1902.03719v8, 2024,
§2.1, p. 10, before Definition 2.6)][brandenHuh2024LorentzianV8]. -/
theorem_wanted zero_mem_M_and_pderiv_mem_M (n d : ℕ) :
    ⟨0, MvPolynomial.isHomogeneous_zero (Fin n) ℝ d⟩ ∈ M n d ∧
      ∀ (i : Fin n) (f : H n (d + 1)), f ∈ M n (d + 1) →
        ⟨f.1.pderiv i, f.2.pderiv⟩ ∈ M n d

end MathlibExt.Combinatorics.LorentzianPolynomialsWanted.LorentzianPolynomials
