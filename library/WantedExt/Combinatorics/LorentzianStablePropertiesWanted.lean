/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Algebra.MvPolynomial.Monad
public import MathlibExt.Combinatorics.LorentzianInterlacing

/-!
# Stability and interlacing under operations on real polynomials
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LorentzianPolynomialsWanted.LorentzianPolynomials

/-- Let $n = m + 2$ for a natural number $m$. Suppose $f, g_1, g_2$ are stable real polynomials
in $n$ variables with $f \prec g_1$ and $f \prec g_2$. Stability allows the zero polynomial and
otherwise requires nonvanishing whenever all variables have positive imaginary part.
Here $p \prec q$ means that $p$, $q$ and $q + t p$ are stable, with $t$ a new variable.

The partial derivative of $f$ in the first variable is stable and interlaces $f$. Replacing
just the second variable of $f$ by the first also gives a stable polynomial, as does replacing
each variable $w_i$ by $a_i w_i$ for any nonnegative real factors $a_i$. If $f \ne 0$, then
$f \prec \theta_1 g_1 + \theta_2 g_2$ for all nonnegative real $\theta_1, \theta_2$.

Source: [P. Brändén and J. Huh, *Lorentzian polynomials* (arXiv:1902.03719v8, Lemma 2.9,
items 1–4, p. 11)][brandenHuh2024LorentzianV8] (not read; unverified). -/
theorem_wanted basic_properties_of_stable_polynomials {m : ℕ}
    (f g₁ g₂ : MvPolynomial (Fin (m + 2)) ℝ) :
    Interlaces f g₁ → Interlaces f g₂ →
      Interlaces (MvPolynomial.pderiv 0 f) f ∧
      IsStable (MvPolynomial.rename (Function.update id 1 0) f) ∧
      (∀ a : Fin (m + 2) → ℝ, (∀ i, 0 ≤ a i) →
        IsStable (MvPolynomial.bind₁ (fun i => a i • MvPolynomial.X i) f)) ∧
      (f ≠ 0 → ∀ θ₁ θ₂ : ℝ, 0 ≤ θ₁ → 0 ≤ θ₂ → Interlaces f (θ₁ • g₁ + θ₂ • g₂))

end MathlibExt.Combinatorics.LorentzianPolynomialsWanted.LorentzianPolynomials
