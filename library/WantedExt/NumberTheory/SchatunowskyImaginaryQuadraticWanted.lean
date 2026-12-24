/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.Data.Nat.Nth

/-!
# Bertrand's postulate for the Eisenstein integers

The remaining target bounds the gap between prime element norms in the ring of integers of
`CyclotomicField 3 ℚ`.
-/

open NumberField

namespace MetaMathlibExt

@[expose] public section

/-- **Bertrand's postulate for Eisenstein integers.** Let $\mathcal{O}$ be the ring of integers of
the cyclotomic field $\mathbb{Q}(\zeta_3)$, and let $N$ be the field norm from $\mathbb{Q}(\zeta_3)$
to $\mathbb{Q}$. For every prime element $\pi$ of $\mathcal{O}$ there is a prime element $\rho$ of
$\mathcal{O}$ with $N(\pi) < N(\rho) \le 2N(\pi)$.

Source: Hirofumi Nakai, Ken Sasaki and Konoka Yoshida, *Schatunowsky-type Theorems for Imaginary
Quadratic Integer Rings of Class Number One*, INTEGERS 26 (2026), Article A110, Lemma 3
(`integers-2026-A110-lem-3`). -/
public theorem_wanted eisenstein_exists_prime_norm_between
    {π : 𝓞 (CyclotomicField 3 ℚ)} (hπ : Prime π) :
    ∃ ρ : 𝓞 (CyclotomicField 3 ℚ), Prime ρ ∧
      Algebra.norm ℚ (π : CyclotomicField 3 ℚ) < Algebra.norm ℚ (ρ : CyclotomicField 3 ℚ) ∧
      Algebra.norm ℚ (ρ : CyclotomicField 3 ℚ) ≤ 2 * Algebra.norm ℚ (π : CyclotomicField 3 ℚ)

end

end MetaMathlibExt
