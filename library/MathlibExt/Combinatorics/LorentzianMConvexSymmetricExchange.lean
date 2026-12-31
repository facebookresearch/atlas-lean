/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LorentzianPolynomials

import MathlibExt.Combinatorics.Matroid.MConvexExchange

/-! # The symmetric exchange property of M-convex sets

The exchange property that defines M-convex sets implies its symmetric form, in which the
reverse exchange also stays in the set.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LorentzianPolynomialsWanted

namespace LorentzianPolynomials

/-- **M-convex sets have the symmetric exchange property.** Let $n$ be a natural number and let
$J \subseteq \mathbb{N}^n$ be M-convex. For all $\alpha, \beta \in J$ and every index $i$ with
$\alpha_i > \beta_i$ there is an index $j$ with $\alpha_j < \beta_j$ such that both
$\alpha - e_i + e_j$ and $\beta - e_j + e_i$ lie in $J$, where $e_1, \dots, e_n$ are the
standard unit vectors.

Source: P. Brändén and J. Huh, *Lorentzian polynomials*, arXiv:1902.03719v8, Section 2 (p. 9),
which calls this the symmetric exchange property, states that it is equivalent to the exchange
property, and refers for a proof to K. Murota, *Discrete Convex Analysis*, SIAM, 2003,
Chapter 4 (not read; unverified). -/
theorem isMConvex_symmetric_exchange {n : ℕ} {J : Set (Fin n →₀ ℕ)} (hJ : IsMConvex J)
    {α β : Fin n →₀ ℕ} (hα : α ∈ J) (hβ : β ∈ J) {i : Fin n} (hi : β i < α i) :
    ∃ j, α j < β j ∧ α - Finsupp.single i 1 + Finsupp.single j 1 ∈ J ∧
      β - Finsupp.single j 1 + Finsupp.single i 1 ∈ J :=
  MathlibExt.Combinatorics.Matroid.MConvex.IsMConvex.symm_exchange hJ hα hβ hi

end LorentzianPolynomials

end MathlibExt.Combinatorics.LorentzianPolynomialsWanted
