/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.Fintype.BigOperators

/-!
# Coefficient sum in Pellet's test
-/

@[expose] public section

namespace Polynomial

/-- For complex coefficients $c_0,\ldots,c_n$ and $0 \le k \le n$, sum $|c_j|$ over all
indices $j$ from $0$ to $n$ except $k$. For $n = 0$ the sum is empty and equals zero.

Source: R. Becker, M. Sagraloff, V. Sharma and C. Yap, *A near-optimal subdivision algorithm
for complex root isolation based on the Pellet test and Newton iteration*, arXiv:1509.06231v4
(2016), §3.1, Definition 1, equation (3), p. 12. -/
noncomputable def omittedCoefficientSum {n : ℕ} (c : Fin (n + 1) → ℂ) (k : Fin (n + 1)) : ℝ :=
  ∑ j ∈ Finset.univ.erase k, ‖c j‖

end Polynomial
