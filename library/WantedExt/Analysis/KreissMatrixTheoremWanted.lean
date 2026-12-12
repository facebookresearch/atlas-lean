/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Matrix.KreissMatrixTheorem
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Batteries.Util.ProofWanted

/-!
# The converse Kreiss matrix bound

The forward implication, including the pseudospectral disc bound, is proved in
`MathlibExt.Analysis.Matrix.KreissMatrixTheorem`. This file states the remaining converse,
using the Euclidean operator norm and a resolvent hypothesis that explicitly excludes spectral
points outside the unit disc. The constant is from L. N. Trefethen, *Finite Difference and
Spectral Methods for Ordinary and Partial Differential Equations*, §4.5, (4.5.8)–(4.5.9).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace MathlibExt.Kreiss

/-- If the exterior resolvent is bounded by `C / (‖z‖ - 1)`, then for each nonnegative
`n` the Euclidean operator norm of `A ^ n` is at most `e * C * min N (n + 1)`, where `N`
is the matrix dimension. Membership in the resolvent set rules out using a totalized inverse
at a singular point. -/
theorem_wanted matrix_pow_le_of_resolvent_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {C : ℝ}
    (hC : ∀ (z : ℂ), 1 < ‖z‖ →
      z ∈ resolventSet ℂ A ∧ ‖resolvent A z‖ ≤ C / (‖z‖ - 1))
    (n : ℕ) :
    ‖A ^ n‖ ≤ Real.exp 1 * C * min (Fintype.card ι : ℝ) ((n : ℝ) + 1)

/-- **Kreiss matrix theorem.** Let `A` be a complex square matrix indexed by a finite type with
`N` elements, with the operator norm induced by the Euclidean norm, and let `C` be a real
number.

1. If `‖A ^ n‖ ≤ C` for all `n ≥ 0`, then every `z ∈ ℂ` with `|z| > 1` lies in the resolvent
   set of `A`, and `‖(zI - A)⁻¹‖ ≤ C / (|z| - 1)`.
2. Conversely, if every `z ∈ ℂ` with `|z| > 1` lies in the resolvent set of `A` with
   `‖(zI - A)⁻¹‖ ≤ C / (|z| - 1)`, then `‖A ^ n‖ ≤ e C min N (n + 1)` for all `n ≥ 0`.
3. If `‖A ^ n‖ ≤ C` for all `n ≥ 0` and `ε > 0`, then every `z` in the closed
   ε-pseudospectrum of `A` (`pseudospectrum A ε`: the spectrum together with the points
   where the resolvent norm is at least `1 / ε`) satisfies `|z| ≤ 1 + C ε`.

Parts 1 and 3 are `matrix_resolvent_le_of_power_bounded` and `norm_le_of_mem_pseudospectrum`;
part 2 is `matrix_pow_le_of_resolvent_bound`.

Source: L. N. Trefethen, *Finite Difference and Spectral Methods for Ordinary and Partial
Differential Equations*, unpublished text, 1996, available from the author's web page, Section
4.5, "Resolvents, pseudospectra, and the Kreiss matrix theorem": the definition of pseudospectra
and the Kreiss matrix theorem, (4.5.6)–(4.5.9),
<https://people.maths.ox.ac.uk/trefethen/pdetext.html> (as cited on the page). -/
theorem_wanted kreiss_matrix_theorem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (C : ℝ) :
    ((∀ n : ℕ, ‖A ^ n‖ ≤ C) → ∀ z : ℂ, 1 < ‖z‖ →
      z ∈ resolventSet ℂ A ∧ ‖resolvent A z‖ ≤ C / (‖z‖ - 1)) ∧
    ((∀ z : ℂ, 1 < ‖z‖ → z ∈ resolventSet ℂ A ∧ ‖resolvent A z‖ ≤ C / (‖z‖ - 1)) →
      ∀ n : ℕ, ‖A ^ n‖ ≤ Real.exp 1 * C * min (Fintype.card ι : ℝ) ((n : ℝ) + 1)) ∧
    ((∀ n : ℕ, ‖A ^ n‖ ≤ C) → ∀ ε : ℝ, 0 < ε → ∀ z ∈ pseudospectrum A ε, ‖z‖ ≤ 1 + C * ε)

end MathlibExt.Kreiss
