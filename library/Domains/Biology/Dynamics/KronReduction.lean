/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Matrix.KronReduction

/-!
# Kron reduction of the complex-graph Laplacian

At a strictly positive species concentration `x`, the complex-graph Laplacian `L x` of a reaction
network under enzyme kinetics is a column Laplacian: nonnegative diagonal, nonpositive
off-diagonal entries and zero column sums, with the reaction edge `a → b` encoded by
`L x b a < 0`. Split the complexes into retained ones `R` and eliminated ones `E`. When from every
eliminated complex a path of reaction edges leads to a retained complex, the eliminated block of
`L x` is invertible and its Schur complement is again a column Laplacian on the retained
complexes (Kron reduction).

## Main results

* `WantedExt.Biology.KronReductionWanted.complexGraphLaplacian_kronReduction`: the Kron reduction
  of `L x` at every strictly positive `x`, obtained from `Matrix.kronReduction_of_reach`.
-/

@[expose] public section

namespace WantedExt.Biology.KronReductionWanted

-- The statement keeps `hdiag`, `[Fintype S]` and `[DecidableEq R]`, which the proof does not use:
-- `Matrix.kronReduction_of_reach` gives the conclusion from `hoff`, `hcol` and `hescape` alone.
set_option linter.unusedVariables false in
set_option linter.unusedDecidableInType false in
set_option linter.unusedFintypeInType false in
/-- Kron reduction preserves the column Laplacian of a finite complex graph at every strictly
positive species concentration. The finite types `S`, `R`, and `E` index species, retained
complexes, and eliminated complexes respectively; `R ⊕ E` is the vertex partition. Here a column
Laplacian has nonnegative diagonal, nonpositive off-diagonal entries and zero column sums (`hdiag`,
`hoff`, `hcol`), and the reaction edge `a → b` is encoded by `L x b a < 0`. The hypothesis `hescape`
says that from every eliminated complex there is a directed path of such edges to some retained
complex.

The eliminated block is invertible, and its Schur complement has nonnegative diagonal, nonpositive
off-diagonal entries and zero column sums on the remaining complexes. This is the matrix proposition
underlying replacement of the complex stoichiometric matrix by its retained columns in the reduced
enzyme-kinetic network; no symmetry or mass-action restriction is required. Finiteness is the
source's finite-matrix setting.

Source: S. Rao, A. van der Schaft, K. van Eunen, B. M. Bakker and B. Jayawardhana, "Model-order
reduction of biochemical reaction networks", European Control Conference (2013), 4502–4507,
https://doi.org/10.23919/ecc.2013.6669587; arXiv:1212.2438, Sections 3–4, Proposition 4.1,
https://doi.org/10.48550/arXiv.1212.2438. The source does not prove that the eliminated block is
invertible: its Proposition 4.1 is stated for any subset of vertices, without the path condition
`hescape`, and prints the diagonal entries of the Schur complement as positive and its off-diagonal
entries as nonnegative. -/
@[nolint unusedArguments]
theorem complexGraphLaplacian_kronReduction
    {S R E : Type*} [Fintype S] [Fintype R] [Fintype E]
    [DecidableEq R] [DecidableEq E]
    (L : (S → ℝ) → Matrix (R ⊕ E) (R ⊕ E) ℝ)
    (hdiag : ∀ x : S → ℝ, (∀ s, 0 < x s) → ∀ i, 0 ≤ L x i i)
    (hoff : ∀ x : S → ℝ, (∀ s, 0 < x s) → (L x).IsZMatrix)
    (hcol : ∀ x : S → ℝ, (∀ s, 0 < x s) → ∀ j, ∑ i, L x i j = 0)
    (hescape : ∀ x : S → ℝ, (∀ s, 0 < x s) → ∀ e : E, ∃ r : R,
      Relation.ReflTransGen (fun a b => L x b a < 0) (Sum.inr e) (Sum.inl r)) :
    ∀ x : S → ℝ, (∀ s, 0 < x s) →
      let Lhat : Matrix R R ℝ :=
        (L x).toBlocks₁₁ - (L x).toBlocks₁₂ * ((L x).toBlocks₂₂)⁻¹ * (L x).toBlocks₂₁
      IsUnit (L x).toBlocks₂₂ ∧
        (∀ i, 0 ≤ Lhat i i) ∧
        Lhat.IsZMatrix ∧
        (∀ j, ∑ i, Lhat i j = 0) ∧
        Fintype.card R = Fintype.card (R ⊕ E) - Fintype.card E := by
  intro x hx
  obtain ⟨hM, hdiag', hZ, hsum⟩ :=
    Matrix.kronReduction_of_reach (hoff x hx) (hcol x hx) (hescape x hx)
  exact ⟨hM.isUnit, hdiag', hZ, hsum, by rw [Fintype.card_sum, Nat.add_sub_cancel]⟩

end WantedExt.Biology.KronReductionWanted
