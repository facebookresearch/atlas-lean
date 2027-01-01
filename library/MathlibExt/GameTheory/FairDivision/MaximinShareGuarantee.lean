/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.FairDivision.AlphaMaximinShare

/-!
# Maximin-share guarantees for additive goods

Agents form a nonempty finite type `ι` and goods a finite type `γ`. Agent `i` values a good `g` at
`v i g` and a bundle at the sum of its goods' values, and an allocation `X : γ → ι` gives every good
to one agent, as in `MathlibExt.GameTheory.FairDivision.Indivisible`.

## Main definitions

* `IsAlphaMMS v X α`: every agent `i` values its own bundle at least `α * maximinShare v i`.

## Implementation notes

As in `IsAlphaGMMS` and `IsAlphaPMMS`, the good values and the factor `α` are any real numbers. The
first predicate of `alphaMMSPredicates` also asks for nonnegative good values and `0 < α ≤ 1`
(`alphaMMSPredicates_iff_isAlphaMMS`).

## References

* Tomer Ezra and Tamar Garbuz, *Improved Impossibility Bounds for Maximin Share Allocations*,
  arXiv:2609.15085v2 (2026), §1.1, goods model, maximin share, and MMS approximation.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.GameTheory.FairDivision.Indivisible

variable {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq γ] [DecidableEq ι] [Nonempty ι]

/-- An allocation `X` of finitely many goods to finitely many agents, at least one, with additive
valuations gives an `α`-maximin-share guarantee if every agent values its own bundle at least `α`
times its maximin share; the values `v i g` of the goods and the factor `α` may be any real numbers.

Source: Tomer Ezra and Tamar Garbuz, *Improved Impossibility Bounds for Maximin Share Allocations*,
arXiv:2609.15085v2 (2026), §1.1, goods model, maximin share, and MMS approximation. -/
def IsAlphaMMS (v : ι → γ → ℝ) (X : γ → ι) (α : ℝ) : Prop :=
  ∀ i, α * maximinShare v i ≤ value v X i

/-- `alphaMMSPredicates` adds nonnegative good values and `0 < α ≤ 1` to the guarantee. -/
theorem alphaMMSPredicates_iff_isAlphaMMS (v : ι → γ → ℝ) (X : γ → ι) (α : ℝ) :
    (alphaMMSPredicates v).1.1 α X ↔
      (∀ i g, 0 ≤ v i g) ∧ (0 < α ∧ α ≤ 1) ∧ IsAlphaMMS v X α :=
  (alphaMMSPredicates v).2.1 α X

end MathlibExt.GameTheory.FairDivision.Indivisible
