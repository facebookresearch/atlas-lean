/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.Algebraic.Integral

/-!
# Finite extensions are algebraic and finitely generated

* `IntermediateField.isAlgebraic_and_exists_adjoin_eq_top_of_rank_lt_aleph0`: an extension of
  fields of finite degree is algebraic, and it is generated as a field by finitely many elements.
-/

public section

namespace IntermediateField

/-- **Finite extensions are algebraic and finitely generated.** Let $F$ be a field and $E$ a field
extension of $F$, and suppose that the extension is finite: its degree $[E : F]$, the dimension of
$E$ as a vector space over $F$, is finite. Then $E$ is algebraic over $F$, and $E$ is finitely
generated over $F$ as a field: there are finitely many elements $\alpha_1, \dots, \alpha_n$ of $E$,
possibly none, as when $E = F$, with $E = F(\alpha_1, \dots, \alpha_n)$, the smallest subfield of
$E$ containing $F$ and $\alpha_1, \dots, \alpha_n$.

This combines Mathlib's `Algebra.IsAlgebraic.of_finite` and `IntermediateField.fg_of_noetherian`
(for $\top$), after `Module.rank_lt_aleph0_iff` turns the finite degree into finite
dimensionality.

Source: as stated on the repository page [A finite extension is algebraic and finitely
generated](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/finite-extension-algebraic-and-finitely-generated.md),
which credits [J. S. Milne, *Fields and Galois Theory* (Chapter 1, Proposition 1.30, first
assertion, p. 19)][milne2022fields] (not read; unverified), and [The Stacks Project Authors, *The
Stacks Project* (Chapter 9, Lemma 9.7.5, Tag 0BU1, and Lemma 9.8.5, first sentence, Tag
09GG)][stacks-project] (not read; unverified). -/
theorem isAlgebraic_and_exists_adjoin_eq_top_of_rank_lt_aleph0 {F E : Type*} [Field F] [Field E]
    [Algebra F E] (h : Module.rank F E < Cardinal.aleph0) :
    Algebra.IsAlgebraic F E ∧ ∃ s : Finset E, adjoin F (s : Set E) = ⊤ := by
  have : Module.Finite F E := Module.rank_lt_aleph0_iff.mp h
  exact ⟨Algebra.IsAlgebraic.of_finite F E, fg_of_noetherian ⊤⟩

end IntermediateField
