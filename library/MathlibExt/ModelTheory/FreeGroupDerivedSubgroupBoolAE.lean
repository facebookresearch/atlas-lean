/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ModelTheory.Internal.PaletteBoolAE
import Mathlib.Basic.Finite.Sum
import MathlibExt.ModelTheory.Internal.MinimalPairs
import MathlibExt.ModelTheory.Internal.PaletteBlocks

/-! # Boolean combinations of universal-existential formulas and the derived subgroup

## Map of the proof

Throughout, `r ≥ 2`, the parameters are finite, and the other entries are covered by the chosen
finite palette when applying `Short`; width bounds may depend on the number of products tested and
on the finite alphabet of exponent names.

1. Syllables (`Internal/FreeProductSyllables.lean`, `Internal/SyllableWidth.lean`,
   `Internal/MarkerSubstitution.lean`, `Internal/OneVariableWidth.lean`). A product merges at most
   one pair of syllables (`Merz.syl_mul`), so replacing the syllables `b ^ j` and `b ^ (-j)`, for
   `j > 0`, by `X` and `X⁻¹` respects a given product for all but a few `j` (`Merz.Lj_mul`), and a
   wide `X` sends no nontrivial narrow element to `1` (`decode_ne`, from `Tail.large`). Part 2
   uses these replacements to carry the truth of existential formulas forward along maps that
   respect a chosen bounded list of products, fix `1` and send no other element to `1`
   (`existential_certificate`), and to carry counterexamples to universal formulas.
2. Traces (`Internal/PaletteTraces.lean`). Finite traces (`Trace`) pass through a universal
   quantifier when counterexamples are short (`trace_all`, `Short`). Universal and existential
   formulas have short counterexamples (`short_universal`, and `short_existential` through the
   generic word of `probe`).
3. One universal quantifier (`Internal/PaletteBoolAE.lean`). Existential formulas, formulas
   `IsAEBlock 1` and their Boolean combinations (`BoolOf`) have finite traces (`trace_ex`,
   `trace_ae1`, `trace_boolOf`), and no formula with finite traces defines the derived subgroup
   (`not_defines_of_trace`). This gives `no_boolAE1_definition`.
4. Minimal tuples (`Internal/TupleProbe.lean`, `Internal/PaletteBlocks.lean`). Formulas
   `IsAEBlock K` have finite traces if minimal tuples (`Rigid`) of at most `K` elements have
   bounded width (`RigidBound`, `trace_aeBlock`, through `short_block_of_bound`). Single elements
   do (`rigid_one`), and if one of any two coordinates of minimal tuples has bounded width, all do
   (`rigid_bound`). Part 5 gives this for pairs.
5. Minimal pairs (`Internal/MinimalPairs.lean`): both elements of a minimal pair have bounded width
   (`rigid_two`). For a given `d`, if the first coordinate of a minimal pair is wide enough, both
   coordinates are the values `w₁(z)`, `w₂(z)` of two one-variable words with coefficients covered
   by an enlarged palette, at an element `z` of width more than `d` (`rigid_pair_piece`, part 6).
   For fixed `M` and the enlarged palette, `oneVar_probe` (`Internal/JunctionForm.lean`) gives a
   narrow guarded `z₀`. For each pair of covered words `w₁`, `w₂`, the pair `(w₁(z₀), w₂(z₀))`
   reaches `(w₁(z), w₂(z))` for sufficiently wide `z`; `size_specialize_le`
   (`Internal/SpecializeWord.lean`) bounds the first pair, contradicting minimality if both
   coordinates are wide enough. This gives `no_boolAE2_definition`.
6. Relations of minimal tuples (`Internal/RigidWords.lean` and the files it uses). Every
   inverse-compatible marking of a sufficiently wide minimal tuple that protects a suitable bounded
   set of exponents satisfies a nontrivial relation over the coefficients (`lift_rigid` in
   `Internal/LiftedDependence.lean`, from `generic_tuple`, `test_words` and `finite_diagrams` in
   `Internal/BoundedDependence.lean`, `Internal/IndependentMarkers.lean` and
   `Internal/CoefficientDiagram.lean`). Choosing a recoverable marking (`has_code` in
   `Internal/MarkerAlphabet.lean`), the relation expresses the marked tuple in fewer elements
   (`lower_arity` in `Internal/RelativeComplement.lean`, from `range_rank` and `complement_rank`
   in `Internal/FreeRelativeRank.lean`, where `rank_strict` uses that free groups of finite rank
   are Hopfian), and specialization recovers the original tuple. For pairs, `recover_one`
   supplies the required wide element, which gives `rigid_pair_piece`.

## Results

For `r ≥ 2`, the derived subgroup `[F_r, F_r]` of the free group `F_r` of rank `r` is not defined in
`F_r`, with finitely many parameters, by

* any Boolean combination of existential formulas and formulas `∀ y, ∃ w̄, θ`
  (`no_boolAE1_definition`);
* any Boolean combination of existential formulas and formulas `∀ y, ∃ w̄, θ` or
  `∀ y₁, ∀ y₂, ∃ w̄, θ` (`no_boolAE2_definition`),

where `θ` is quantifier-free.

Both are special cases, formalized here, of a theorem of Kharlampovich and Myasnikov [1]: no proper
non-cyclic subgroup of a non-abelian free group of finite rank is definable in it by a formula with
parameters. The treatment of one universal quantifier (`Internal.short_existential`) follows the
proof of Merzlyakov's theorem on positive formulas given in [2]. The formalization makes no claim of
independence or priority.

## References

* [1] O. Kharlampovich and A. Myasnikov, *Definable sets in a hyperbolic group*, Int. J. Algebra
  Comput. 23 (2013), no. 1, 91–110, Section 1, Theorem 1, as read in
  [arXiv:1111.0577v5](https://arxiv.org/abs/1111.0577v5).
* [2] O. Kharlampovich and A. Myasnikov, *Implicit function theorem over free groups*, J. Algebra
  290 (2005), Section 4.4, [arXiv:math/0312509v2](https://arxiv.org/abs/math/0312509v2).
-/

@[expose] public section

namespace Palette
open FirstOrder Language Internal
attribute [local instance] groupLanguageStructure

variable {r : ℕ} {β : Type}

/-- For `r ≥ 2`, no Boolean combination of existential formulas and formulas `∀ y, ∃ w̄, θ` with
`θ` quantifier-free, with finitely many parameters `q`, defines `[F_r, F_r]` in `F_r`. -/
theorem no_boolAE1_definition (hr : 2 ≤ r) [Finite β] (q : β → FreeGroup (Fin r))
    {φ : groupLanguage.Formula (β ⊕ Fin 1)} (h : BoolOf (fun _ ψ => IsAEBlock 1 ψ) φ) :
    ¬ ∀ g : FreeGroup (Fin r),
      φ.Realize (Sum.elim q fun _ => g) ↔ g ∈ commutator (FreeGroup (Fin r)) :=
  not_defines_of_trace hr q (trace_boolOf (fun _ _ hψ => trace_ae1 hr hψ) h)

/-- For `r ≥ 2`, no Boolean combination of formulas with at most two universal quantifiers in front
of an existential formula, with finitely many parameters `q`, defines `[F_r, F_r]` in `F_r`. -/
theorem no_boolAE2_definition (hr : 2 ≤ r) [Finite β] (q : β → FreeGroup (Fin r))
    {φ : groupLanguage.Formula (β ⊕ Fin 1)} (h : BoolOf (fun _ ψ => IsAEBlock 2 ψ) φ) :
    ¬ ∀ g : FreeGroup (Fin r),
      φ.Realize (Sum.elim q fun _ => g) ↔ g ∈ commutator (FreeGroup (Fin r)) := by
  have hb : ∀ j < 2, RigidBound r (j + 1) := fun j hj => by
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact rigid_one hr
    · exact rigid_two hr
  exact not_defines_of_trace hr q (trace_boolOf (fun _ _ hψ => trace_aeBlock hr hb hψ) h)

end Palette
