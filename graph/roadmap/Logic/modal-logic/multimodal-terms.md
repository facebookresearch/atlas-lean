# Raw terms of multimodal logic

Let $P$ be a set of proposition letters and $I$ a set of modality indices. Neither set has to be finite or nonempty. The *raw terms* of multimodal logic over $P$ and $I$ are given by the grammar

$$
\varphi ::= p \mid \top \mid \bot \mid \neg\varphi
 \mid (\varphi\wedge\varphi) \mid (\varphi\vee\varphi)
 \mid \langle i\rangle\varphi \mid [i]\varphi
 \qquad(p\in P,\ i\in I).
$$

They are finite trees with a separate constructor for each alternative: truth, conjunction and the box are not abbreviations, so $\top$ and $\neg\bot$ are different terms. Write $\varphi\to\psi$ for the term $\neg\varphi\vee\psi$.

This is a different type from the [indexed unary modal formulas](undecidable-modal-logics/formula-3.md), whose only constructors are atoms, falsity, negation, disjunction and the diamonds.

## Depends on

This node has no prerequisites.

## Proof depends on

This page gives a definition; there is no proof.

## Expansion

Compare the grammar, with a constructor of its own for every connective, with the published definition of modal languages with several modalities in the textbook cited below.

## Related topics

- [Expansion of raw multimodal terms preserves truth](multimodal-term-expansion.md), for the passage to indexed unary modal formulas
- [Raw multimodal trees and ALC concepts as inverse translations](raw-multimodal-trees-and-alc-concepts-as-inverse-translations.md), whose translation keeps every constructor

## Sources

- F. Montesi, CSLib, *Modal Logic*,
  [formula constructors](https://github.com/leanprover/cslib/blob/22b39634cb3dc80d829683ad1f65c5680b722309/Cslib/Logics/Modal/Basic.lean#L49-L60),
  [Boolean operations](https://github.com/leanprover/cslib/blob/22b39634cb3dc80d829683ad1f65c5680b722309/Cslib/Logics/Modal/Basic.lean#L86-L106)
  and [dual modality](https://github.com/leanprover/cslib/blob/22b39634cb3dc80d829683ad1f65c5680b722309/Cslib/Logics/Modal/Basic.lean#L167-L170), for a type of formulas in which atoms, falsity, negation, disjunction and the diamonds are the constructors and truth, conjunction and the box are defined operations. These links do not cover the grammar above: the separate constructors are a convention of this page, for the ALC translation.
- P. Blackburn, M. de Rijke, Y. Venema, *Modal Logic*, Cambridge University Press, 2001, §1.2, for modal languages with several modalities (not read; unverified).
