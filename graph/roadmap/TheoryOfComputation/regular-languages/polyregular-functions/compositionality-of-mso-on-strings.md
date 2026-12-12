# Compositionality of monadic second-order logic on strings

Whether a tuple of positions of a string satisfies a fixed monadic second-order formula depends only on the order and the labels of the positions, and on the values of a suitable homomorphism into a finite monoid on the infixes between them.

Let $\Sigma$ be a finite alphabet, with strings modelled by their ordered representation (the positions as universe, the order $\le$ on positions and a unary predicate for each letter). Let $\Phi$ be a finite set of monadic second-order formulas over this vocabulary, which may have free first-order variables.

**Lemma (compositionality).** There is a monoid homomorphism $h \colon \Sigma^* \to M$ into a finite monoid such that, for every formula $\varphi(x_1, \dots, x_\ell) \in \Phi$, whether a string in $\Sigma^*$ with $\ell$ distinguished positions satisfies $\varphi$ depends only on:

(a) the order of the distinguished positions and their labels;

(b) the values of $h$ on the intervals of the input string that separate the distinguished positions, namely the prefix before the first distinguished position, the infixes strictly between consecutive distinguished positions, and the suffix after the last one.

Distinct variables may be assigned the same position.

## Depends on

- [Monadic second-order logic over words](../../omega-automata-and-games/logic-and-tree-automata/monadic-second-order-logic-over-words.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk, "On the growth rates of polyregular functions", LICS 2023, 1–13, [doi:10.1109/LICS56636.2023.10175808](https://doi.org/10.1109/LICS56636.2023.10175808); read in the author's version [arXiv:2212.11631v3](https://arxiv.org/abs/2212.11631v3), whose numbering is cited here: Appendix A, Lemma A.1 (stated there as a standard result about MSO on strings, referred to as compositionality, and illustrated by a picture of the separating intervals; the lemma is stated for a set $\Phi$ of formulas and is applied there to the finitely many formulas of an interpretation).
