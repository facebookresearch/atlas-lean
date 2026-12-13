# Separating binary flattened tree grammars

Given two binary flattened tree grammars whose word languages are disjoint, no algorithm decides whether a finite automaton on words can accept all outputs of the first grammar and reject all outputs of the second. The automaton can read the brackets as well as the ordinary letters.

## Idea

A context-free grammar can expose its binary derivation tree by printing an opening and a closing bracket at each branch. Kopczyński's construction also lets the grammar insert subtrees made entirely of brackets. Erasing the brackets recovers the original language, so a separator for the original words still works. The difficult direction is to recover a separator for those words even when the given automaton reads the brackets. The proof uses the fact that sufficiently repeated blocks have the same effect in every surrounding word.

## Statements

- [Regular separability of binary flattened tree grammars is undecidable](bfg-separability.md)
- [Regular separation of two word languages](regular-separation.md)
- [Regular separability of disjoint context-free languages is undecidable](cfg-separability.md)
- [The bracketed grammar with empty filler trees](bracketed-grammar.md)
- [Bracket erasure recovers the original language](bracket-erasure.md)
- [Lifting a regular separator by bracket erasure](lifting-separators.md)
- [A common idempotent exponent for syntactic equivalence](syntactic-exponent.md)
- [Fixed bracket padding preserves and reflects regular separability](fixed-padding.md)
- [The common padding witness in the binary grammar reduction](padding-witness.md)
- [Recovering a separator for the original grammars](reflecting-separators.md)

## Sources

- E. Kopczyński, “Invisible Pushdown Languages”, *LICS 2016*, pp. 867–872, [doi:10.1145/2933575.2933579](https://doi.org/10.1145/2933575.2933579); [arXiv:1511.00289v1](https://arxiv.org/abs/1511.00289v1), §§2–3.
