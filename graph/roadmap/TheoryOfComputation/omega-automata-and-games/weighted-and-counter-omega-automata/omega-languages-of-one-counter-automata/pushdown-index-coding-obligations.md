# Run and alphabet codings for the pushdown index problems

Two steps in passing from the one-counter results to the Büchi pushdown results call for separate constructions. An expansion should supply:

- **The upper bounds for pushdown inputs.** Give the $\Pi^1_2$ predicate for universality of an effectively indexed Büchi pushdown automaton, and the corresponding predicate for cofiniteness. Use complete runs on infinite words: a pushdown machine may make empty-input moves. Finkel explicitly notes the universality upper bound in Remark 3.11 and states the cofiniteness corollary by the same comparison.
- **The change of fixed alphabet.** Spell out the effective coding invoked in Remark 3.10 to pass from $\{a,b,E,A,B,F,0\}$ to a fixed alphabet with $n\geq2$ letters. Track universality and cofiniteness relative to the whole space of infinite words over the target alphabet, and the 1-reduction on machine indices in each case.

## Depends on

- [Büchi acceptance by a pushdown automaton on infinite words](buchi-pushdown-acceptance-on-infinite-words.md)
- [Analytical hierarchy and 1-reductions](../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)

## Proof depends on

None.

## Sources

- Olivier Finkel, [“Highly Undecidable Problems for Infinite Computations”](https://doi.org/10.1051/ita/2009001), *RAIRO – Theoretical Informatics and Applications* 43 (2009), 339–364, Remarks 3.10–3.11, Corollary 3.12, Theorem 3.13 and Corollary 3.14, pp. 349–350; [arXiv:0901.0373v1](https://arxiv.org/abs/0901.0373v1).
