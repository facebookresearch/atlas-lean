# Ordered multi-pushdown languages have effectively computable semilinear Parikh images

For every ordered multi-pushdown automaton $A$, the Parikh image of $L(A)$ is semilinear, and a finite semilinear representation can be computed effectively from $A$.

The full-version proof converts the ordered multi-pushdown language to an equivalent $D_m$-grammar, then to a context-free grammar with the same Parikh image, and applies semilinearity of context-free Parikh images. The result is effective but the source gives no complexity bound for this construction.

## Depends on

- [Ordered multi-pushdown automata and languages](ordered-multi-pushdown-automata-and-languages.md)
- [Parikh image of a language](../../automata-and-formal-languages/context-free-closure-pumping-and-extensions/parikh-images-and-semilinear-sets/parikh-image.md)
- [Semilinear set of vectors](../../automata-and-formal-languages/context-free-closure-pumping-and-extensions/parikh-images-and-semilinear-sets/is-semilinear.md)

## Proof depends on

None.

## Sources

- P. A. Abdulla, M. F. Atig, V. Dave and S. N. Krishna, "On the separability problem of string constraints", 31st International Conference on Concurrency Theory (CONCUR 2020), LIPIcs 171, Article 16, 2020, doi:[10.4230/LIPIcs.CONCUR.2020.16](https://doi.org/10.4230/LIPIcs.CONCUR.2020.16): Section 4, Lemma 5; full version arXiv:2005.09489v2, <https://arxiv.org/abs/2005.09489v2>, Appendix C.2 (the grammar conversion and semilinearity proof).
