# The map to special terms keeps the variables of a term and their order

Let $T$ be the [theory of an instance](theory-of-a-word-problem-instance.md) of the word problem for monoids and $t \mapsto \hat t$ its [map to special terms](map-to-special-terms.md). For every term $t$ of $T$, the term $\hat t$ contains exactly the variables of $t$, in the same order: read from left to right, the occurrences of variables in $\hat t$ form the same sequence as those in $t$. In particular, for every context $\vec x_n$ containing the variables of $t$, the terms in context $t : \vec x_n$ and $\hat t : \vec x_n$ are both [linear-regular](linear-regular-terms-and-equations.md) or both not.

## Remarks

The source's claims beyond the statement above. The source proves item 3 of Lemma 3.6 by an induction on terms, observing that no clause of the definition of $\widehat{(-)}$ alters the variables or their order (p. 6); the page takes this order to be the left-to-right order of the occurrences of variables.

## Depends on

- [The equational theory of an instance of the word problem for monoids](theory-of-a-word-problem-instance.md)
- [The map sending each term of the theory of an instance to a special term](map-to-special-terms.md)
- [Linear-regular terms and equations](linear-regular-terms-and-equations.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk, S. Szawiel and M. Zawadowski, "Rigidity is undecidable", *Mathematical Structures in Computer Science* 24(6), 2014, article e240605, doi:10.1017/S096012951300087X; read as [arXiv:1204.4906v1](https://arxiv.org/abs/1204.4906v1), the authors' preprint of 22 April 2012, with its own page numbers, as the published version could not be read: Section 3, Lemma 3.6, item 3, with its proof, p. 6.
