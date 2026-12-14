# The map to special terms keeps the variables of a term and their order

Let $T$ be the [theory of an instance](theory-of-a-word-problem-instance.md) of the word problem for monoids and $t \mapsto \hat t$ its [map to special terms](map-to-special-terms.md). For every term $t$ of $T$, the variables occurring in $t$ and in $\hat t$ are the same and occur in the same order: read from left to right, the occurrences of variables in $\hat t$ form the same sequence as those in $t$. In particular, for every context $\vec x_n$ containing the variables of $t$, the term in context $t : \vec x_n$ is [linear-regular](linear-regular-terms-and-equations.md) if and only if $\hat t : \vec x_n$ is.

## Remarks

The source states: "Lemma 3.6. We have … 3. for any term $t$ of $T$, the variables in terms $t$ and $\hat t$ are the same and they occur in the same order; $t : \vec x_n$ is a linear-regular term iff $\hat t : \vec x_n$ is;" (p. 6), with the proof "To show 3. one can verify by induction on the construction of terms that no clause in the definition of $\widehat{(-)}$ changes the variables or their order." (p. 6). The page reads "the same order" as the order of the occurrences of variables from left to right.

## Depends on

- [The equational theory of an instance of the word problem for monoids](theory-of-a-word-problem-instance.md)
- [The map sending each term of the theory of an instance to a special term](map-to-special-terms.md)
- [Linear-regular terms and equations](linear-regular-terms-and-equations.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk, S. Szawiel and M. Zawadowski, "Rigidity is undecidable", *Mathematical Structures in Computer Science* 24(6), 2014, article e240605, doi:10.1017/S096012951300087X; read as [arXiv:1204.4906v1](https://arxiv.org/abs/1204.4906v1), the authors' preprint of 22 April 2012, with its own page numbers, as the published version could not be read: Section 3, Lemma 3.6, item 3, with its proof, p. 6.
