# The powerset-union frame is associative

The [powerset-union frame](../algebraic-semantics-of-associative-modal-logics/powerset-union-frame.md), whose points are the subsets of $\mathbb N$ and whose ternary relation $R$ is given by $RXYZ$ if and only if $X = Y \cup Z$, is an [associative frame](../is-associative.md): for all $X, A, B, C \subseteq \mathbb N$, there is $Y \subseteq \mathbb N$ with $X = Y \cup C$ and $Y = A \cup B$ if and only if there is $Z \subseteq \mathbb N$ with $X = A \cup Z$ and $Z = B \cup C$.

## Remarks

The source's claims beyond the statement above. In the proof of Theorem 3.6 (p. 8) the source places $(\mathcal P(\mathbb N), \cup)$ in the class $\mathsf A$ of associative frames because joins in a Boolean algebra are associative and every powerset is a Boolean algebra, and Section 5 (p. 23) writes $\mathsf{Pow}_\cup$ for the class of associative frames $(\mathcal P(X), \cup)$. Remark 2.7 (p. 5) lets a frame whose operation $\cdot : X^2 \to \mathcal P(X)$ always yields a singleton be treated as a map $X^2 \to X$, with $x = y \cdot z$ written for $x \in y \cdot z$.

## Depends on

- [The powerset-union frame](../algebraic-semantics-of-associative-modal-logics/powerset-union-frame.md)
- [Is Associative](../is-associative.md)

## Proof depends on

- [Of Semigroup is Associative](../of-semigroup-is-associative.md)

## Sources

- S. B. Knudstorp, "Diamonds and dominoes: impossibility results for associative modal logics", *The Journal of Symbolic Logic*, First View, pp. 1–26, published online 15 October 2026, <https://doi.org/10.1017/jsl.2026.10256>; read in the published open-access version, whose page numbers are used: Section 2, Remark 2.7, p. 5; Section 3, the proof of Theorem 3.6, p. 8; Section 5, p. 23.
