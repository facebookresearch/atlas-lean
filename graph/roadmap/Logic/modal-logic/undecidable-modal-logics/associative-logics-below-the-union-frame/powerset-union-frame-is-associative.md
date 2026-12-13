# The powerset-union frame is associative

The [powerset-union frame](../algebraic-semantics-of-associative-modal-logics/powerset-union-frame.md), whose points are the subsets of $\mathbb N$ and whose ternary relation $R$ is given by $RXYZ$ if and only if $X = Y \cup Z$, is an [associative frame](../is-associative.md): for all $X, A, B, C \subseteq \mathbb N$, there is $Y \subseteq \mathbb N$ with $X = Y \cup C$ and $Y = A \cup B$ if and only if there is $Z \subseteq \mathbb N$ with $X = A \cup Z$ and $Z = B \cup C$.

## Remarks

The source states, in the proof of Theorem 3.6: "Since the join of a Boolean algebra is associative, and powersets are Boolean algebras, we have $\mathsf A \supseteq \mathsf{BA}_\vee \ni (\mathcal P(\mathbb N), \cup)$, where, we recall, $\mathsf A$ is the class of associative frames." (p. 8), and later lets "$\mathsf{Pow}_\cup$ denote the class of associative frames of the form $(\mathcal P(X), \cup)$" (Section 5, p. 23). It reads a frame given by a function through "When $\cdot : X^2 \to \mathcal P(X)$ is functional (in that $y \cdot z$ is always a singleton), we may treat it as a map $\cdot : X^2 \to X$ and write $x = y \cdot z$ instead of $x \in y \cdot z$." (Remark 2.7, p. 5).

## Depends on

- [The powerset-union frame](../algebraic-semantics-of-associative-modal-logics/powerset-union-frame.md)
- [Is Associative](../is-associative.md)

## Proof depends on

- [Of Semigroup is Associative](../of-semigroup-is-associative.md)

## Sources

- S. B. Knudstorp, "Diamonds and dominoes: impossibility results for associative modal logics", *The Journal of Symbolic Logic*, First View, pp. 1–26, published online 15 October 2026, <https://doi.org/10.1017/jsl.2026.10256>; read in the published open-access version, whose page numbers are used: Section 2, Remark 2.7, p. 5; Section 3, the proof of Theorem 3.6, p. 8; Section 5, p. 23.
