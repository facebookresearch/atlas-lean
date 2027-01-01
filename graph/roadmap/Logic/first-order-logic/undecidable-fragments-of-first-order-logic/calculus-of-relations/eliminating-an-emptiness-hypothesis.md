# Eliminating an emptiness hypothesis from a relation inclusion

Let $t,s,u$ be [existential relation terms with closure](positive-and-existential-relation-terms.md) in converse normal form over the same finite alphabet. For any set $\Gamma$ of equations in this language, $\Gamma\models t\le s$ means that the inclusion holds in every relational model satisfying all of $\Gamma$.

**Lemma.** An assumption that $u$ denotes the empty relation can be removed by enlarging the right side of the inclusion:

$$
\Gamma\cup\{u=0\}\models t\le s
\quad\Longleftrightarrow\quad
\Gamma\models t\le s\cup(\top\cdot u\cdot\top).
$$

Here $\top$ is the full relation. No consistency assumption on $\Gamma$ is needed.

## Depends on

- [Positive and existential relation terms with closure](positive-and-existential-relation-terms.md)

## Proof depends on

None.

## Sources

- Y. Nakamura, *Existential Calculi of Relations with Transitive Closure: Complexity and Edge Saturations*, LICS 2023, [arXiv:2304.12079v1](https://arxiv.org/abs/2304.12079v1), Section III-A (syntax and semantics) and Section VI, Lemma 49 and its proof (p. 12).
