# Regular separation of two word languages

Let $K$ and $L$ be languages over the same finite alphabet $\Sigma$. A *regular separator* of $K$ from $L$ is a regular word language $R\subseteq\Sigma^*$ such that

$$
K\subseteq R \qquad\text{and}\qquad L\cap R=\varnothing.
$$

The languages are *regularly separable* if such an $R$ exists: a finite automaton must accept every word of $K$ and reject every word of $L$. Its answer on words in neither language is unrestricted.

## Depends on

- [Regular word languages and their finite automata](../../../regular-languages/automata-and-expressions/kleene-s-theorem/is-regular-iff-exists-regex.md)

## Proof depends on

None.

## Sources

- E. Kopczyński, “Invisible Pushdown Languages”, *LICS 2016*, pp. 867–872, [doi:10.1145/2933575.2933579](https://doi.org/10.1145/2933575.2933579); [arXiv:1511.00289v1](https://arxiv.org/abs/1511.00289v1), Definition 2.1.
