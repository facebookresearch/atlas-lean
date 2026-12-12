# A common idempotent exponent for syntactic equivalence

For every regular word language $R$ over a finite alphabet $\Gamma$, there is a positive integer $\omega$ such that, for every word $w\in\Gamma^*$, the powers $w^\omega$ and $w^{2\omega}$ are syntactically equivalent for $R$. That is, for every pair of context words $u,v\in\Gamma^*$,

$$
uw^\omega v\in R \quad\Longleftrightarrow\quad uw^{2\omega}v\in R.
$$

The same exponent works for all words and both contexts.

## Proof idea

The syntactic classes form a finite semigroup under concatenation. If this semigroup has $m$ elements, the powers of each element eventually cycle, and $m!$ is an exponent at which every element has an idempotent power.

## Depends on

- [Regular word languages](../../../regular-languages/automata-and-expressions/kleene-s-theorem/is-regular-iff-exists-regex.md)
- [Syntactic equivalence](../../../regular-languages/syntactic-monoids/syntactic-monoid/syntactic-rel.md)

## Proof depends on

- [Regular languages have finite syntactic monoids](../../../regular-languages/syntactic-monoids/transition-monoids-and-regularity/finite-syntactic-monoid-of-is-regular.md)

## Sources

- E. Kopczyński, “Invisible Pushdown Languages”, *LICS 2016*, pp. 867–872, [doi:10.1145/2933575.2933579](https://doi.org/10.1145/2933575.2933579), Lemma 4.3; [arXiv:1511.00289v1](https://arxiv.org/abs/1511.00289v1), Lemma 3.3 and its proof.
