# Translation-only unique-game instances

Fix natural numbers $q,s$ and a bijection $\operatorname{coord}:[q]\to\mathbb F_2^s$. For every constraint occurrence $e$, let $\pi_e$ be the permutation of $[q]$ given by that occurrence's forward table. A unique-game instance is translation-only in these coordinates when there is, for every $e$, a vector $b_e\in\mathbb F_2^s$ such that for every label $z\in[q]$,

$$
\operatorname{coord}(\pi_e(z))=\operatorname{coord}(z)+b_e.
$$

The shift may depend on the occurrence, but the coordinate bijection is fixed for the whole instance.

## Depends on

- [Explicit nonempty unique games and their bit code](explicit-nonempty-unique-game-bit-code.md)

## Proof depends on

None.

## Sources

- Fixed binary-coordinate and translation-instance specification at openai/math commit `3344da59991ed94f9ba711217b29c1d760badfa6`: [`BinaryLinear.Vector` and `IsTranslationInstance`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/UniqueGamesTheorem.lean#L124-L143).
