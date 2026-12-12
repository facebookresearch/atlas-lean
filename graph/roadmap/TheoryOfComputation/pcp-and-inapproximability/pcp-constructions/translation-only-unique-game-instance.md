# Translation-only unique-game instances

Fix natural numbers $q,s$ and a bijection between the label set $[q]$ and the binary vector space $\mathbb F_2^s$. A unique-game instance is translation-only in these coordinates when, for every constraint occurrence $e$, there is a vector $b_e\in\mathbb F_2^s$ such that for every label $z\in[q]$,

$$
\operatorname{coord}(\pi_e(z))=\operatorname{coord}(z)+b_e.
$$

The shift may depend on the occurrence, but the coordinate bijection is fixed for the whole instance.

## Depends on

- [Explicit bit code for nonempty unique games](explicit-nonempty-unique-game-bit-code.md)

## Proof depends on

Nothing named yet.

## Sources

- Fixed binary-coordinate and translation-instance specification at openai/math commit `3344da59991ed94f9ba711217b29c1d760badfa6`: [`BinaryLinear.Vector` and `IsTranslationInstance`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/UniqueGamesTheorem.lean#L124-L143).
