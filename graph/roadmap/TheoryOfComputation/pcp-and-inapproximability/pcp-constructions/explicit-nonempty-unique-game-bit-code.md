# Explicit bit code for nonempty unique games

Fix an alphabet size $q$. An explicit game output record has a natural number $V$ of vertices and a nonempty finite list of constraint occurrences. Each occurrence has source and target indices in $[V]$ and a permutation of $[q]$ represented by forward and inverse tables of length $q$, with the two tables inverse to one another on every label. Occurrences are list entries, so repeated entries retain their multiplicity.

The output word first lists $V$, $q$, and the number of constraint occurrences. It then lists, for each occurrence in order, its source, target, and all $q$ values of the forward permutation table. Each natural number $n$ in this list is encoded as $n$ copies of $1$ followed by $0$, and the bit word is the concatenation of these self-delimiting unary codes. The inverse table witnesses that the in-memory table is a permutation but is not serialized.

## Depends on

Nothing named yet.

## Proof depends on

Nothing named yet.

## Related topics

- [Unique games](is-unique-game.md)

## Sources

- Fixed target-record specification at openai/math commit `3344da59991ed94f9ba711217b29c1d760badfa6`: [`PermutationTable`, `Constraint`, and `Instance`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/UniqueGamesTheorem.lean#L5-L35).
- Fixed output-code specification at the same commit: [`encodeWord`, `gameWords`, and `gameBits`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/UniqueGamesTheorem.lean#L145-L170).
