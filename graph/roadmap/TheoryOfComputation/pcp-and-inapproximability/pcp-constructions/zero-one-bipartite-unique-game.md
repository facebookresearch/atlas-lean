# Zero-one bipartite orientation of a unique game

A finite constraint-list game has a zero-one bipartite orientation when there is a side map from its vertices to $\{0,1\}$ such that the source of every constraint occurrence has side $0$ and the target of every occurrence has side $1$. Isolated vertices may have either side.

## Depends on

- [Explicit bit code for nonempty unique games](explicit-nonempty-unique-game-bit-code.md)

## Proof depends on

Nothing named yet.

## Sources

- Fixed `SimpleBipartite` specification at openai/math commit `3344da59991ed94f9ba711217b29c1d760badfa6`, specifically its side, source-side, and target-side fields: [challenge lines 182–198](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/UniqueGamesTheorem.lean#L182-L198).
