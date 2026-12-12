# Occurrence-wise simplicity of a unique game

Index the entries of a finite constraint list by their occurrence positions. The list is occurrence-wise simple when the map sending each occurrence to its ordered pair of source and target vertices is injective. Thus two distinct list entries never have the same ordered endpoints, even when their permutation tables differ.

## Depends on

- [Explicit bit code for nonempty unique games](explicit-nonempty-unique-game-bit-code.md)

## Proof depends on

Nothing named yet.

## Sources

- Fixed `SimpleBipartite` specification at openai/math commit `3344da59991ed94f9ba711217b29c1d760badfa6`, specifically `endpoints_injective`: [challenge lines 182–198](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/UniqueGamesTheorem.lean#L182-L198).
