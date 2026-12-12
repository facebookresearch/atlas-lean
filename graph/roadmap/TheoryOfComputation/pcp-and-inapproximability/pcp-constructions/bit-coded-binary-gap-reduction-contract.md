# Bit-coded binary gap-reduction contract for translation unique games

For reals $\varepsilon,\delta$, a bit-coded binary gap reduction consists of all the following data, fixed before the raw input word is quantified:

- an alphabet size $q\ge2$, a dimension $s\ge1$, and a bijection $[q]\simeq\mathbb F_2^s$, hence $q=2^s$;
- a map from every raw binary word to an explicit nonempty unique game over $[q]$;
- for every output, a zero-one bipartite orientation, occurrence-wise simplicity, and the translation-only property in the fixed coordinates;
- a deterministic machine with finite control and finitely many finite-alphabet stacks that computes the explicit game bit code in time polynomial in the raw input length.

A constraint occurrence is satisfied exactly when its permutation sends the source-vertex label to the target-vertex label. For every word in the canonical framed satisfiable three-slot CNF language, some labeling satisfies at least a fraction $1-\varepsilon$ of the output occurrences. For every word outside that language, including malformed words, every labeling satisfies at most a fraction $\delta$. The satisfied fraction is the real-valued satisfied-occurrence count divided by the nonzero list length.

## Depends on

- [Canonical framed three-slot CNF language](canonical-framed-three-slot-cnf-language.md)
- [Explicit bit code for nonempty unique games](explicit-nonempty-unique-game-bit-code.md)
- [Zero-one bipartite orientation of a unique game](zero-one-bipartite-unique-game.md)
- [Occurrence-wise simplicity of a unique game](occurrence-wise-simple-unique-game.md)
- [Translation-only unique-game instances](translation-only-unique-game-instance.md)
- [Satisfaction of one unique-game edge](ug-edge-sat.md)
- [Satisfied-edge count of a labelling](ug-sat-count.md)
- [Finite-alphabet TM2 with binary input and output](../../turing-machines/multi-tape-and-multi-stack/finite-alphabet-tm2-binary-abi.md)

## Proof depends on

Nothing named yet.

## Sources

- Fixed `BinaryGapReduction` specification at openai/math commit `3344da59991ed94f9ba711217b29c1d760badfa6`: [challenge lines 182–224](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/UniqueGamesTheorem.lean#L182-L224).
- [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/UniqueGamesTheorem.json) fixing the challenge theorem and permitting only `propext`, `Quot.sound`, and `Classical.choice`.
