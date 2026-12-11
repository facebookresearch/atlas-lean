# Modular games on recursive game graphs

A modular strategy chooses moves from the history of the current module activation. In the reduction below, player 1 chooses a language in the caller, while player 0 must generate a word in the callee without seeing that choice.

- [Modular games on recursive game graphs](modular-games-on-recursive-game-graphs.md)
- [Intersection emptiness for deterministic pushdown automata is undecidable](deterministic-pushdown-intersection-emptiness.md)
- [The caller's challenge is invisible to the word generator](hidden-challenge-in-the-word-generator.md)
- [The finite-word test in the pushdown modular game reduction](finite-word-test-in-the-game-reduction.md)
- [Undecidability of modular games with deterministic pushdown specifications](undecidability-with-deterministic-pushdown-specifications.md)

The two stacks need not move together: the specification may change its stack independently of a call or return in the game. In the visibly pushdown problem, by contrast, the specification reads each label tagged as a call, return, or internal move. Its [stack operations](../../../context-free-languages/visibly-pushdown-languages/visibly-pushdown-automata.md) follow those tags. For deterministic or universal specifications with [Büchi](../../emptiness-of-b-chi-automata/mem-language-iff.md) or co-Büchi acceptance, the strategy problem is [EXPTIME](../../../complexity-classes/time-and-space-complexity-classes/exp.md)-complete; for nondeterministic Büchi or co-Büchi specifications it is in 2EXPTIME.

## Sources

- I. De Crescenzo, S. La Torre and Y. Velner, [“Visibly Pushdown Modular Games”](https://doi.org/10.4204/EPTCS.161.22), *GandALF 2014*, EPTCS 161, pp. 260–274: §3, Figure 2 and Theorem 1; §4, Theorems 2–4. [Conference text](https://arxiv.org/pdf/1408.5969v1); [journal version](https://doi.org/10.1016/j.ic.2016.07.007), *Information and Computation* 253 (2017), 204–223.
