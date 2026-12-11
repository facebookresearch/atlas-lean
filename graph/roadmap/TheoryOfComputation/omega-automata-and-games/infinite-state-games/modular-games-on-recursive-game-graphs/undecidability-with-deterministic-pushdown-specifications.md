# Undecidability of modular games with deterministic pushdown specifications

There is no algorithm that, given a recursive game graph $G$ and a deterministic pushdown automaton $P$ specifying its winning condition, decides whether player 0 has a winning modular strategy. Such a strategy chooses each move using only the local history of the current module activation. It must make the word of vertex labels belong to the language of $P$ on every play conforming to it, whichever moves player 1 makes. The stack of $P$ need not follow the calls and returns of $G$.

## Proof sketch

De Crescenzo, La Torre and Velner reduce deciding whether two deterministic context-free languages share a word to the strategy question. Player 1 chooses which language to test before calling a module controlled by player 0. The caller's choice selects the test seen by the specification but is hidden from the generator's modular strategy. Thus the proof requires one word to pass both tests, not one word for each challenge.

## Depends on

- [Modular games on recursive game graphs](modular-games-on-recursive-game-graphs.md)
- [Deterministic pushdown automaton](../../../context-free-languages/grammars-and-pushdown-automata/deterministic-context-free-languages/is-deterministic.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of deterministic pushdown intersection emptiness](deterministic-pushdown-intersection-emptiness.md)
- [The finite-word test in the pushdown modular game reduction](finite-word-test-in-the-game-reduction.md)

## Sources

- I. De Crescenzo, S. La Torre and Y. Velner, [“Visibly Pushdown Modular Games”](https://doi.org/10.4204/EPTCS.161.22), *GandALF 2014*, EPTCS 161, pp. 260–274: §2 (modular strategies and winning conditions), §3, Theorem 1 and the preceding reduction, pp. 264–265. [Conference text](https://arxiv.org/pdf/1408.5969v1); [journal version](https://doi.org/10.1016/j.ic.2016.07.007), *Information and Computation* 253 (2017), 204–223.
