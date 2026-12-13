# The finite-word test in the pushdown modular game reduction

The reduction takes two deterministic pushdown automata $P_1,P_2$ on finite words over an alphabet $\Sigma$. In the main module player 1 chooses a fresh challenge letter $a_i$, for $i=1$ or $2$. Both choices call the same word generator. Let $\sharp$ be a fresh marker. The entry of the main module, the call, the entry of the generator and its sink all carry this marker. On a branch that generates $w\in\Sigma^*$ and reaches the sink, the labels through the sink are therefore

$$
\sharp\;a_i\;\sharp\;\sharp\;w\;\sharp.
$$

The specification uses $a_i$ to select $P_i$, simulates it on $w$, and tests for a final state at the last marker. The obligation is to construct a **deterministic** pushdown automaton for the infinite-word winning condition, effectively from $P_1,P_2$. Show that the closing-marker test respects determinism: for a given state and stack top, an enabled $\varepsilon$-move excludes a move that reads the marker. Specify how a local rule extends to a legal modular strategy wherever a move is required, including at the sink if it is a player position. Account for plays reaching the marker and for plays generating letters forever. Establish both that a common accepted finite word gives a winning modular strategy and that every winning modular strategy yields such a word.

## Depends on

- [Modular games on recursive game graphs](modular-games-on-recursive-game-graphs.md)
- [Deterministic pushdown automaton](../../../context-free-languages/grammars-and-pushdown-automata/deterministic-context-free-languages/is-deterministic.md)

## Proof depends on

- [The caller's challenge is invisible to the word generator](hidden-challenge-in-the-word-generator.md)

## Sources

- I. De Crescenzo, S. La Torre and Y. Velner, [“Visibly Pushdown Modular Games”](https://doi.org/10.4204/EPTCS.161.22), *GandALF 2014*, EPTCS 161, §2, p. 264 (winning conditions) and §3, pp. 264–265 (the construction and Figure 2 immediately before Theorem 1).
