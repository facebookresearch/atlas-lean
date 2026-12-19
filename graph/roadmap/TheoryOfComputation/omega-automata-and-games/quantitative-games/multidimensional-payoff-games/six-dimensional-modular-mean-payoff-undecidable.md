# Undecidability of six-dimensional modular mean-payoff games

No algorithm decides, given a hierarchical weighted recursive game with six integer weight coordinates, exactly three modules and at most one exit per module, whether player 1 has a modular winning strategy from the initial entry. Hierarchical means that calls are not recursive. Player 1 must use the same local strategy on each fresh invocation of a module. Against every unrestricted strategy of player 2, the resulting infinite play must have lower mean payoff at least zero in each of the six coordinates.

## Proof sketch

Chatterjee and Velner reduce zero reachability at a player-1 vertex in a game over $\mathbb Z^2$ to the modular strategy problem. The constructed initial module alternates calls to two single-exit modules, neither of which makes any calls. The construction uses $2k+2$ coordinates for a $k$-dimensional reachability game, hence six when $k=2$. Its two strategy lemmas give opposite directions of the equivalence: a reachability win yields a modular win, and a reachability loss rules one out.

## Depends on

- [Vector-weighted recursive game graphs](vector-weighted-recursive-game-graphs.md)
- [Winning modular strategies for vector mean payoff](winning-modular-vector-mean-payoff.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of zero reachability at a player-1 vertex in two dimensions](two-dimensional-zero-reachability-undecidable.md)
- [The three-module game for integer-vector reachability](three-module-reachability-construction.md)
- [A reachability loss rules out a modular mean-payoff win](reachability-loss-rules-out-modular-win.md)
- [A reachability win gives a modular mean-payoff win](reachability-win-gives-modular-win.md)
- [Decidability transfers along mapping reductions](../../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- K. Chatterjee and Y. Velner, [“Hyperplane separation technique for multidimensional mean-payoff games”](https://doi.org/10.1016/j.jcss.2017.04.005), *Journal of Computer and System Sciences* 88 (2017), 236–259; [conference version](https://doi.org/10.1007/978-3-642-40184-8_35), *CONCUR 2013*, LNCS 8052, 500–515. [arXiv:1210.3141v2](https://arxiv.org/abs/1210.3141v2), §4.1, Theorem 4 and Lemmas 16–18 (numbering of this version).
