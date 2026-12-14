# Existence of Nash equilibria in concurrent terminal-reward games is not recursively enumerable

The set of concurrent fourteen-player terminal-reward games that have a Nash equilibrium at all, with no constraint on the
payoff, is not recursively enumerable.

**Theorem.** The set of initialised concurrent $14$-player terminal-reward games $(\mathcal{G}, s_0)$, in the sense of
[concurrent limit-average games](concurrent-limit-average-games-and-their-nash-eq.md), that have a Nash equilibrium in
randomized strategies is not recursively enumerable. In particular, whether such a game has a Nash equilibrium is undecidable.

For turn-based games the question is trivial, since every turn-based game has a Nash equilibrium; the hardness of the plain
existence question comes from simultaneous moves.

## Depends on

- [Concurrent limit-average games and their Nash equilibria](concurrent-limit-average-games-and-their-nash-eq.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Recognizability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Halting is undecidable](../../../computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [Constrained Nash equilibria in limit-average games are not recursively enumerable](constrained-nash-equilibria-in-limit-average-gam.md)
- [The hide-or-run game has no Nash equilibrium](the-terminal-reward-game-without-a-nash-equilibrium.md)

## Sources

- M. Ummels and D. Wojtczak, "The complexity of Nash equilibria in limit-average games", in *CONCUR 2011 – Concurrency Theory*, Lecture Notes in Computer Science 6901, pp. 482–496, Springer, 2011, doi:10.1007/978-3-642-23217-6_32; Section 7 of the version arXiv:1109.6220v1 (Corollary 26 and its proof, p. 29, which refers to the proof of Corollary 10, p. 14), and Section 3 (Example 1, the game without Nash equilibrium).
