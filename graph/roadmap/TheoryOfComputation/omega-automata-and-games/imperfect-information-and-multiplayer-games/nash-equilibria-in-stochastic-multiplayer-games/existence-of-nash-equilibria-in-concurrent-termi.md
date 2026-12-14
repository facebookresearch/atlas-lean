# Existence of Nash equilibria in concurrent terminal-reward games is not recursively enumerable

The set of concurrent fourteen-player terminal-reward games that have a Nash equilibrium at all, with no constraint on the
payoff, is not recursively enumerable.

**Theorem.** The set of initialised concurrent $14$-player terminal-reward games $(\mathcal{G}, s_0)$, in the sense of
[concurrent limit-average games](concurrent-limit-average-games-and-their-nash-eq.md), that have a Nash equilibrium in
randomized strategies is not recursively enumerable. In particular, whether such a game has a Nash equilibrium is undecidable.

For turn-based games the question is trivial, since every turn-based game has a Nash equilibrium; the hardness of the plain
existence question comes from simultaneous moves.

## Proof

(Derived here from the source's proof of Corollary 26, which refers to its proof of Corollary 10.) The proof removes the payoff constraint from the [reduction for turn-based games](constrained-nash-equilibria-in-limit-average-gam.md), following the source's proof of Corollary 10 with the game of Example 1 in place of the game of Example 2 and reward $0$ for player $0$ in each state of the added game, as the source's proof of Corollary 26 does. Let $(\mathcal{G}, s_0)$ be a turn-based $14$-player terminal-reward game from that reduction. Let $\mathcal{G}'$ be the disjoint union of $\mathcal{G}$, of the two-player terminal-reward game $\mathcal{G}_1$ with initial state $s_1$, which [has no Nash equilibrium](the-terminal-reward-game-without-a-nash-equilibrium.md), and of a new initial state $s_0'$ controlled by player $0$, from which she can play either to $s_0$ or to $s_1$, and in which every player receives reward $0$. The two players of $\mathcal{G}_1$ are two players of $\mathcal{G}$ other than player $0$, and player $0$ receives reward $0$ in every state of $\mathcal{G}_1$. All other rewards at the terminal states of $\mathcal{G}_1$ are those of $\mathcal{G}_1$ for its two players and $0$ for the remaining players, so $\mathcal{G}'$ is a concurrent $14$-player terminal-reward game. The game $\mathcal{G}'$ has a Nash equilibrium if and only if $(\mathcal{G}, s_0)$ has a Nash equilibrium in which player $0$ receives expected payoff at least $0$, that is, if and only if the simulated two-counter machine does not halt. Indeed, in a Nash equilibrium of $\mathcal{G}'$ player $0$ cannot play to $s_1$ with positive probability, since the two strategies of the players of $\mathcal{G}_1$ would then form a Nash equilibrium of $(\mathcal{G}_1, s_1)$; so she plays to $s_0$, the profile restricted to $\mathcal{G}$ is a Nash equilibrium of $(\mathcal{G}, s_0)$, and her payoff there is at least the reward $0$ she would get by playing to $s_1$. Conversely a Nash equilibrium of $(\mathcal{G}, s_0)$ in which player $0$ gets at least $0$, extended by playing to $s_0$ at $s_0'$ and by arbitrary strategies in $\mathcal{G}_1$, is a Nash equilibrium of $\mathcal{G}'$. Hence the non-halting problem, which is not recursively enumerable because halting is recursively enumerable and undecidable, reduces to the existence of a Nash equilibrium.

## Depends on

- [Concurrent limit-average games and their Nash equilibria](concurrent-limit-average-games-and-their-nash-eq.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Recognizability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Halting is undecidable](../../../computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [Constrained Nash equilibria in limit-average games are not recursively enumerable](constrained-nash-equilibria-in-limit-average-gam.md)
- [The terminal-reward game of de Alfaro, Henzinger and Kupferman has no Nash equilibrium](the-terminal-reward-game-without-a-nash-equilibrium.md)

## Sources

- M. Ummels and D. Wojtczak, "The complexity of Nash equilibria in limit-average games", in *CONCUR 2011 – Concurrency Theory*, Lecture Notes in Computer Science 6901, pp. 482–496, Springer, 2011, doi:10.1007/978-3-642-23217-6_32; Section 7 of the version arXiv:1109.6220v1 (Corollary 26 and its proof, p. 29, which refers to the proof of Corollary 10, p. 14), and Section 3 (Example 1, the game without Nash equilibrium).
