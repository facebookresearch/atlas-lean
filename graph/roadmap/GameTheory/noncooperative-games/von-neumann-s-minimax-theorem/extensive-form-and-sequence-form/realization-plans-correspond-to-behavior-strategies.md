# Realization plans correspond to behavior strategies

Consider an extensive-form game in which every action set is finite and nonempty, and assume player $i$ has [perfect recall](perfect-recall.md). Let $S_i$ be the set of sequences of $i$'s own moves that occur on some path of the game, including the empty sequence $\emptyset$. The *realization vector* of a behavior strategy $\beta$ of $i$ assigns to each $s \in S_i$ the product of the probabilities that $\beta$ gives to the moves in $s$. Then a vector $x \in \mathbb{R}^{S_i}$ is a [realization plan](sequence-form-and-realization-plans.md), that is, satisfies $x(\emptyset) = 1$, $x \ge 0$ and $\sum_{c \in C_h} x(\sigma_h c) = x(\sigma_h)$ at every information set $h$ of $i$ that occurs after the sequence $\sigma_h$, if and only if $x$ is the realization vector of some behavior strategy of $i$.

## Sources

- Bernhard von Stengel, "Equilibrium Computation for Two-Player Games in Strategic and Extensive Form", Algorithmic Game Theory, Cambridge University Press, 2007.
- Y. Shoham and K. Leyton-Brown, *Multiagent Systems*, Revision 1.1 (2010), <https://www.masfoundations.org/download.html>, §5.2.3, Definitions 5.2.8 and 5.2.9 and the recovery of behavior, pp. 136–138, for games of perfect recall. The statement above, assuming only player $i$'s perfect recall, is derived here.
