# Randomized nomination rules

Let $N$ be a set of agents. A *lottery* over $N$ is a family $\delta = (\delta_i)_{i \in N}$ of real numbers with $\delta_i \ge 0$ for every $i$, only finitely many of them nonzero, and $\sum_{i \in N} \delta_i = 1$. Write $\Delta(N)$ for the set of lotteries. A *randomized nomination rule* is a function $\varphi : N^N_- \to \Delta(N)$ that assigns a lottery to each [nomination profile](nomination-profile.md) $x$. Agent $i$ wins at $x$ with probability $\varphi_i(x)$.

The nomination model takes $N$ finite with $|N| \ge 2$, but the definition makes sense for any $N$. For $N$ empty there is no randomized rule, since there is one profile and no lottery.

## Sources

- R. Holzman and H. Moulin, "Impartial Nominations for a Prize", *Econometrica* 81(1) (2013), 173–196, <https://doi.org/10.3982/ECTA10523>. Section 4, p. 188: Definition 4.
