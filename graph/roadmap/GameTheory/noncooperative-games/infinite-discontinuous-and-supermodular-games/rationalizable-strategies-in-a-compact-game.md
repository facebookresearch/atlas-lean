# Rationalizable strategies in a game with compact metric strategy sets

Let $G=(N,(S_i)_{i\in N},(u_i)_{i\in N})$ be a strategic game with finite player set $N$ in which every $S_i$ is a nonempty compact metrizable space and every $u_i\colon S\to\mathbb{R}$ is bounded and Borel measurable. A family $(R_i)_{i\in N}$ of sets $R_i\subseteq S_i$ is rationalizable if for every player $i$ and every $s_i\in R_i$ there is a Borel probability measure $\mu$ on $S_{-i}=\prod_{j\ne i}S_j$ that assigns probability one to a Borel subset of $R_{-i}=\prod_{j\ne i}R_j$ and satisfies

$$
\int_{S_{-i}}u_i(s_i,s_{-i})\mathrm{d}\mu(s_{-i})\ge\int_{S_{-i}}u_i(s_i',s_{-i})\mathrm{d}\mu(s_{-i})\quad\text{for every } s_i'\in S_i .
$$

A strategy $s_i\in S_i$ is rationalizable if $s_i\in R_i$ for some rationalizable family $(R_j)_{j\in N}$.

## Depends on

- [Strategic Game](../../not-yet-classified/part-02/strategic-game/strategic-game.md)

## Sources

- Paul Milgrom and John Roberts, "Rationalizability, Learning, and Equilibrium in Games with Strategic Complementarities", *Econometrica* 58(6):1255–1277, 1990, [doi:10.2307/2938316](https://doi.org/10.2307/2938316), Section 2, p. 1264.
