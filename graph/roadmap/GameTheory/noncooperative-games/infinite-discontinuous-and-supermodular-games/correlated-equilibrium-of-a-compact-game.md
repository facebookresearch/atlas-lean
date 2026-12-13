# Correlated equilibrium of a game with compact metric strategy sets

Let $G=(N,(S_i)_{i\in N},(u_i)_{i\in N})$ be a strategic game with finite player set $N$ in which every $S_i$ is a nonempty compact metrizable space and every $u_i\colon S\to\mathbb{R}$ is bounded and Borel measurable. A Borel probability measure $\mu$ on $S=\prod_{i\in N}S_i$ is a correlated equilibrium of $G$ if for every player $i$ and every Borel measurable map $d\colon S_i\to S_i$

$$
\int_S u_i(d(s_i),s_{-i})\mathrm{d}\mu(s)\le\int_S u_i(s)\mathrm{d}\mu(s).
$$

## Depends on

- [Strategic Game](../../not-yet-classified/part-02/strategic-game/strategic-game.md)

## Sources

- Sergiu Hart and David Schmeidler, "Existence of Correlated Equilibria", *Mathematics of Operations Research* 14(1):18–25, 1989, [doi:10.1287/moor.14.1.18](https://doi.org/10.1287/moor.14.1.18), Theorem 2(ii) (countably additive correlated equilibrium on compact metric spaces).
- Robert J. Aumann, "Correlated Equilibrium as an Expression of Bayesian Rationality", *Econometrica* 55(1):1–18, 1987, [doi:10.2307/1911154](https://doi.org/10.2307/1911154) (finite-game Bayesian formulation).
- Paul Milgrom and John Roberts, "Rationalizability, Learning, and Equilibrium in Games with Strategic Complementarities", *Econometrica* 58(6):1255–1277, 1990, [doi:10.2307/2938316](https://doi.org/10.2307/2938316), Section 2, pp. 1264–1265 (correlated equilibria of supermodular games).
