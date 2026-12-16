# Hofbauer-Sandholm survival of dominated strategies

Hofbauer and Sandholm proved that eliminating strictly dominated strategies is not a robust prediction of evolutionary dynamics: every continuous dynamic satisfying mild payoff-monotonicity and innovation requirements lets some strictly dominated strategy persist.

**Setting.** A single population chooses among four pure strategies; the state space is the simplex $X=\Delta(\{1,2,3,4\})\subset\mathbb{R}^4$. A population game is a continuous map $F:X\to\mathbb{R}^n$ with Nash equilibrium set $NE(F)$ and best-response set $B^F(x)=\arg\max_i F_i(x)$. An evolutionary dynamic assigns to each game the vector field $V^F(x)=g(F(x),x)$ on $X$, where $g$ maps $\mathbb{R}^n\times X$ into the tangent directions of $X$ that keep $X$ forward invariant. The requirements are:

- (C) Continuity: $g$ is Lipschitz continuous.
- (NS) Nash stationarity: $V^F(x)=0$ if and only if $x\in NE(F)$.
- (PC) Positive correlation: $V^F(x)\ne 0$ implies $V^F(x)\cdot F(x)>0$.
- (IN) Innovation: if $x\notin NE(F)$, $x_i=0$ and $i\in B^F(x)$, then $V^F_i(x)>0$.

**Theorem (Hofbauer and Sandholm 2011).** For every evolutionary dynamic satisfying (C), (NS), (PC) and (IN) there exist a population game $F$, a pure strategy $d$ strictly dominated by another pure strategy $j$ (that is, $F_j(x)>F_d(x)$ for all $x\in X$), and a nonempty open set $O\subseteq X$ such that every solution of $\dot x=V^F(x)$ with $x(0)\in O$ satisfies

$$
\liminf_{t\to\infty}x_d(t)>0 .
$$

**Conventions.** Condition (PC) excludes survival caused by noise that repels solutions from the boundary. Imitative dynamics such as the replicator dynamic violate (NS) and (IN), which is why their elimination results do not contradict the theorem.

## Depends on

None.

## Proof depends on

- [Sandholm's potential games with continuous player sets](sandholm-population-potential-games.md)

## Expansion

- Build a three-strategy hypnodisk game that coincides with a coordination game near its unique equilibrium and with an anticoordination game far from it; the potential-game Lyapunov argument under (PC) and (NS) traps solutions in an annulus free of equilibria, where they cycle.
- Add an identical twin of one strategy; (IN) and (C) ensure that the twin carries positive mass along the cycling attractor.
- Lower the twin's payoffs uniformly by a small $\varepsilon>0$; continuation of attractors under small perturbations of the Lipschitz vector field keeps an attractor on which the now strictly dominated twin has share bounded away from zero.

## Sources

- Hofbauer, J., and Sandholm, W. H. (2011). Survival of dominated strategies under evolutionary dynamics. Theoretical Economics 6, 341-377. [doi:10.3982/te771](https://doi.org/10.3982/te771)
