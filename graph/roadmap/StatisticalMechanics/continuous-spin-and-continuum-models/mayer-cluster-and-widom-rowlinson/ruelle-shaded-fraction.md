# Peierls bound on the mean shaded fraction

For $t>0$ put

$$
\varphi(t)=\left(\sum_{m=3}^{\infty} m e^{-mt}\right)^2.
$$

This function is finite and tends to zero as $t\to\infty$. Fix $R,z>0$
with $t=z\delta^2-4\log 3>0$, where $\delta=R/(3\sqrt{2})$.
In every rectangle of $N$ cells with Ruelle's boundary condition, the number
$S$ of shaded cells satisfies

$$
\frac{\mathbb E_{P_\Lambda^A} S}{N}\le \varphi(t).
$$

The fraction refers to the whole rectangle, not to an individually specified cell.

## Depends on

- [Ruelle's grid and boundary condition](ruelle-grid.md): $S$, $N$ and $P_\Lambda^A$.

## Proof depends on

- [Count by length](ruelle-piece-count.md): the number of possible placements.
- [Outer-piece probability](ruelle-outer-piece-probability.md): the probability for each placement.
- [Peierls series](../../gibbs-states-and-phase-transitions/peierls-argument-for-the-ising-model/the-peierls-argument-contour-sums-and-the-long-r/peierls-bound.md): the linear-times-geometric series with ratio $e^{-t}$, here starting at $m=3$.

## Sources

- D. Ruelle, [*Existence of a Phase Transition in a Continuous Classical System*](https://www.ihes.fr/~ruelle/PUBLICATIONS/%5B33%5D.pdf), *Physical Review Letters* **27** (1971), p. 1041, left column, estimate of $\langle S\rangle$ and the normalized bound, continuing at the top of the right column.
