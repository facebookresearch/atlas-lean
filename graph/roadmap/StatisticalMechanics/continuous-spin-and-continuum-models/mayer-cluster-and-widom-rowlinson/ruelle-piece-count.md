# Counting contour pieces in Ruelle's rectangle

Fix $R>0$ and a rectangle $\Lambda$ of $N$ cells with Ruelle's boundary
condition. For each positive integer $\ell$, let $n_\Lambda(\ell)$ count the
distinct pieces of $\ell$ edges that can occur in the contour of an allowed
configuration. Count a piece as a set of grid edges, with different placements
counted separately. Then

$$
n_\Lambda(\ell)<N\,3^{2\ell}.
$$

## Depends on

- [Ruelle's grid](ruelle-grid.md): the rectangle and allowed configurations.
- [Contour pieces](ruelle-contour-pieces.md): grouping of components and edge length.

## Proof depends on

- [Euler's theorem for finite connected graphs](../../gibbs-states-and-phase-transitions/peierls-argument-for-the-ising-model/euler-circuits-and-single-dual-circuits-for-plan/exists-closed-eulerian.md): closed edge traversals of the individual boundary components.

## Sources

- D. Ruelle, [*Existence of a Phase Transition in a Continuous Classical System*](https://www.ihes.fr/~ruelle/PUBLICATIONS/%5B33%5D.pdf), *Physical Review Letters* **27** (1971), p. 1040, (1).
