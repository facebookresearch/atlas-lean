# Simple conformal loop ensemble ($\mathrm{CLE}_\kappa$)

A simple conformal loop ensemble in a proper simply connected planar domain is a nontrivial, conformally invariant random collection of disjoint, non-nested simple loops satisfying local finiteness and the conformal restriction domain Markov property.

Let $D \subsetneq \mathbb{C}$ be a proper simply connected planar domain. A **non-nested simple loop configuration** in $D$ is a countable collection $\Gamma = (\gamma_j)_{j \in J}$ of pairwise disjoint simple closed curves (Jordan curves) contained in $D$ such that no loop surrounds another loop of $\Gamma$ and no loop intersects $\partial D$.

A family of probability laws $(\mathbb{P}_D)$ on non-nested simple loop configurations $\Gamma$ in proper simply connected planar domains $D \subsetneq \mathbb{C}$ is a **simple conformal loop ensemble** if it satisfies:

1. **Non-triviality:** $\mathbb{P}_D(\Gamma \ne \emptyset) > 0$.
2. **Conformal invariance:** For every conformal bijection $\varphi : D \to D'$, the image $\varphi(\Gamma)$ under $\mathbb{P}_D$ has law $\mathbb{P}_{D'}$.
3. **Local finiteness:** When $D$ is bounded, for every $\varepsilon > 0$ almost surely only finitely many loops of $\Gamma$ have Euclidean diameter exceeding $\varepsilon$.
4. **Conformal restriction (domain Markov property):** For every simply connected subdomain $D' \subsetneq D$, let $D'^*$ denote the random open set obtained from $D'$ by removing the closures of the interiors of all loops of $\Gamma$ that intersect $D \setminus D'$. Conditionally on the set of all loops of $\Gamma$ intersecting $D \setminus D'$ (and hence on $D'^*$), the remaining loops of $\Gamma$ inside each connected component $U$ of $D'^*$ are conditionally independent and distributed according to $\mathbb{P}_U$.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Sheffield and W. Werner, *Conformal loop ensembles: the Markovian characterization and the loop-soup construction*, Ann. of Math. (2) 176 (2012), 1827–1917, [Annals of Mathematics](https://doi.org/10.4007/annals.2012.176.3.8), Section 2.1.
