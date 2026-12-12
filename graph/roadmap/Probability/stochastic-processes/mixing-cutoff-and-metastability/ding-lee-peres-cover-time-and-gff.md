# Ding-Lee-Peres: cover times are governed by the Gaussian free field

The cover time of random walk on any finite connected graph is, up to universal constants, the number of edges times the squared expected maximum of the Gaussian free field.

**Theorem (Ding–Lee–Peres).** There is a universal constant $C\ge1$ such that the following holds. Let $G=(V,E)$ be a finite connected graph, fix $v_0\in V$, and let $(\eta_v)_{v\in V}$ be the Gaussian free field on $G$ pinned at $v_0$, the centered Gaussian process with $\eta_{v_0}=0$ and $\mathbb E[(\eta_u-\eta_v)^2]=R_{\mathrm{eff}}(u,v)$, where $R_{\mathrm{eff}}$ is the effective resistance with unit conductances. Let $t_{\mathrm{cov}}(G)=\max_{x}\mathbb E_x[\text{cover time}]$ for simple random walk on $G$. Then

$$\frac1C\,|E|\Bigl(\mathbb E\max_{v\in V}\eta_v\Bigr)^2\le t_{\mathrm{cov}}(G)\le C\,|E|\Bigl(\mathbb E\max_{v\in V}\eta_v\Bigr)^2 .$$

Moreover there is a deterministic polynomial-time algorithm computing $t_{\mathrm{cov}}(G)$ up to a universal constant factor.

## Expansion

Relate commute times to effective resistances and express hitting-time metrics through the Gaussian free field. Prove the upper bound by a chaining argument along a majorizing-measure tree, using Matthews-type bounds at each scale. Prove the lower bound through blanket times and the generalized Ray-Knight isomorphism linking local times to the Gaussian free field. The algorithm follows from Talagrand's majorizing-measure characterization of the expected supremum.

## Depends on

- [Discrete Gaussian free field on a finite graph with zero Dirichlet boundary](../../random-fields/gaussian-free-field/discrete-gaussian-free-field.md)
- [Cover probability of simple random walk](../../random-walks/recurrence-and-walks-on-graphs-and-groups/cover-times-of-random-walks-on-graphs/cover-prob.md)

## Proof depends on

- [Green-function covariance of the discrete GFF](../../random-fields/gaussian-free-field/dgff-green-function-covariance.md)
- [Majorizing measure theorem](../../high-dimensional-probability/generic-chaining-and-gaussian-processes/majorizing-measure.md)
- [Commute-time identity](../../../GraphTheory/algebraic-graph-theory/spanning-trees-electrical-networks-and-sandpiles/effective-resistance-and-electrical-networks/commute-time-identity.md)
- [Matthews' bounds on cover times](matthews-cover-time-bounds.md)

## Sources

- J. Ding, J. R. Lee and Y. Peres, Cover times, blanket times, and majorizing measures, Annals of Mathematics 175 (2012), 1409-1471, Theorem 1.1, <https://doi.org/10.4007/annals.2012.175.3.8>.
