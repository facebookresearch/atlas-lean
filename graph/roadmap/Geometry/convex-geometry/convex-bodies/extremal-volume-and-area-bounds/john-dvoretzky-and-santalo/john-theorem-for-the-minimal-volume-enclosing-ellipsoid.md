# John's theorem for the minimal-volume enclosing ellipsoid

Let $d \ge 1$ and let $C \subset \mathbb R^d$ be a convex body, that is, a compact [convex set](../../../convex-set.md) with nonempty interior. Suppose that the closed Euclidean unit ball $\mathbb B = \{x : \|x\| \le 1\}$ contains $C$ and has the least volume among all [ellipsoids](../../../../../Analysis/convex-analysis-and-variations/ellipsoid-method/ellipsoid.md) that contain $C$. Then there are points $u_1, \dots, u_M$ of $C$ with $\|u_i\| = 1$, the contact points of $C$ with the boundary of $\mathbb B$, where $M \le d(d + 1)/2 + 1$, and weights $\mu_1, \dots, \mu_M \ge 0$ with $\sum_{i=1}^{M} \mu_i = 1$, such that

$$
x = d \sum_{i=1}^{M} \mu_i \langle x, u_i \rangle\, u_i \qquad \text{for every } x \in \mathbb R^d ,
$$

that is, $\sum_{i=1}^{M} \mu_i\, u_i u_i^{\top} = I_d / d$.

## Remarks

The source's claims beyond the statement above. The source states the result for any convex set whose minimal-volume enclosing ellipsoid is the unit ball of a norm derived from some scalar product (Section 5.1, Theorem 5.1, p. 66). The source notes that John's theorem is an if and only if, and that it uses only the direction stated in its Theorem 5.1 (Section 5.1, after Theorem 5.1, p. 66).

## Sources

- S. Bubeck and N. Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic Multi-armed Bandit Problems*, Foundations and Trends in Machine Learning 5(1) (2012), 1–122, doi:10.1561/2200000024; the version read is arXiv:1204.5721v2, whose page numbers are those of the journal version, Section 5.1, Theorem 5.1, p. 66, which states the result for a convex set whose minimal-volume enclosing ellipsoid is the unit ball of some inner product, as one direction of John's characterization, and refers for a proof to K. Ball, *An Elementary Introduction to Modern Convex Geometry* (1997) (not read; unverified). The statement takes a convex body, where the source says a convex set, and the Euclidean inner product, where the source allows the unit ball of any inner product.
- S. Bubeck, N. Cesa-Bianchi and S. M. Kakade, *Towards Minimax Policies for Online Linear Optimization with Bandit Feedback*, Proceedings of the 25th Annual Conference on Learning Theory (COLT 2012), JMLR Workshop and Conference Proceedings 23 (2012); the version read is arXiv:1202.3079v1, Section 3, Theorem 3, which states the same result.
