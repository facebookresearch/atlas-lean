# The upper bound from the adjacent Laurent rings

Take a BFZ seed $\Sigma$ of rank $n\ge 1$ over $D=\mathbb Z[\mathbb P]$, where $\mathbb P$ is a torsion-free abelian group. Write $\mathbf x$ for the initial cluster and $\mathbf x^{(j)}$ for the cluster obtained by the exchange in direction $j$. Write $\mathcal L_D(\mathbf y)$ for the Laurent ring of $\mathbf y$ over $D$ inside the ambient field $\mathcal F$.

The **upper bound at $\Sigma$** is the following $D$-subalgebra of $\mathcal F$:

$$
U(\Sigma)=\mathcal L_D(\mathbf x)\cap
\bigcap_{j=1}^n\mathcal L_D(\mathbf x^{(j)}).
$$

An element of $\mathcal F$ belongs to this intersection if and only if it has a Laurent expression over $D$ in each of these $n+1$ clusters. Only the initial cluster and its immediate neighbors enter the definition.

## Depends on

- [One-step cluster exchanges over a coefficient group ring](one-step-exchanges.md)
- [The Laurent ring of a cluster over the coefficient group ring](cluster-laurent-ring.md)

## Proof depends on

- The intersection itself is the definition. For the membership characterization use `Algebra.mem_iInf` in [Membership in an indexed intersection of subalgebras](../../algebras-and-differentials/generators-and-presentations-of-algebras/membership-in-a-subalgebra-intersection.md), with one index for the initial cluster and one for each direction.
- [The Laurent ring of a cluster](cluster-laurent-ring.md), for the expression over $D$ required at each index.

## Sources

- A. Berenstein, S. Fomin and A. Zelevinsky, [*Cluster algebras III: Upper bounds and double Bruhat cells*](https://arxiv.org/pdf/math/0305434v3), *Duke Mathematical Journal* **126** (2005), 1–52. Locations in arXiv:math/0305434v3 (21 January 2004): §1.1, Definition 1.1 and the membership description immediately following it, p. 3.
