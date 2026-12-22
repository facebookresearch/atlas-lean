# One-step cluster exchanges over a coefficient group ring

Let $D=\mathbb Z[\mathbb P]$, where $\mathbb P$ is a torsion-free abelian group written multiplicatively. The ambient field is isomorphic to a rational function field of rank $n\geq1$ over $\operatorname{Frac}(D)$. A BFZ seed has a cluster $\mathbf x=(x_1,\ldots,x_n)$ that is a transcendence basis, coefficients $p_j^+,p_j^-\in\mathbb P$, and an integer matrix $B=(b_{ij})$ that is sign-skew-symmetric: $b_{ij},b_{ji}$ are both zero or have opposite signs. For a direction $j$, define

$$P_j(\mathbf x)=p_j^+\prod_{b_{ij}>0}x_i^{b_{ij}}+p_j^-\prod_{b_{ij}<0}x_i^{-b_{ij}},\qquad x'_j=P_j(\mathbf x)/x_j.$$

The adjacent cluster $\mathbf x^{(j)}$ retains every $x_i$ except $x_j$, which it replaces by $x'_j$. These data specify the adjacent *cluster*; no choice of the next seed’s coefficient tuple is needed here.

## Depends on

- [Transcendence basis](../../../FieldTheory/transcendental-extensions/transcendence-bases-and-transcendence-degree/transcendence-basis.md)
- [Torsion-free abelian group](../../../GroupTheory/abelian-groups/direct-sum-cancellation-for-torsion-free-abelian/is-torsion-free-add-group.md)

## Proof depends on

None; this page defines the object.

## Expansion

The coefficient-bearing seed needs the group ring and its fraction field.

## Related results

- [Seed mutation without frozen variables](../seed-mutation-and-the-laurent-phenomenon/seed-mutation.md), for the coefficient-free case.
- [Initial cluster of the ambient field](../seed-mutation-and-the-laurent-phenomenon/initial-cluster.md), for the ambient coordinates in the coefficient-free case.

## Sources

- A. Berenstein, S. Fomin and A. Zelevinsky, [*Cluster algebras III: Upper bounds and double Bruhat cells*](https://arxiv.org/pdf/math/0305434v3), arXiv:math/0305434v3 (21 January 2004), §1.1, pp. 2–3, especially (1.1)–(1.3). Published in *Duke Mathematical Journal* 126 (2005), 1–52.
