# For a nonempty CW complex $X$ and $n \ge 1$, the quotient $X^n/X^{n-1}$ is homeomorphic to a wedge of $n$-spheres, one for each $n$-cell, via the characteristic maps

Let $X$ be a nonempty CW complex with $n$-skeleta $X^n$, and let $n \ge 1$. Let $\Phi_\alpha\colon D^n_\alpha \to X^n$ be the characteristic maps of the $n$-cells. If $X$ has at least one $n$-cell, the composite $\bigsqcup_\alpha D^n_\alpha \to X^n \to X^n/X^{n-1}$ induces a homeomorphism

$$\Big(\bigsqcup_\alpha D^n_\alpha\Big)\Big/\Big(\bigsqcup_\alpha S^{n-1}_\alpha\Big) \xrightarrow{\ \cong\ } X^n/X^{n-1}.$$

The left side is the wedge sum $\bigvee_\alpha D^n_\alpha/S^{n-1}_\alpha$, a wedge of $n$-spheres with one sphere for each $n$-cell. If there are no $n$-cells, then $X^n = X^{n-1}$ and $X^n/X^{n-1}$ is a point, the empty wedge.

## Proof sketch

By construction of a CW complex, $X^n$ is obtained from $X^{n-1}$ by attaching the $n$-cells. So $X^n$ is the quotient of $X^{n-1} \sqcup \bigsqcup_\alpha D^n_\alpha$ that identifies each $x \in S^{n-1}_\alpha$ with its image under the attaching map. Since a composite of quotient maps is a quotient map, both $X^n/X^{n-1}$ and $(\bigsqcup D^n_\alpha)/(\bigsqcup S^{n-1}_\alpha)$ are quotients of this disjoint union by the relation collapsing $X^{n-1} \sqcup \bigsqcup S^{n-1}_\alpha$ to a point. Hence the induced bijection is a homeomorphism. Finally, $D^n/S^{n-1} \cong S^n$.

## Expansion

A good expansion of this node links each result it uses: Unit $n$-sphere $S^n = \{x \in \mathbb{R}^{n+1} : \|x\| = 1\}$ with the subspace topology; Wedge sum of a family of pointed topological spaces; The quotient $D^n/S^{n-1}$ of the closed $n$-disc by its boundary sphere is homeomorphic to $S^n$.

## Depends on

- [CW complexes](../../../homotopy-theory/cw-complex.md)
- [Homeomorphism](../../../../topological-spaces/homeomorphism.md)
- [Coinduced topology and the quotient topology](../../../../topological-spaces/lattice-of-topologies-and-induced-topologies/quotient-topology.md)

## Proof depends on

- [The composite of two quotient maps is a quotient map](../../../../topological-spaces/composition-quotient-maps-quotient.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
