# For a nonempty CW complex $X$ and $n \ge 1$, the quotient $X^n/X^{n-1}$ is homeomorphic to a wedge of $n$-spheres, one for each $n$-cell, via the characteristic maps

Let $X$ be a nonempty CW complex with $n$-skeleta $X^n$, and let $n \ge 1$. Let $\Phi_\alpha\colon D^n_\alpha \to X^n$ be the characteristic maps of the $n$-cells. If $X$ has at least one $n$-cell, the composite $\bigsqcup_\alpha D^n_\alpha \to X^n \to X^n/X^{n-1}$ induces a homeomorphism

$$\Big(\bigsqcup_\alpha D^n_\alpha\Big)\Big/\Big(\bigsqcup_\alpha S^{n-1}_\alpha\Big) \xrightarrow{\ \cong\ } X^n/X^{n-1}.$$

The left side is the wedge sum $\bigvee_\alpha D^n_\alpha/S^{n-1}_\alpha$, a wedge of $n$-spheres with one sphere for each $n$-cell. If there are no $n$-cells, then $X^n = X^{n-1}$ and $X^n/X^{n-1}$ is a point, the empty wedge.

## Proof sketch

By construction of a CW complex, $X^n$ is obtained from $X^{n-1}$ by attaching the $n$-cells. So $X^n$ is the quotient of $X^{n-1} \sqcup \bigsqcup_\alpha D^n_\alpha$ that identifies each $x \in S^{n-1}_\alpha$ with its image under the attaching map. Since a composite of quotient maps is a quotient map, both $X^n/X^{n-1}$ and $(\bigsqcup D^n_\alpha)/(\bigsqcup S^{n-1}_\alpha)$ are quotients of this disjoint union by the relation collapsing $X^{n-1} \sqcup \bigsqcup S^{n-1}_\alpha$ to a point. Hence the induced bijection is a homeomorphism. Finally, $D^n/S^{n-1} \cong S^n$.

## Depends on

- [Wedge sum of a family of pointed spaces](../../homotopy-theory/cones-and-suspensions/wedge-sum.md)
- [Unit sphere](../../../../Geometry/convex-geometry/convex-bodies/ulam-s-floating-body-problem/s.md)
- [CW complexes](../../homotopy-theory/cw-complex.md)
- [Homeomorphism](../../../topological-spaces/homeomorphism.md)
- [Coinduced topology and the quotient topology](../../../topological-spaces/lattice-of-topologies-and-induced-topologies/quotient-topology.md)

## Proof depends on

- [The composite of two quotient maps is a quotient map](../../../topological-spaces/composition-quotient-maps-quotient.md)
- [The quotient of the closed disk by its boundary sphere is a sphere](../../homotopy-theory/cones-and-suspensions/disk-modulo-boundary-sphere.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
- Allen Hatcher, *Algebraic Topology*, authors' online edition <https://pi.math.cornell.edu/~hatcher/AT/AT.pdf> (PDF of 26 October 2022, the text of the 2015 reprinting, SHA-256 bebb3032bf9021b956da3bd070eb6c67dc662cf849be9cdf6679f677560e5618), read: Chapter 0, Example 0.3, p. 6, and “Wedge Sum,” p. 10.
