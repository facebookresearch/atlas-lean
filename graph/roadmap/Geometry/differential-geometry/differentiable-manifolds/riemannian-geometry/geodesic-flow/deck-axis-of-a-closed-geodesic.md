# A closed geodesic lifts to an axis of its deck transformation

Let $(M,g)$ be a closed connected smooth Riemannian surface of strictly negative Gaussian
curvature. Give its universal cover $p:X\to M$ the lifted metric and write $d_X$ for the induced
distance. Let $c$ be a nontrivial free homotopy class of loops, $\ell=\mathcal L_g(c)$ its
marked length and $\gamma:\mathbb R\to M$ its unit-speed closed geodesic, parametrised so that
$\gamma|_{[0,\ell]}$ traverses the class $c$.

For any lift $a:\mathbb R\to X$ of $\gamma$, let $h$ be the deck transformation sending $a(0)$
to $a(\ell)$. Then $a$ is an axis of $h$: for every $s,t\in\mathbb R$,

$$
d_X(a(s),a(t))=|s-t|,\qquad h(a(t))=a(t+\ell).
$$

In particular $a([0,\ell))$ is a fundamental segment on this axis for the cyclic group generated
by $h$. If $\gamma$ traverses a geodesic of least period $\ell_0$ exactly $k$ times, where $k$ is a
positive integer, then $\ell=k\ell_0$ and $h=h_0^k$, where $h_0$ sends $a(0)$ to $a(\ell_0)$.

## Depends on

- [Marked length spectrum](../../../../../Analysis/operator-theory/microlocal-anosov-dynamics/geodesic-x-ray-and-spectral-rigidity/marked-length-spectrum-and-burns-katok-conjecture.md)
- [Universal cover](../../../../../Topology/algebraic-topology/covering-spaces-and-quotient-coverings/universal-cover.md)
- [Deck transformation group](../../../../../Topology/algebraic-topology/deck-transformation-groups/deck-transformation-group.md)
- [Closed geodesic](../../../../metric-geometry/geodesics-in-metric-spaces/is-closed-geodesic.md)
- [Geodesic rays and lines](../sphere-theorem/comparison-geometry/busemann-function-and-lines.md)

## Proof depends on

- [Shortest geodesics in a free homotopy class](shortest-geodesics-in-a-free-homotopy-class.md), for a unit-speed representative with the full marked period.
- [Recognising a path lift](../../../../../Topology/algebraic-topology/homotopy-theory/homotopy-lifting-for-covering-spaces/recognizing-a-path-lift.md)
- [Loop monodromy as a deck transformation](../../../../../Topology/algebraic-topology/deck-transformation-groups/fundamental-group-mul-equiv-deck-smul.md), with the starting lift fixed.
- [Transitivity of the deck action on a fibre](../../../../../Topology/algebraic-topology/deck-transformation-groups/exists-deck-smul-eq.md) and [uniqueness from the image of one point](../../../../../Topology/algebraic-topology/deck-transformation-groups/deck-eq-of-smul-eq.md)
- [Metric and geodesic completeness](../hopf-rinow-theorem/hopf-rinow.md)
- [Cartan–Hadamard theorem](../sphere-theorem/comparison-geometry/cartan-hadamard-theorem.md)

## Expansion

Check the lifting and marking conventions against the sources, including the distinction between the period of the chosen loop and the least period.

## Related topics

- [Displacement and axes of an isometry](../../../../metric-geometry/nonpositive-curvature/cat-0-spaces/displacement-and-axes-of-an-isometry.md), for the relation between axes and least displacement.

## Sources

- J. Gallier and J. Quaintance, *Differential Geometry and Lie Groups: A Computational Perspective*, vol. I, 9 October 2025, §18.2, Propositions 18.5–18.6, pp. 534–535 (not read; unverified), for covering metrics and geodesic lifts.
- M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer, 1999 (not read; unverified), for axes and translations.
- B. de Smit, R. Gornet and C. J. Sutton, *Sunada’s method and the covering spectrum*, J. Differential Geom. **86** (2010), no. 3, §2, Example 2.4 (not read; unverified), for the conjugacy marking and lengths.
