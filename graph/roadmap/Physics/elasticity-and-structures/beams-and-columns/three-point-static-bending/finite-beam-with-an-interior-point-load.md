# Static point-load problem with two simple supports

Take a uniform beam on $0\le x\le L$, with positive constant bending stiffness $EI$. A downward force of magnitude $F>0$ is applied at the interior point $a$, where $0<a<L$. With upward displacement $y$ positive, the static Euler–Bernoulli model is

$$EI\,y^{(4)}=-F\delta_a\quad\text{on }(0,L),\qquad y(0)=y''(0)=y(L)=y''(L)=0.$$

The point load is a distribution: on a smooth test function $\phi$ its right-hand side has value $-F\phi(a)$. The pins impose zero deflection and zero curvature, not zero slope. The independent variable is position along the beam.

## Depends on

- [Is Simply Supported Solution](../prismatic-members/is-simply-supported-solution.md): use the two pin conditions only; the constant distributed-load equation and global classical regularity there are not the point-load model.
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Test function on an open set](../../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md): the load acts by evaluation on smooth compactly supported test functions.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.11, §6.4.4, equation, sign convention, Figure 6.4 and endpoint conditions on p. 317; §6.4.2, point-mass sampling on p. 314, where the delta function is treated informally as a generalized function used under an integral. The test-function reading of the point load is this page's.
