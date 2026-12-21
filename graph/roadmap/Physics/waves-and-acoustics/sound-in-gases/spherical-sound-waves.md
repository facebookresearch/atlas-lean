# Incoming and outgoing spherical sound waves

Let $c>0$ be the constant sound speed in a uniform gas at rest. In the linear, adiabatic, inviscid model consider a real velocity potential $\phi(x,t)=h(r,t)$, where $r=|x|>0$ for $x\in\mathbb R^3$ and $t\in\mathbb R$. Assume $h$ is jointly $C^2$ and that $\phi$ solves the source-free equation $\partial_t^2\phi=c^2\Delta\phi$ away from the origin.

There are real $C^2$ profiles $F,G$ on $\mathbb R$ such that

$$
\phi(x,t)=\frac{F(t-r/c)+G(t+r/c)}{r}.
$$

The first term travels outwards and the second inwards. The representation imposes no condition at the centre.

## Depends on

- [Velocity potential for linear sound in three dimensions](acoustic-velocity-potential.md): the equation for the potential, not an initial-value prescription.
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Euclidean Laplacian in terms of the radial profile](../../../Analysis/potential-theory/fundamental-solutions-of-the-laplacian/laplacian-in-terms-of-the-radial-profile.md): dimension three at each fixed time.
- [Product rule](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md): apply it to $rh$.
- [Wave operator in characteristic coordinates](../../../Analysis/partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/wave-coordinates-and-two-characteristic-traces/wave-operator-in-the-two-linear-characteristic-coordinates.md): use the open half-plane $r>0$.
- [Mean value theorem](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): each characteristic slice is an interval.
- [Derivative with respect to the upper endpoint](../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md): take a primitive of the one-variable derivative.
- [Chain rule in one variable](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): rescale the two profile arguments.

## Sources

- H. Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb), 6th ed. (1932), Dover printing (1945), Art. 285 (8)–(11), p. 490; compare Art. 286 (21), p. 492 for the additional centre condition. The profiles absorb the change from $r\mp ct$ to $t\mp r/c$ and the reversal of Lamb's potential sign. The domain and $C^2$ regularity specify the classical solution away from the centre.
- D. Tong, [*Fluid Mechanics*](https://www.damtp.cam.ac.uk/user/tong/fluids/fluids.pdf#page=157), Cambridge lecture notes, PDF dated 10 June 2026, §4.4.4, p. 153, radial displays after (4.75): the same directions and argument conventions for density, with $4\pi$ included in the denominator there.
