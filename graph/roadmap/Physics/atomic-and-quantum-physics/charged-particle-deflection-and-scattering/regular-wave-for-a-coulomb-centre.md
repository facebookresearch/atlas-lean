# Regular wave for a Coulomb centre

Let $m,\hbar,k>0$, $\kappa\in\mathbb R\setminus\{0\}$, $E=\hbar^2 k^2/(2m)$ and $\eta=m\kappa/(\hbar^2 k)$. With $r=\sqrt{x^2+y^2+z^2}$ and the incident direction along the positive $z$ axis, the stationary equation

$$
-\frac{\hbar^2}{2m}\Delta\psi+\frac{\kappa}{r}\psi=E\psi\qquad(r>0)
$$

has the following solution, regular at the origin in the sense of a finite continuous extension:

$$
\psi(x,y,z)=e^{ikz}e^{-\pi\eta/2}\Gamma(1+i\eta)\,{}_1F_1(-i\eta;1;ik(r-z)).
$$

Here $\Delta$ is the sum of the three second coordinate derivatives, $\Gamma$ is Euler's gamma function and ${}_1F_1$ is the complex confluent hypergeometric function. The incident branch has unit leading amplitude at each fixed polar angle $0<\theta<\pi$.

## Depends on

- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md): the radial coordinate $r$.
- [A derivative vector at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/a-derivative-vector-at-a-point.md): derivatives of the complex wave along real coordinate lines.
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md): the extension at the origin.
- [Complex exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential.md)
- [Euler gamma function of a complex variable](../../../Analysis/special-functions/gamma-function/euler-gamma-function/complex-gamma.md)
- [Generalized hypergeometric function](../../../Analysis/special-functions/hypergeometric-functions/generalized-hypergeometric-series/generalized-hypergeometric-value.md)

## Proof depends on

- [Fréchet derivative of a square root](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/geometry-and-regularity-of-first-derivatives/frechet-derivative-of-a-square-root.md): the first derivatives of $r$ away from the origin.
- [Derivative of an integer power over a normed field](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-an-integer-power.md): the squares of the coordinates and the reciprocal of $r$.
- [Derivative of a difference](../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/local-normal-form-of-holomorphic-functions/derivative-of-a-difference.md): the coordinate $r-z$.
- [Chain rule for derivatives of functions of one variable over normed fields](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): the complex functions composed with real coordinate curves.
- [Derivative of a product of functions with values in a normed algebra](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)
- [The complex exponential is holomorphic and equal to its own derivative](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Kummer equation for the complex hypergeometric series](../../../Analysis/special-functions/hypergeometric-functions/generalized-hypergeometric-series/kummer-equation-for-the-complex-hypergeometric-series.md): the entire solution with value $1$ at argument zero.
- [A function with a derivative at a point is continuous there](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/a-function-with-a-derivative-at-a-point-is-continuous-there.md)
- [Two branches of Kummer asymptotics on the positive imaginary axis](../../../Analysis/special-functions/hypergeometric-functions/generalized-hypergeometric-series/two-branches-of-kummer-asymptotics-on-the-positive-imaginary-axis.md): for the incident normalization at $R=k(r-z)\to+\infty$.
- [Principal value of a complex power](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/principal-value-of-a-complex-power.md)
- [Combining logarithmic magnitude and phase](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-complex-logarithm/combining-logarithmic-magnitude-and-phase.md): the principal logarithm.
- [Principal argument on the positive imaginary axis](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/argument-on-the-positive-imaginary-axis.md)
- [The complex gamma function has no zeros away from its poles](../../../Analysis/special-functions/gamma-function/gamma-function-no-zeros.md): the gamma denominators of the two branches.
- [Addition law for the complex exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/addition-law-for-the-complex-exponential.md)
- [Modulus of the complex exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md)

## Sources

- M. C. Li, [*Spheroidal analysis of Coulomb scattering*](https://vtechworks.lib.vt.edu/server/api/core/bitstreams/558c3697-5405-47b2-9b4b-f0aa1d4ea41a/content#page=6), *J. Math. Phys.* 15 (1974), §2, (2.2)–(2.4) and (2.8), pp. 570–571, for the equation and $A=2\eta$; §4, (4.1), the text below (4.3) and (4.4), p. 574, for the solution, regularity and normalization. The common unit-flux factor $v^{-1/2}$ is removed, where $v$ is the incident speed.
- Historical credit: W. Gordon, [*Über den Stoß zweier Punktladungen nach der Wellenmechanik*](https://doi.org/10.1007/BF01351302), *Z. Phys.* 48 (1928), pp. 180–191 (not read; unverified).
