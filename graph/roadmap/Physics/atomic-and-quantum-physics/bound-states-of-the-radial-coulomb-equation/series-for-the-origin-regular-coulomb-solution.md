# Series coefficients of the origin-regular Coulomb solution

For $k=2\ell+1$ and $j=\gamma/(2\sqrt{-\lambda})-(\ell+1)$ at $\lambda<0$, take the solution of $xv''+(k+1-x)v'+jv=0$ given near zero by $v(x)=\sum_{i\ge0}v_i x^i$ with $v_0=1$. Its coefficients satisfy

$$
v_{i+1}=\frac{i-j}{(i+1)(i+k+1)}v_i,
\qquad
v_i=\frac{1}{i!}\prod_{m=0}^{i-1}\frac{m-j}{m+k+1}.
$$

The reduced radial function $u(r)=x^{\ell+1}e^{-x/2}v(x)$, $x=2\sqrt{-\lambda}\,r$, is square integrable near zero and obeys the origin condition when $\ell=0$.

## Depends on

- [Reduced radial Coulomb operator](reduced-radial-coulomb-operator.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)
- [Kummer's confluent hypergeometric function](../../../Analysis/special-functions/hypergeometric-functions/generalized-hypergeometric-series/confluent-hypergeometric.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on


- [Kummer reduction at negative radial energy](negative-energy-kummer-reduction.md)
- [Coefficient comparison in the radial Kummer equation](kummer-series-coefficient-comparison.md)
- [Finite product for the normalized Kummer recurrence](kummer-recurrence-finite-product.md)
- [Square integrability of the regular Coulomb branch at zero](regular-coulomb-local-square-integrability.md)
- [Origin boundary condition for the regular Coulomb branch at zero orbital index](regular-coulomb-origin-boundary.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=281), 2nd ed., AMS Graduate Studies in Mathematics 157, §10.4, pp. 268–269, (10.67), its endpoint behavior and the two coefficient displays in the proof of Theorem 10.10.
