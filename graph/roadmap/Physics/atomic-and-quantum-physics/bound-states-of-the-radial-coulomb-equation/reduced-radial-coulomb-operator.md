# Reduced radial Coulomb operator

Fix a coupling $\gamma>0$ and an orbital index $\ell\in\{0,1,\ldots\}$. In the radial coordinate $r>0$ write $u(r)=rR(r)$, where $R$ is the radial factor in three dimensions. The reduced operator $A_\ell$ on $L^2((0,\infty),dr)$ acts by

$$
A_\ell u=-u''+\left(\frac{\ell(\ell+1)}{r^2}-\frac{\gamma}{r}\right)u.
$$

Its domain consists of square-integrable $u$ for which $u,u'$ have locally absolutely continuous representatives and the displayed expression is square integrable. For $\ell=0$ one also requires $\lim_{r\downarrow0}(u(r)-ru'(r))=0$; there is no such additional condition for $\ell>0$.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Absolutely continuous function on an interval](../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=278), 2nd ed., AMS Graduate Studies in Mathematics 157, §10.4, pp. 265–267, (10.45), (10.48)–(10.51), Theorem 10.9 and the attractive Coulomb choice (10.58); §2.7, p. 95, (2.117).

## Related topics

- [Radial Schrödinger operator for hydrogen-like atoms](../../../Chemistry/quantum-chemistry-and-spectroscopy/angular-momentum-rigid-rotor-and-hydrogen-like-a/radial-residual.md)
