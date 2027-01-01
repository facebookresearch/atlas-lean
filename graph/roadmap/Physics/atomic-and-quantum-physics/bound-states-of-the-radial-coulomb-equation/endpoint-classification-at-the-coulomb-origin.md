# Endpoint classification at the Coulomb origin

Let $\gamma>0$ and let $\ell$ be a nonnegative integer. Write $\tau_\ell$ for the differential expression of the reduced radial Coulomb operator $A_\ell$ on $(0,\infty)$, with measure $dr$. Use its maximal domain $D(\tau_\ell)$, before imposing any boundary condition. For $f,g$ in this domain write

$$
W_0(f,g)=\lim_{r\downarrow0}\bigl(f(r)g'(r)-f'(r)g(r)\bigr).
$$

- If $\ell>0$, zero is limit point: $W_0(f,g)=0$ for every pair in $D(\tau_\ell)$.
- If $\ell=0$, zero is limit circle. There exists a real $v\in D(\tau_0)$ with $v(r)=r$ near zero for which the functional $f\mapsto W_0(v,f)$ on $D(\tau_0)$ is nonzero. Its kernel is $D(A_0)$, so the separated condition is $\lim_{r\downarrow0}(f(r)-rf'(r))=0$.

## Depends on

- [Reduced radial Coulomb operator](reduced-radial-coulomb-operator.md)
- [Maximal domain of the Sturm–Liouville expression](../../../Analysis/ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/boundary-data-for-sturm-liouville-operators/maximal-domain-in-the-weighted-square-integrable-space.md)
- [Endpoint Wronskians on the maximal domain](../../../Analysis/ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/boundary-data-for-sturm-liouville-operators/endpoint-wronskians-on-the-maximal-domain.md)
- [Limit-circle and limit-point endpoints](../../../Analysis/ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/boundary-data-for-sturm-liouville-operators/limit-circle-and-limit-point-by-endpoint-data.md)

## Proof depends on

- [Reducing spherical harmonic channels of a radial potential](../angular-channels-and-the-radial-origin-condition/reducing-spherical-harmonic-channels-of-a-radial-potential.md)
- [Unitary removal of the three-dimensional radial weight](../angular-channels-and-the-radial-origin-condition/unitary-removal-of-the-three-dimensional-radial-weight.md)
- [Origin condition in the full-space radial realization](../angular-channels-and-the-radial-origin-condition/origin-condition-in-the-full-space-radial-realization.md)
- [Lagrange identity at the endpoints](../../../Analysis/ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/boundary-data-for-sturm-liouville-operators/lagrange-identity-at-the-endpoints.md)
- [Vanishing of all endpoint Wronskians characterizes the limit-point case](../../../Analysis/ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/boundary-data-for-sturm-liouville-operators/vanishing-wronskians-at-a-limit-point.md)
- [Integrability of the logarithmic moments](../../../Analysis/special-functions/gamma-function/series-and-integrals-for-the-digamma-function/integrable-on-log-pow-mul-exp-neg.md)

## Expansion

Attach the cutoff lemma for the maximal domain at zero and, for $\ell=0$, a pair of maximal-domain functions with nonzero endpoint Wronskian, the first equal to $r$ near zero.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=235), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §9.1, p. 218, (9.3), (9.5), (9.7), and §9.2, p. 223, definition before (9.18) and (9.20), for the domain, Wronskian and endpoint conventions; §10.4, pp. 266–267, (10.50)–(10.51), (10.58), for the radial operator and its boundary condition. The classification for the Coulomb expression is derived here.
