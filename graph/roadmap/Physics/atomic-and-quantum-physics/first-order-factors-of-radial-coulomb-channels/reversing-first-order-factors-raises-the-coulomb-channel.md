# Reversing first-order factors raises the Coulomb channel

For $\gamma>0$, let $A_j$ be the physical reduced radial Coulomb operator in $L^2((0,\infty),dr)$ for integral $j\ge0$. It acts as $-u''+[j(j+1)/r^2-\gamma/r]u$ on square-integrable $u$ for which $u,u'$ are locally absolutely continuous and the displayed expression is square integrable. For $j=0$ also impose $\lim_{r\downarrow0}(u(r)-ru'(r))=0$. For each integer $\ell\ge0$, with $c_\ell=\gamma/(2(\ell+1))$ and the closed first-order factor $Q_\ell=-d/dr+(\ell+1)/r-c_\ell$ on its maximal domain, the two operator identities are

$$A_\ell=Q_\ell^*Q_\ell-c_\ell^2 I,\qquad A_{\ell+1}=Q_\ell Q_\ell^*-c_\ell^2 I.$$

Both shifts use $c_\ell$, even in the identity for $A_{\ell+1}$. These equalities include the domains of the operator products; they are not just differential identities on tests supported away from zero.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Absolutely continuous function on an interval](../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [First-order Coulomb factor and its adjoint](first-order-coulomb-factor-and-its-adjoint.md)

## Proof depends on

- [Product rule for partial derivatives](../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md): on smooth compactly supported tests the products have potentials $w_\ell^2+w_\ell'$ and $w_\ell^2-w_\ell'$, respectively. Only the inverse-square coefficient changes after subtracting $c_\ell^2$.
- [Polar decomposition of a closed densely defined operator](../../../Analysis/operator-theory/spectral-theory/spectral-measures-and-integrals/polar-decomposition-of-closed-operators.md): apply the closed-operator result to $Q_\ell$ and to its adjoint to obtain self-adjoint nonnegative products. This step alone does not identify which radial boundary condition their domains select.
- [Square integrability at the free radial endpoints](free-radial-endpoint-integrability.md)
- [The regular Coulomb vector belongs to the first-order product domain](regular-coulomb-vector-in-product-domain.md)

## Expansion

Attach the half-line extension criteria used in Theorems 10.9 and 10.11 (pp. 266, 270). Let $S_j$ be the radial Coulomb expression restricted to smooth compactly supported functions on $(0,\infty)$, and let $T_{j,\max}$ act by that expression on the maximal domain, without an endpoint condition.

- Attach the identification $S_j^*=T_{j,\max}$ and the Weyl limit-point/limit-circle extension criteria (Teschl §§9.1–9.2, including Theorem 9.6). Justify the passage from the free endpoint calculation to the Coulomb expression with potential $-\gamma/r$, using the unchanged three-dimensional Hamiltonian domain and the radial reduction in Theorems 10.2 and 10.9.
- For every integer $j\ge 1$, establish that both endpoints are limit point and deduce that the maximal realization is the unique self-adjoint extension of $S_j$. This also applies to every raised channel $j=\ell+1$.
- For $j=0$, establish that zero is limit circle and infinity is limit point, and attach the parametrization by a Wronskian condition at zero. Verify that $u_{0,0}$ belongs to $\operatorname{Dom}(T_{0,\max})$ but not to the domain of the graph closure of $S_0$. Show that, on the maximal domain, $\lim_{r\downarrow0}\bigl(u_{0,0}(r)u'(r)-u_{0,0}'(r)u(r)\bigr)=0$ is equivalent to $\lim_{r\downarrow0}(u(r)-ru'(r))=0$, the condition in (10.51). This identifies the unique extension whose domain contains the regular vector already known to lie in the product domain.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=282), 2nd ed., AMS Graduate Studies in Mathematics 157, §10.4, Theorem 10.11, (10.73)–(10.74) and proof, p. 270; the reduced realization (10.49)–(10.51), p. 266, the Coulomb potential (10.58), p. 267, and the first-order domains (10.69)–(10.70), p. 269.
