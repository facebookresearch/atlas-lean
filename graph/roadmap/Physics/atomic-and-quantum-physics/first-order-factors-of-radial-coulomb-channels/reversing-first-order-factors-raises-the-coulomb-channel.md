# Reversing first-order factors raises the Coulomb channel

For $\gamma>0$, let $A_j$ be the physical reduced radial Coulomb operator in $L^2((0,\infty),dr)$ for integral $j\ge0$. It acts as $-u''+[j(j+1)/r^2-\gamma/r]u$ on square-integrable $u$ for which $u,u'$ are locally absolutely continuous and the displayed expression is square integrable. For $j=0$ also impose $\lim_{r\downarrow0}(u(r)-ru'(r))=0$. For each integer $\ell\ge0$, with $c_\ell=\gamma/(2(\ell+1))$ and the closed first-order factor $Q_\ell=-d/dr+(\ell+1)/r-c_\ell$ on its maximal domain, the two operator identities are

$$A_\ell=Q_\ell^*Q_\ell-c_\ell^2 I,\qquad A_{\ell+1}=Q_\ell Q_\ell^*-c_\ell^2 I.$$

Both shifts use $c_\ell$, even in the identity for $A_{\ell+1}$. These equalities include the domains of the operator products; they are not just differential identities on tests supported away from zero.

## Depends on

- [Reduced radial Coulomb operator](../bound-states-of-the-radial-coulomb-equation/reduced-radial-coulomb-operator.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Absolutely continuous function on an interval](../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Maximal first-order radial Coulomb factor](maximal-radial-coulomb-factor.md)
- [Closedness and density of the maximal Coulomb factor](closedness-of-the-radial-factor.md)
- [Endpoint criterion for the adjoint of the Coulomb factor](endpoint-criterion-for-the-coulomb-adjoint.md)

## Proof depends on

- [Kernel of the maximal radial Coulomb factor](kernel-of-the-radial-coulomb-factor.md)
- [Product rule for partial derivatives](../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md): on smooth compactly supported tests the products have potentials $w_\ell^2+w_\ell'$ and $w_\ell^2-w_\ell'$, respectively. Only the inverse-square coefficient changes after subtracting $c_\ell^2$.
- [Polar decomposition of a closed densely defined operator](../../../Analysis/operator-theory/spectral-theory/spectral-measures-and-integrals/polar-decomposition-of-closed-operators.md): apply the closed-operator result to $Q_\ell$ and to its adjoint to obtain self-adjoint nonnegative products. This step alone does not identify which radial boundary condition their domains select.

## Expansion

Attach the half-line extension criterion identifying the physical realizations in Theorem 10.11: uniqueness for positive angular index, and for index zero the boundary condition of Theorem 10.9 selected by the regular vector $u_{0,0}$ in the product domain (pp. 266, 270).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=282), 2nd ed., AMS Graduate Studies in Mathematics 157, §10.4, Theorem 10.11, (10.73)–(10.74) and proof, p. 270; the reduced realization (10.49)–(10.51), p. 266, the Coulomb potential (10.58), p. 267, and the first-order domains (10.69)–(10.70), p. 269.
