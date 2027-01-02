# Finite coefficients of a substituted implicit series over the rationals

Let $R$ be a commutative ring containing $\mathbb Q$ as a unital subring. Let $w=(w_i)_{i\in I}$ be a family of indeterminates indexed by any set $I$. Take $G,H\in R[[z,w]]$. Assume $G(0,0)=G_z(0,0)=0$, with subscript denoting formal differentiation in the first variable. Let $\phi\in R[[w]]$ be the unique solution of $\phi=G(\phi,w)$ with $\phi(0)=0$. For a finitely supported $\alpha\in\mathbb N^{(I)}$, set $w^\alpha=\prod_i w_i^{\alpha_i}$ and $|\alpha|=\sum_i\alpha_i$. Brackets extract the indicated monomial coefficient. With $\zeta$ denoting the first indeterminate,

$$
\begin{aligned}
[w^\alpha]H(\phi(w),w)={}&[w^\alpha]H(0,w)\\
&+\sum_{m=1}^{2|\alpha|-1}\frac{1}{m}[\zeta^{m-1}w^\alpha]\left(H_\zeta(\zeta,w)G(\zeta,w)^m\right).
\end{aligned}
$$

For $\alpha=0$ the sum is empty and the coefficient is $H(0,0)$.

## Depends on

- [Commutative ring with identity](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Subring containing the identity](../../../../Algebra/rings-and-fields/subring-with-identity.md), for the copy of the rationals in the coefficient ring.
- [A unit derivative gives a unique implicit formal series](a-unique-solution-with-zero-constant-term.md)
- [Iterated partial derivative of a multivariate power series](../../partial-derivatives-of-multivariate-power-series/iterated-pderiv.md), for a single derivative in the first variable.
- [Admissible families for formal substitution](../coefficientwise-substitution-of-power-series/admissible-families.md)

## Proof depends on

- [Coefficients with an auxiliary fixed-point parameter](auxiliary-parameter-coefficients.md)
- [The cutoff for the differentiated summand](cutoff-for-the-differentiated-summand.md)
- [Finiteness of the contributions to one coefficient](../coefficientwise-substitution-of-power-series/finite-contributions.md)
- [The coefficient of a multivariate formal substitution](../coefficientwise-substitution-of-power-series/coefficient-formula.md)
- [A unit derivative gives a unique implicit formal series](a-unique-solution-with-zero-constant-term.md)

## Expansion

Show that each parameter coefficient is a polynomial in $t$, including the constant coefficient when $\alpha=0$. Prove that evaluating these polynomials at $t=1$ respects the two substitutions into $G$ and $H$. Use uniqueness to identify the specialized fixed point. This is not evaluation of arbitrary formal series in $t$ at one.

## Related results

- [A division-free coefficient formula for a substituted implicit series](coefficient-extraction-without-division.md)
- [Hermite's diagonal form of Lagrange inversion without side conditions](../coeff-mul-pow-eq-coeff-of-eq-x-mul-subst.md)

## Sources

- Alan D. Sokal, [*A Ridiculously Simple and Explicit Implicit Function Theorem*](https://www.mat.univie.ac.at/~slc/wpapers/s61Asokal2.pdf), *Séminaire Lotharingien de Combinatoire* **61A** (2009), B61Ad, final version of 15 July 2009, §3, Theorem 3.6, pp. 13–14, equation (3.15) and the specialization after (3.17) on p. 14.
