# Coefficients with an auxiliary fixed-point parameter

Let $R$ be a commutative ring containing $\mathbb Q$ as a unital subring. Let $w=(w_i)_{i\in I}$ be a family of indeterminates indexed by any set $I$. Take $G,H\in R[[z,w]]$. Assume $G(0,0)=G_z(0,0)=0$, with subscript denoting formal differentiation in the first variable.

In the new variable $t$ let $\Phi\in R[[w]][[t]]$ be the solution with zero constant term in $t$ of $\Phi=tG(\Phi,w)$. For a finitely supported $\alpha\in\mathbb N^{(I)}$, set $w^\alpha=\prod_i w_i^{\alpha_i}$ and $|\alpha|=\sum_i\alpha_i$. Brackets extract the indicated monomial coefficient. In $R[[t]]$ one has

$$
\begin{aligned}
[w^\alpha]H(\Phi,w)={}&[w^\alpha]H(0,w)\\
&+\sum_{m\geq1}\frac{t^m}{m}[\zeta^{m-1}w^\alpha]\left(H_\zeta(\zeta,w)G(\zeta,w)^m\right),
\end{aligned}
$$

where $\zeta$ names the first indeterminate in the coefficient on the right.

## Depends on

- [Commutative ring with identity](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Subring containing the identity](../../../../Algebra/rings-and-fields/subring-with-identity.md), for the copy of the rationals in the coefficient ring.
- [Iterated partial derivative of a multivariate power series](../../partial-derivatives-of-multivariate-power-series/iterated-pderiv.md), for a single derivative in the first variable.
- [A unit derivative gives a unique implicit formal series](a-unique-solution-with-zero-constant-term.md)
- [Admissible families for formal substitution](../coefficientwise-substitution-of-power-series/admissible-families.md)

## Proof depends on

- [Regrouping a formal series by a distinguished variable](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/series-in-one-distinguished-variable.md)
- [Joint and iterated coefficients of a formal series](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/joint-and-iterated-series-coefficients.md)
- [Lagrange–Bürmann formula from the fixed-point equation alone](../fps-lagrange-burmann-coeff.md), applied in a new variable $t$ over the coefficient ring of series in $w$.
- [The coefficient of a multivariate formal substitution](../coefficientwise-substitution-of-power-series/coefficient-formula.md)
- [Finiteness of the contributions to one coefficient](../coefficientwise-substitution-of-power-series/finite-contributions.md)

## Expansion

Show that regrouping by the first variable takes formal partial differentiation in that variable to univariate differentiation. Separately prove compatibility with substitution of the auxiliary solution, using finiteness of the contributions to each coefficient. Apply Lagrange–Bürmann over $R[[w]]$ and recover the joint coefficients by iterated extraction.

## Sources

- Alan D. Sokal, [*A Ridiculously Simple and Explicit Implicit Function Theorem*](https://www.mat.univie.ac.at/~slc/wpapers/s61Asokal2.pdf), *Séminaire Lotharingien de Combinatoire* **61A** (2009), B61Ad, final version of 15 July 2009, §3, Proposition 3.1(b), p. 9, and second proof of Theorem 3.6, equations (3.16)–(3.17) and footnote 8, p. 14.
