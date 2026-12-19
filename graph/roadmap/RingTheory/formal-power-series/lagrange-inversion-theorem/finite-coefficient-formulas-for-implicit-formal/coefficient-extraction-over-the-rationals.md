# A shorter coefficient formula when the ring contains the rationals

Suppose the commutative ring $R$ contains $\mathbb Q$ as a subring. Let $G,H\in R[[z,w]]$, where $w=(w_i)_{i\in I}$ is an arbitrary family of parameters. Assume $G(0,0)=G_z(0,0)=0$ and let $\phi$ be the unique solution of $\phi=G(\phi,w)$ with $\phi(0)=0$. For each finitely supported $\alpha\in\mathbb N^{(I)}$, write $|\alpha|=\sum_i\alpha_i$ and use brackets for monomial coefficients. Then

$$
[w^\alpha]\phi(w)=\sum_{m=1}^{2|\alpha|-1}\frac{1}{m}[\zeta^{m-1}w^\alpha]G(\zeta,w)^m.
$$

For the series obtained by substituting $\phi$ into $H$, one has

$$
[w^\alpha]H(\phi(w),w)=[w^\alpha]H(0,w)
+\sum_{m=1}^{2|\alpha|-1}\frac{1}{m}[\zeta^{m-1}w^\alpha]H_\zeta(\zeta,w)G(\zeta,w)^m.
$$

Here $H_\zeta$ is the formal derivative in the first variable. For $\alpha=0$ the sums are empty.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Subring containing the identity](../../../../Algebra/rings-and-fields/subring-with-identity.md), for the copy of the rationals in the coefficient ring.
- [A unit derivative gives a unique implicit formal series](a-unique-solution-with-zero-constant-term.md), for the distinguished fixed point.
- [Iterated partial derivative of a multivariate power series](../../partial-derivatives-of-multivariate-power-series/iterated-pderiv.md), for differentiating $H$ in its first variable.

## Proof depends on

- [Lagrange–Bürmann formula from the fixed-point equation alone](../fps-lagrange-burmann-coeff.md), applied in a new variable $t$ over the coefficient ring of series in $w$.
- [A unit derivative gives a unique implicit formal series](a-unique-solution-with-zero-constant-term.md), for the solution with constant term zero.

In Sokal’s second proof, the auxiliary equation is $\Phi=tG(\Phi,w)$. After extracting $[w^\alpha]$, the resulting expression in $t$ is a polynomial of degree at most $2|\alpha|-1$ for $|\alpha|>0$. Evaluation at $t=1$ then yields the formula.

## Expansion

Formalize Sokal’s two rational-coefficient identities in Theorem 3.6, equations (3.14)–(3.15), p. 14.

## Related results

- [A division-free coefficient formula for a substituted implicit series](coefficient-extraction-without-division.md)
- [Hermite's diagonal form of Lagrange inversion without side conditions](../coeff-mul-pow-eq-coeff-of-eq-x-mul-subst.md)

## Sources

- Alan D. Sokal, [*A Ridiculously Simple and Explicit Implicit Function Theorem*](https://www.mat.univie.ac.at/~slc/wpapers/s61Asokal2.pdf), *Séminaire Lotharingien de Combinatoire* 61A (2009), article B61Ad, final version of 15 July 2009, §3, Theorem 3.6, equations (3.14)–(3.15) and second proof, pp. 13–14.
