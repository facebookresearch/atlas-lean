# A division-free coefficient formula for a substituted implicit series

Let $R$ be a commutative ring with identity. In the indeterminates $z$ and $w=(w_i)_{i\in I}$, take formal series $G,H\in R[[z,w]]$. Assume $G(0,0)=0$ and $G_z(0,0)=0$. Write $\phi\in R[[w]]$ for the unique solution of $\phi=G(\phi,w)$ with zero constant term.

For a finitely supported multi-index $\alpha\in\mathbb N^{(I)}$, set $w^\alpha=\prod_i w_i^{\alpha_i}$ and $|\alpha|=\sum_i\alpha_i$. Brackets select the coefficient of the indicated monomial. With $\zeta$ a formal variable and $G_\zeta$ the derivative in that variable,

$$
\begin{aligned}
[w^\alpha]H(\phi(w),w)={}&[w^\alpha]H(0,w)\\
&+\sum_{m=1}^{2|\alpha|}[\zeta^m w^\alpha]\,
H(\zeta,w)\bigl(G(\zeta,w)^m-\zeta G_\zeta(\zeta,w)G(\zeta,w)^{m-1}\bigr).
\end{aligned}
$$

The sum is finite for each $\alpha$ and involves no division by $m$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [A unit derivative gives a unique implicit formal series](a-unique-solution-with-zero-constant-term.md), for the zero-constant-term fixed point.
- [Iterated partial derivative of a multivariate power series](../../partial-derivatives-of-multivariate-power-series/iterated-pderiv.md), for the formal derivative with respect to the auxiliary variable.

## Proof depends on

- [A unit derivative gives a unique implicit formal series](a-unique-solution-with-zero-constant-term.md), to identify the substituted universal solution with the specified fixed point.

Sokal first obtains the identity for a power of $\phi$ from the universal formula of Proposition 3.2. Expanding $H$ in powers of its first variable gives equation (3.13). For the coefficient of $w^\alpha$, the degree estimate used there leaves only $m\le2|\alpha|$.
- [A division-free expansion for positive powers of an implicit series](division-free-expansion-for-positive-powers.md)

## Expansion


The universal forest coefficient formula (3.4) gives the coefficients used to prove the power identity (3.5), whose specialization (3.12) gives the positive monomial case. The forest enumeration underlying (3.4) remains a proof prerequisite. To finish, assemble the identity for arbitrary $H$, separating its constant term in the first variable as in (3.13), and justify the cutoff $m\le 2|\alpha|$ when extracting the coefficient in (3.11).

## Related results

- [Lagrange–Bürmann formula from the fixed-point equation alone](../fps-lagrange-burmann-coeff.md)
- [The coefficient of a multivariate formal substitution](https://github.com/facebookresearch/atlas-lean/blob/091b3ffa3023037ad0bd297f96b0c6780c72dadb/graph/roadmap/RingTheory/formal-power-series/lagrange-inversion-theorem/coefficientwise-substitution-of-power-series/coefficient-formula.md)

## Sources

- Alan D. Sokal, [*A Ridiculously Simple and Explicit Implicit Function Theorem*](https://www.mat.univie.ac.at/~slc/wpapers/s61Asokal2.pdf), *Séminaire Lotharingien de Combinatoire* 61A (2009), article B61Ad, final version of 15 July 2009, §3, Theorem 3.5, equation (3.11), and its proof via (3.5), (3.12) and (3.13), pp. 10–13.
