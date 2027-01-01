# Hille–Yosida generation of a contraction semigroup

Let $X$ be a real Banach space and $A:D(A)\to X$ a closed, densely defined linear operator. Suppose that for each $\lambda>0$, the inverse $R_\lambda=(\lambda I-A)^{-1}$ exists on $X$ and satisfies $\|R_\lambda\|\le 1/\lambda$. Then $A$ generates a unique strongly continuous contraction semigroup $(S(t))_{t\ge0}$, given by

$$S(t)x=\lim_{\lambda\to\infty}\exp(tA_\lambda)x,
\qquad A_\lambda=\lambda A R_\lambda=\lambda^2R_\lambda-\lambda I,$$

with convergence in norm, uniform for $t$ in each bounded interval for each $x\in X$. By submultiplicativity, $\|R_\lambda^n\|\le\lambda^{-n}$ for every integer $n\ge1$; no further resolvent-power hypothesis is needed in the contraction case. The necessity half, that a contraction semigroup generator is [closed with dense domain](closedness-and-density-of-contraction-generators.md) and that its [resolvent is a Laplace transform bounded by $1/\lambda$](laplace-resolvent-of-contraction-semigroups.md), gives the converse. The Feller positive-maximum-principle variant is a separate statement.

## Proof

By the [semigroup limit](contractive-semigroup-limit-of-yosida-approximations.md), the displayed formula defines a strongly continuous contraction semigroup. Write $B$ for its generator. For $x\in D(A)$, integration of the derivative of the bounded-operator exponential gives

$$\exp(tA_\lambda)x-x=\int_0^t\exp(sA_\lambda) A_\lambda x\,ds.$$

On each bounded time interval the integrands converge uniformly in norm to $S(s)Ax$: the term involving $A_\lambda x-Ax$ is bounded by $\|A_\lambda x-Ax\|$ by contractivity, and the semigroup convergence applies to the fixed vector $Ax$. Hence $S(t)x-x=\int_0^t S(s)Ax\,ds$. Divide by $t>0$ and let $t\downarrow 0$ to obtain $x\in D(B)$ and $Bx=Ax$.

The necessity result makes $I-B$ injective, and $I-A$ is onto by hypothesis. For $y\in D(B)$, choose $x\in D(A)$ with $(I-A)x=(I-B)y$. Since $B$ extends $A$, $(I-B)(x-y)=0$, so $x=y$. Thus $D(B)=D(A)$ and $B=A$.

If $T$ is another strongly continuous contraction semigroup with generator $A$, then for $x\in D(A)$ and fixed $t>0$ the function $s\mapsto S(t-s)T(s)x$ is continuous on $[0,t]$ and has derivative zero on $(0,t)$: the generator differentiation identities give the two terms $-S(t-s)AT(s)x$ and $S(t-s)T(s)Ax$, which cancel. Its endpoint values give $S(t)x=T(t)x$, and density and boundedness extend equality to all $x\in X$.

## Depends on

- [Strong convergence of the scaled resolvent and Yosida approximations](strong-convergence-of-yosida-approximations.md)
- [Strongly continuous contraction semigroups, generators and cores](../../../Analysis/operator-theory/strongly-continuous-contraction-semigroups.md)

## Proof depends on

- [Contractive semigroups of the Yosida approximations](contractive-semigroup-limit-of-yosida-approximations.md)
- [Laplace resolvent of a contraction semigroup](laplace-resolvent-of-contraction-semigroups.md)
- [Integral identities for a strongly continuous semigroup and its generator](../../../Analysis/operator-theory/integral-identities-for-semigroup-generators.md)

## Sources

- A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*, Applied Mathematical Sciences 44, Springer (1983), Chapter 1, sufficiency of Theorem 3.1, equation (3.15), Corollary 3.5, and Theorem 2.6 (uniqueness), [DOI:10.1007/978-1-4612-5561-1](https://doi.org/10.1007/978-1-4612-5561-1).
- Further reading: K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*, Graduate Texts in Mathematics 194, Springer (2000), Chapter II, §3, [DOI:10.1007/b97696](https://doi.org/10.1007/b97696).
