# Laplace resolvent of a contraction semigroup

Let $(S(t))_{t\ge0}$ be a strongly continuous contraction semigroup on a real Banach space $X$ with generator $A$. For every $\lambda>0$, the map $\lambda I-A:D(A)\to X$ is bijective, and its inverse is

$$R_\lambda x=(\lambda I-A)^{-1}x=\int_0^\infty e^{-\lambda t}S(t)x\,dt,\qquad \|R_\lambda\|\le \frac{1}{\lambda}.$$

The integral is an improper norm-convergent Riemann integral. Since $\lambda I-A$ is bijective, the norm bound is equivalent to the dissipativity inequality $\|(\lambda I-A)x\|\ge\lambda\|x\|$ for all $x\in D(A)$ and $\lambda>0$. The generator also has [dense domain and is closed](closedness-and-density-of-contraction-generators.md). Together these are the necessity direction in the contraction case of Hille–Yosida.

In finite dimensions $D(A)=X$ by density, and $S(t)=e^{tA}$ is the bounded-operator exponential. The displayed formula is then the matrix-exponential resolvent formula for a contractive exponential semigroup.

## Proof

For $\lambda>0$ and $x\in X$, strong continuity and the bound $\|e^{-\lambda t}S(t)x\|\le e^{-\lambda t}\|x\|$ give convergence of the integral and $\|R_\lambda x\|\le\|x\|/\lambda$. For $h>0$, the semigroup law and a change of variables give

$$S(h)R_\lambda x=e^{\lambda h}\left(R_\lambda x-\int_0^h e^{-\lambda s}S(s)x\,ds\right).$$

Subtract $R_\lambda x$ and divide by $h$. The scalar factor $(e^{\lambda h}-1)/h$ tends to $\lambda$, and $h^{-1}\int_0^h e^{-\lambda s}S(s)x\,ds\to x$ by continuity at zero. Thus $R_\lambda x\in D(A)$ and $AR_\lambda x=\lambda R_\lambda x-x$, giving $(\lambda I-A)R_\lambda=I$ on $X$.

For $x\in D(A)$, the semigroup differentiation identities give $S(t)x\in D(A)$ and $AS(t)x=S(t)Ax$. By closedness of $A$, taking limits of Riemann sums gives

$$A\int_0^T e^{-\lambda t}S(t)x\,dt=\int_0^T e^{-\lambda t}S(t)Ax\,dt.$$

Both integrals converge in norm as $T\to\infty$ by the same exponential bound. Closedness gives $AR_\lambda x=R_\lambda Ax$. Therefore $R_\lambda(\lambda I-A)x=\lambda R_\lambda x-AR_\lambda x=x$. These two inverse identities prove bijectivity. Apply the norm bound to $(\lambda I-A)x$ for dissipativity; conversely, apply the inequality to $R_\lambda y$ for arbitrary $y\in X$.

For finite-dimensional $X$, the densely defined generator is bounded on all of $X$. Its exponential semigroup and $S$ have the same generator, hence agree by uniqueness of a strongly continuous semigroup with a given generator.

## Depends on

- [Strongly continuous contraction semigroups, generators and cores](../../../Analysis/operator-theory/strongly-continuous-contraction-semigroups.md)

## Proof depends on

- [Closedness and dense domain of a contraction semigroup generator](closedness-and-density-of-contraction-generators.md)
- [Integral identities for a strongly continuous semigroup and its generator](../../../Analysis/operator-theory/integral-identities-for-semigroup-generators.md)

## Sources

- A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*, Applied Mathematical Sciences 44, Springer (1983), Chapter 1, necessity of Theorem 3.1, equations (3.1)–(3.7). For the bounded-generator specialization, see Theorem 1.2 and Theorem 2.6, [DOI:10.1007/978-1-4612-5561-1](https://doi.org/10.1007/978-1-4612-5561-1).
- Further reading: K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*, Graduate Texts in Mathematics 194, Springer (2000), Chapter II, §1, [DOI:10.1007/b97696](https://doi.org/10.1007/b97696).
