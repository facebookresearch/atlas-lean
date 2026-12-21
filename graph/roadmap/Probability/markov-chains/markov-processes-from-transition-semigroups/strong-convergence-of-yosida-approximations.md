# Strong convergence of the scaled resolvent and Yosida approximations

Let $X$ be a real Banach space and let $A:D(A)\to X$ be a closed, densely defined linear operator. Suppose that for every $\lambda>0$, $\lambda I-A:D(A)\to X$ is bijective and $R_\lambda=(\lambda I-A)^{-1}$ satisfies $\|R_\lambda\|\le 1/\lambda$. Set $J_\lambda=\lambda R_\lambda$ and $A_\lambda=\lambda A R_\lambda=\lambda(J_\lambda-I)$.

Then $J_\lambda$ and $A_\lambda$ are bounded operators on $X$, $\|J_\lambda\|\le 1$, and the approximations $A_\lambda$ commute with each other. For $x\in D(A)$,

$$\|J_\lambda x-x\|\le \frac{\|Ax\|}{\lambda},\qquad A_\lambda x=J_\lambda Ax.$$

Consequently, $J_\lambda x\to x$ for every $x\in X$, and $A_\lambda x\to Ax$ for every $x\in D(A)$, in norm as $\lambda\to\infty$.

## Proof

On $D(A)$, $R_\lambda(\lambda I-A)x=x$, so $J_\lambda x-x=R_\lambda Ax$. On $X$, $(\lambda I-A)R_\lambda x=x$ gives $A R_\lambda=J_\lambda-I$. These identities prove the bound on $D(A)$ and the formula for $A_\lambda x$ there. For $x\in X$, approximate it by $y\in D(A)$ and bound $\|J_\lambda x-x\|$ by $2\|x-y\|+\|J_\lambda y-y\|$; first let $\lambda\to\infty$, then let $y\to x$. Apply this convergence to $Ax$ for the second limit.

For $\lambda\ne\mu$, applying $\lambda I-A$ to $(R_\lambda-R_\mu)x$ gives $(\mu-\lambda)R_\mu x$. Thus $R_\lambda-R_\mu=(\mu-\lambda)R_\lambda R_\mu$, and exchanging $\lambda,\mu$ gives $R_\lambda R_\mu=R_\mu R_\lambda$. The corresponding $A_\lambda$ commute because each is a scalar linear combination of $R_\lambda$ and $I$.

## Sources

- A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*, Applied Mathematical Sciences 44, Springer (1983), Chapter 1, §1.3, Lemmas 3.2 and 3.3 and equation (3.9), [DOI:10.1007/978-1-4612-5561-1](https://doi.org/10.1007/978-1-4612-5561-1). The proof of Lemma 3.4 uses the commutation of the approximants.
