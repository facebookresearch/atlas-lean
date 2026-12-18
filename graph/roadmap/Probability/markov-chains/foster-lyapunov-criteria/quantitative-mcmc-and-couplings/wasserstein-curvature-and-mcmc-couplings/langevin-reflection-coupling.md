# Reflection coupling of overdamped Langevin diffusions

Let $d\ge 1$ be an integer, let $U:\mathbb R^d\to\mathbb R$ be twice continuously differentiable with globally Lipschitz gradient, and let $B$ be a standard $d$-dimensional Brownian motion on a filtered probability space with a complete, right-continuous filtration. Fix distinct deterministic initial positions $x,y\in\mathbb R^d$. Write $I_d$ for the identity matrix and $\|\cdot\|_2$ for the Euclidean norm. For $a,b\in\mathbb R^d$ with $a\ne b$, define $e(a,b)=(a-b)/\|a-b\|_2$. With $\mathsf T$ denoting transpose, set

$$
Q(a,b)=\begin{cases}
I_d-2e(a,b)e(a,b)^{\mathsf T},&a\ne b,\\
I_d,&a=b.
\end{cases}
$$

A reflection coupling driven by $B$ is a continuous adapted pair $(X,Y)$ taking values in $\mathbb R^{2d}$, with $(X_0,Y_0)=(x,y)$, that satisfies the Itô equations

$$
\begin{aligned}
dX_t&=-\nabla U(X_t)\,dt+\sqrt{2}\,dB_t,\\
dY_t&=-\nabla U(Y_t)\,dt+\sqrt{2}\,Q(X_t,Y_t)\,dB_t
\end{aligned}
$$

for all $t\ge 0$ and, almost surely, has $Y_t=X_t$ for every $t\ge\tau$, where $\tau=\inf\{t\ge 0:X_t=Y_t\}$ and $\inf\varnothing=+\infty$.

## Depends on

- [Multidimensional Brownian motion](../../../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)

## Proof depends on

None.

## Sources

- A. Eberle, "Reflection couplings and contraction rates for diffusions", Probability Theory and Related Fields 166 (2016), 851–886, doi:10.1007/s00440-015-0673-1, arXiv:1305.1233v4, §1, (2)–(3), manuscript p. 3, with b = −∇U and σ = √2 I.
