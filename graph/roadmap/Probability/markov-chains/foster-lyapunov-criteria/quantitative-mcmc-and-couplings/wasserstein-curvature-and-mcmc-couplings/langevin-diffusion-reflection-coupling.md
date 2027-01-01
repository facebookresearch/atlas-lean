# Reflection coupling of Langevin diffusions

Let $d\ge 1$ be an integer, let $U:\mathbb R^d\to\mathbb R$ be twice continuously differentiable with globally Lipschitz gradient, and fix distinct $x,y\in\mathbb R^d$. Let $B$ be a $d$-dimensional Brownian motion relative to the filtration on a filtered probability space. For continuous adapted $\mathbb R^d$-valued processes $X,Y$ starting at $x,y$, respectively, put $\tau=\inf\{t\ge 0:X_t=Y_t\}$, with $\inf\varnothing=\infty$. For $s<\tau$, put $e_s=(X_s-Y_s)/\|X_s-Y_s\|_2$, where $\|\cdot\|_2$ is the Euclidean norm. Let $H_s=I_d-2e_se_s^{\mathsf T}$ for $s<\tau$ and $H_s=I_d$ otherwise, where $I_d$ is the identity matrix and ${\mathsf T}$ denotes transpose.

The pair $(X,Y)$ is a reflection coupling driven by $B$ if, almost surely for every $t\ge 0$,

$$
\begin{aligned}
X_t &= x-\int_0^t\nabla U(X_s)\,ds+\sqrt{2}\,B_t,\\
Y_{t\wedge\tau} &= y-\int_0^{t\wedge\tau}\nabla U(Y_s)\,ds+\sqrt{2}\int_0^{t\wedge\tau} H_s\,dB_s,
\end{aligned}
$$

where $t\wedge\tau=\min(t,\tau)$ and the stochastic integral is an Itô integral, and if $Y_t=X_t$ for every $t\ge\tau$.

## Depends on

- [Multidimensional Brownian motion](../../../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)

## Proof depends on

None.

## Sources

- A. Eberle, Reflection couplings and contraction rates for diffusions, Probability Theory and Related Fields 166 (2016), 851–886, doi:10.1007/s00440-015-0673-1, arXiv:1305.1233v4, §1, p. 3, equations (2)–(3), specialized to $b=-\nabla U$ and $\sigma=\sqrt{2}I_d$.
