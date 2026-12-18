# Brownian driver of the second Langevin marginal

Let $d\ge 1$ be an integer and let $U:\mathbb R^d\to\mathbb R$ be twice continuously differentiable with globally Lipschitz gradient. On a probability space with a complete, right-continuous filtration $(\mathcal F_t)_{t\ge 0}$, let $B$ be a standard $d$-dimensional Brownian motion with respect to that filtration. Fix distinct deterministic $x,y\in\mathbb R^d$, and let $(X,Y)$ be a reflection coupling for $U$ driven by $B$ in this filtration, starting at $(x,y)$. For $a,b\in\mathbb R^d$ with $a\ne b$, let $e(a,b)=(a-b)/\|a-b\|_2$, where $\|\cdot\|_2$ is the Euclidean norm. Write $I_d$ for the $d\times d$ identity matrix and $\mathsf T$ for transpose. Set

$$
Q(a,b)=\begin{cases}
I_d-2e(a,b)e(a,b)^{\mathsf T},&a\ne b,\\
I_d,&a=b.
\end{cases}
$$

Then the Itô integral

$$
\check B_t=\int_0^t Q(X_s,Y_s)\,dB_s,\qquad t\ge 0,
$$

is a standard $d$-dimensional Brownian motion with respect to $(\mathcal F_t)_{t\ge 0}$. Consequently, the second coordinate satisfies $dY_t=-\nabla U(Y_t)\,dt+\sqrt{2}\,d\check B_t$ for all $t\ge 0$, with $Y_0=y$.

## Depends on

- [Reflection coupling of overdamped Langevin diffusions](langevin-reflection-coupling.md)
- [Multidimensional Brownian motion](../../../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)

## Proof depends on

- [Multidimensional Itô formula and covariation](../../../../stochastic-calculus/it-s-formula/multidimensional-ito-formula-and-covariation.md)
- [Lévy's characterization of multidimensional Brownian motion](../../../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/levy-characterization-of-brownian-motion.md)

## Sources

- A. Eberle, "Reflection couplings and contraction rates for diffusions", Probability Theory and Related Fields 166 (2016), 851–886, doi:10.1007/s00440-015-0673-1, arXiv:1305.1233v4, §1, paragraph immediately following (3), manuscript p. 3, with b = −∇U and σ = √2 I.
