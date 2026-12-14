# Biggins' martingale convergence theorem for branching random walk

The additive martingales of a branching random walk converge to a nondegenerate limit exactly inside a region determined by the log-Laplace transform and an $L\log L$ condition.

**Theorem (Biggins).** Let a branching random walk on $\mathbb R$ start with one particle at $0$; each particle $u$ of generation $n$ produces children at positions $V(u)+\Delta$, where the displacement point processes are i.i.d. copies of a point process $\mathcal L$ on $\mathbb R$ with $\mathbb E[\mathcal L(\mathbb R)]>1$. For $\theta>0$ assume $\psi(\theta)=\log\mathbb E\sum_{x\in\mathcal L}e^{-\theta x}<\infty$ and that $\psi$ is differentiable at $\theta$, and define

$$W_n(\theta)=\sum_{|u|=n}e^{-\theta V(u)-n\psi(\theta)} .$$

Then $W_n(\theta)$ is a nonnegative martingale converging almost surely to some $W(\theta)$. If $\theta\psi'(\theta)<\psi(\theta)$ and $\mathbb E[W_1(\theta)\log^+W_1(\theta)]<\infty$, then the convergence holds in $L^1$, $\mathbb E[W(\theta)]=1$ and $W(\theta)>0$ almost surely on survival; if either condition fails, $W(\theta)=0$ almost surely.

## Expansion

Introduce the size-biased measure with a distinguished spine whose increments form a random walk with drift determined by the derivative of psi. Use the many-to-one formula to express expectations of additive functionals through the spine random walk. Prove uniform integrability by the Lyons conceptual argument: the martingale under the size-biased measure stays bounded exactly when the spine drift and the log moment condition hold. Conclude positivity on survival by a zero-one argument for inherited properties.

## Depends on

- [The Kesten–Stigum theorem](../galton-watson-process/kesten-stigum-l-log-l-criterion.md)

## Proof depends on

- [The size-biased Galton–Watson tree and its spine](../galton-watson-process/size-biased-galton-watson-measure-and-spine-deco.md)
- [Decomposition and dichotomy for martingale densities](../galton-watson-process/dichotomy-lemma-for-a-nonnegative-martingale-den.md)

## Sources

- J. D. Biggins, Martingale convergence in the branching random walk, Journal of Applied Probability 14 (1977), 25-37, <https://doi.org/10.2307/3213258>.
- Z. Shi, Branching Random Walks, Lecture Notes in Mathematics 2151, Springer (2015), Chapter 3, <https://doi.org/10.1007/978-3-319-25372-5>.
