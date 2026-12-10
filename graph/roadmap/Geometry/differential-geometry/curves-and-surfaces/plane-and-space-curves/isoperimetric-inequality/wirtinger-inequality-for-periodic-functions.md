# Wirtinger's inequality for periodic functions

A periodic function deviates from its mean, in mean square, no more than its derivative does, when the period is $2\pi$; equality holds only for first-order trigonometric polynomials.

Let $f:\mathbb R\to\mathbb R$ be continuous and periodic of period $2\pi$, that is $f(\theta+2\pi)=f(\theta)$ for every $\theta\in\mathbb R$, and piecewise $C^1$: there are points $0=\theta_0<\theta_1<\dots<\theta_m=2\pi$ such that on each interval $[\theta_{i-1},\theta_i]$ the restriction of $f$ is continuously differentiable, with one-sided derivatives at the two ends. Let

$$
\bar f=\frac1{2\pi}\int_0^{2\pi}f(\theta)\,d\theta
$$

be its mean value. Then

$$
\int_0^{2\pi}\bigl(f(\theta)-\bar f\bigr)^2\,d\theta\le\int_0^{2\pi}f'(\theta)^2\,d\theta,
$$

where $f'$ is defined except at the finitely many $\theta_i$. Equality holds if and only if there are real constants $\alpha$ and $\beta$ such that $f(\theta)=\bar f+\alpha\cos\theta+\beta\sin\theta$ for every $\theta\in\mathbb R$.

The form for functions vanishing at both ends of $[0,\pi]$ is [Wirtinger's inequality](../../../../../Analysis/inequalities/wirtinger-inequality.md).

## Proof depends on

- [Parseval's identity on the circle](../../../../../Analysis/harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md)

## Sources

- A. Treibergs, [*Inequalities that Imply the Isoperimetric Inequality*](https://www.math.utah.edu/~treiberg/isoperim/isop.pdf#page=11), lecture notes, University of Utah, version of March 4, 2002, §6, Theorem (Wirtinger's inequality), with its equality case (7) and its proof by Fourier series, pp. 11–12.
