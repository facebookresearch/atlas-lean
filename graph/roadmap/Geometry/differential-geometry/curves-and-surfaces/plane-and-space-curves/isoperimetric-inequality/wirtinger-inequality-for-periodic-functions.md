# Wirtinger's inequality for periodic functions

A periodic function deviates from its mean, in mean square, no more than its derivative does, when the period is $2\pi$; equality holds only for first-order trigonometric polynomials.

Let $f:\mathbb R\to\mathbb R$ be a $2\pi$-periodic function that is continuous and piecewise $C^1$. Let

$$
\bar f=\frac1{2\pi}\int_0^{2\pi}f(\theta)\,d\theta
$$

be its mean value. Then

$$
\int_0^{2\pi}\bigl(f(\theta)-\bar f\bigr)^2\,d\theta\le\int_0^{2\pi}f'(\theta)^2\,d\theta,
$$

where $f'$ is the derivative of $f$, defined except at finitely many points in each period. Equality holds if and only if there are real constants $\alpha$ and $\beta$ such that $f(\theta)=\bar f+\alpha\cos\theta+\beta\sin\theta$ for every $\theta\in\mathbb R$.

Here piecewise $C^1$ means that for some finite subdivision $0=t_0<\cdots<t_k=2\pi$, the restriction of $f$ to each $[t_{i-1},t_i]$ is $C^1$ up to the endpoints. The one-sided derivatives need not agree at a cut, and the value assigned to $f'$ there does not affect the integral.

The form for functions vanishing at both ends of $[0,\pi]$ is [Wirtinger's inequality](../../../../../Analysis/inequalities/wirtinger-inequality.md).

Source: A. Treibergs, *Inequalities that Imply the Isoperimetric Inequality*, lecture notes, University of Utah, version of March 4, 2002, §6, Theorem (Wirtinger's inequality), pp. 11–12 (not read; unverified).

Source: As stated in Tatiana Toro, [*The isoperimetric problem*, Part III, “Wirtinger inequality”, unnumbered theorem and proof, PDF pp. 6–7](https://sites.math.washington.edu/~toro/Courses/20-21/MSF/5-5-2021.pdf#page=6), Mathematics Sin Fronteras, University of Washington, 5 May 2021: the mean-subtracted inequality for $2\pi$-periodic piecewise $C^1$ functions and its equality case.
