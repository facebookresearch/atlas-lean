# Exponential screening of a magnetic field in the London model

In the London model of a superconductor, a magnetic field parallel to the flat surface of a half-space decays inside as $B_0e^{-x/\lambda}$, with penetration depth $\lambda=\sqrt{m/(\mu_0nq^2)}$, provided the field stays bounded.

**Theorem.** Let $\mu_0,n,m>0$, $q\ne0$ and $\lambda=\sqrt{m/(\mu_0nq^2)}$. Let $b:[0,\infty)\to\mathbb R$ be continuous, twice continuously differentiable on $(0,\infty)$ and bounded, with $b(0)=B_0$, and on the half-space $x>0$ of $\mathbb R^3$ let $B=(0,0,b(x))$ and let $J$ be a vector field (no separate $C^1$ hypothesis on $J$ is needed beyond $C^2$ regularity of $b$ and the curl equations) such that

$$
\nabla\times B=\mu_0J\qquad\text{and}\qquad\nabla\times J=-\frac{nq^2}m\,B .
$$

Then for all $x\ge0$

$$
b(x)=B_0\,e^{-x/\lambda},\qquad J=\Big(0,\ \frac{B_0}{\mu_0\lambda}e^{-x/\lambda},\ 0\Big)\ \ (x>0).
$$

## Remarks

The source's claims beyond the statement above. R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. III, §21–6, Eqs. (21.23)–(21.24) and the text following: with Eq. (21.21) for $\mathbf J$, $\nabla^2\mathbf A=\lambda^2\mathbf A$, (21.23), $\lambda^2$ being simply a new constant, $\lambda^2=\rho\,\frac{q}{\epsilon_0 mc^2}$ (21.24). Solving for $\mathbf A$ gives the details: in one dimension, the solutions of (21.23) are the exponentials $e^{-\lambda x}$ and $e^{+\lambda x}$, so the vector potential has to *decrease*, exponentially, from the surface inward (an increase would blow up). For a piece of metal much larger than $1/\lambda$, the field reaches only a thin surface layer about $1/\lambda$ thick, and the interior has no field anywhere else, as Fig. 21–3 sketches; this explains the Meissner effect.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. III, New Millennium Edition, online edition, California Institute of Technology, Sections 21-5 and 21-6 ([official online edition](https://www.feynmanlectures.caltech.edu/III_21.html#Ch21-S6)); the source derives the proportionality of current and vector potential for the superconducting wave function and shows that the field inside a superconductor decays exponentially from the surface.
