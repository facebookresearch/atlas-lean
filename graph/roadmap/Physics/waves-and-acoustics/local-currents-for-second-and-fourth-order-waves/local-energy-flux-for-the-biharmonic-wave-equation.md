# Local energy flux for the biharmonic wave equation

Let $u(x,t)$ be a real solution of class $C^4$ of $u_{tt}+\Delta_x^2u=0$ on an open region in $\mathbb R^n\times\mathbb R$ for $n\ge1$. Here $\Delta_x^2=\Delta_x\Delta_x$. Write $u_j=\partial_{x_j}u$, $u_{jk}=\partial_{x_k}\partial_{x_j}u$, and let the spatial indices range from $1$ to $n$. Define

$$e=\tfrac12\left(u_t^2+\sum_{i,j}u_{ij}^2\right),\qquad J_k=u_t\,\partial_{x_k}\Delta_xu-\sum_j u_{jk}\,\partial_{x_j}u_t.$$

Then $\partial_t e+\sum_k\partial_{x_k}J_k=0$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=406), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §14.1.2, Example 14.1.3, (14.1.16)–(14.1.17), p. 396; scalar conservation law (14.1.7), p. 395. The two-spatial-variable plate model is identified in [Chapter 1, p. 4](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=14); here the coefficient of $\Delta_x^2$ is one.
