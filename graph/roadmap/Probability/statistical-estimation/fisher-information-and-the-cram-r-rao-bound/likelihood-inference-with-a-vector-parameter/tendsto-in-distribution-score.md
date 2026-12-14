# Central limit theorem for the score vector

Let $E$ be a finite-dimensional real inner product space with its Borel $\sigma$-algebra and $(\mathcal X,\nu)$ a measure space. Let $p:E\times\mathcal X\to\mathbb R$ be arbitrary and fix $\theta_0\in E$. Put

$$P_{\theta_0}=\operatorname{withDensity}\bigl(\nu,x\mapsto\operatorname{ofReal}(p(\theta_0,x))\bigr),$$

where $\operatorname{ofReal}$ takes the nonnegative part as an extended nonnegative real. Let $X_0,X_1,\ldots$ be mutually independent on a probability space, each with law $P_{\theta_0}$. There is no separate density-family assumption on $p$.

Let $s(x)$ be the gradient at $\theta_0$ of $\theta\mapsto\log p(\theta,x)$, with the real logarithm taken as $\log|u|$ for $u\ne 0$ and as $0$ for $u=0$, and the gradient set to $0$ where the function is not differentiable. Assume that $s$ is measurable, square-integrable and has mean zero under $P_{\theta_0}$. Define the information operator by

$$I(\theta_0)t=\int_{\mathcal X}\langle s(x),t\rangle s(x)\,dP_{\theta_0}(x).$$

Let $Y$ be a map into $E$ on a possibly different probability space. Assume that every scalar projection $\langle Y,t\rangle$, $t\in E$, is almost everywhere measurable and has law $\mathcal N(0,\langle I(\theta_0)t,t\rangle)$. These scalar laws imply almost-everywhere measurability of $Y$ by reconstruction in a finite orthonormal basis. Then

$$\frac{1}{\sqrt n}\sum_{i<n}s(X_i)\ \Longrightarrow\ Y\qquad(n\to\infty).$$

The information may be singular; a zero-variance projection has the point mass at zero as its law. The normalized sum is zero at $n=0$.

## Sources

- The stated form follows from the multivariate CLT `ProbabilityTheory.tendstoInDistribution_inv_sqrt_smul_sum_sub`, which uses the Cramér–Wold reduction to the scalar CLT.
- For likelihood-inference background: E. L. Lehmann and G. Casella, *Theory of Point Estimation*, 2nd ed. (1998), §6.5; A. W. van der Vaart, *Asymptotic Statistics* (1998), ch. 5.
