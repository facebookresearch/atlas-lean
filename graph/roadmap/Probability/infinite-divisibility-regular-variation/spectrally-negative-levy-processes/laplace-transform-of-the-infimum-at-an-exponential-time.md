# Laplace transform of the infimum at an exponential time

Let $X$ be a [spectrally negative Lévy process](spectrally-negative-levy-process.md) with Laplace exponent $\psi$ and right inverse $\Phi$, let $q > 0$, and let $\mathbf e_q$ be an exponentially distributed random variable with rate $q$, independent of $X$. Write $\overline X_{\mathbf e_q} = \sup_{0 \le s \le \mathbf e_q} X_s$ and $\underline X_{\mathbf e_q} = \inf_{0 \le s \le \mathbf e_q} X_s$. Then for every $\beta \ge 0$,

$$E\bigl[e^{-\beta(\overline X_{\mathbf e_q} - X_{\mathbf e_q})}\bigr] = E\bigl[e^{\beta \underline X_{\mathbf e_q}}\bigr] = \frac{q}{\Phi(q)}\,\frac{\beta - \Phi(q)}{\psi(\beta) - q},$$

where at $\beta = \Phi(q)$, the only root of $\psi(\lambda) = q$ in $[0, \infty)$, the right-hand side is understood as its limit as $\beta \to \Phi(q)$.

## Depends on

- [Spectrally negative Lévy process and its Laplace exponent](spectrally-negative-levy-process.md): $X$, $\psi$ and $\Phi$.

## Proof depends on

- [Wiener–Hopf factorization for real Lévy processes](../levy-processes-and-functional-limits/spitzer-baxter-wiener-hopf-factorization.md): its item 1, that $\overline X_{\mathbf e_q}$ and $\overline X_{\mathbf e_q} - X_{\mathbf e_q}$ are independent and that $\overline X_{\mathbf e_q} - X_{\mathbf e_q}$ has the law of $-\underline X_{\mathbf e_q}$. This gives the first equality and, for real $\theta$, $E[e^{i\theta X_{\mathbf e_q}}] = E[e^{i\theta \overline X_{\mathbf e_q}}]\, E[e^{i\theta \underline X_{\mathbf e_q}}]$.
- [Exponential law of the supremum at an exponential time](exponential-law-of-the-supremum-at-an-exponential-time.md): $E[e^{i\theta \overline X_{\mathbf e_q}}] = \Phi(q)/(\Phi(q) - i\theta)$.
- [Lévy–Khintchin formula for a Lévy process](levy-khintchin-formula-for-a-levy-process.md): $E[e^{i\theta X_t}] = e^{t\kappa(\theta)}$, so that, $\mathbf e_q$ being independent of $X$, $E[e^{i\theta X_{\mathbf e_q}}] = q/(q - \kappa(\theta))$; with the two previous items this gives $E[e^{i\theta \underline X_{\mathbf e_q}}]$ for real $\theta$.
- [Exponential moments of a spectrally negative Lévy process](exponential-moments-of-a-spectrally-negative-levy-process.md): both sides of the identity for real $\theta$ extend analytically to $\theta = -i\beta$ with $\beta > 0$, where $\kappa(-i\beta) = \psi(\beta)$; this gives the stated Laplace transform.
- [The Laplace exponent is strictly convex and unbounded](laplace-exponent-is-strictly-convex-and-unbounded.md): for $q > 0$, $\Phi(q)$ is the only root of $\psi(\lambda) = q$ in $[0, \infty)$, so the right-hand side is defined for $\beta \ne \Phi(q)$.

## Sources

- A. Kuznetsov, A. E. Kyprianou and V. Rivero, "The theory of scale functions for spectrally negative Lévy processes", arXiv:1104.1280v1 [math.PR], 2011, <https://arxiv.org/abs/1104.1280v1>, Section 2.1, paragraph "The Wiener–Hopf factorization", identities (2.4), (2.6) and (2.7), and the proof of Corollary 2.2 (the Laplace transform of $\underline X_{\mathbf e_q}$ for $\beta \ge 0$, at $\beta = \Phi(q)$ in the limiting sense).
- A. E. Kyprianou and Z. Palmowski, "A martingale review of some fluctuation theory for spectrally negative Lévy processes", in *Séminaire de Probabilités XXXVIII*, Lecture Notes in Mathematics 1857, Springer (2005), 16–29, <https://doi.org/10.1007/978-3-540-31449-3_3>, Theorem 5, identity (10), for $\alpha > 0$, whose proof identifies the transform of $\overline X_{\mathbf e_q} - X_{\mathbf e_q}$ with that of $-\underline X_{\mathbf e_q}$ by the duality lemma; Remark 6 (the factorization $E(e^{\alpha \overline X_{\mathbf e_q}})E(e^{\alpha \underline X_{\mathbf e_q}}) = q/(q - \psi(\alpha))$ for $\alpha < \Phi(q)$); and Section 2, p. 18 (the equation $\psi(\lambda) = q$ has precisely one root when $q > 0$).
