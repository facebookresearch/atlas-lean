# Bernstein-von Mises theorem under misspecification

When the data come from a law $P_0$ outside the model $(P_\theta)$, then under a prior density continuous and positive at the Kullback-Leibler projection $\theta^*$, local asymptotic normality there and posterior concentration at rate $n^{-1/2}$ the posterior is still asymptotically normal, centred near the Kullback-Leibler projection. The approximating normal law has covariance $(nV_{\theta^*})^{-1}$, where $V_{\theta^*}$ is the matrix of the quadratic term in the local log likelihood; in general this is not the sandwich covariance. When $D_{\mathrm{KL}}(P_0\,\|\,P_{\theta^*})<\infty$ and the expected log likelihood has the corresponding quadratic expansion, $V_{\theta^*}$ is also the curvature of the Kullback-Leibler divergence at the projection.

**Theorem (Kleijn–van der Vaart).** Let $X_1,X_2,\dots$ be i.i.d. with law $P_0$ and let $(P_\theta)_{\theta\in\Theta}$, $\Theta\subseteq\mathbb{R}^k$ open, be a model with densities $p_\theta$, not necessarily containing $P_0$. Assume $\theta^*\in\Theta$ is the unique minimizer of $\theta\mapsto-P_0\log p_\theta$ and that the model is stochastically locally asymptotically normal at $\theta^*$: there are $V_{\theta^*}$ positive definite and random vectors $\Delta_{n}$, bounded in $P_0$-probability, with

$$
\sum_{i=1}^n\log\frac{p_{\theta^*+h_n/\sqrt n}}{p_{\theta^*}}(X_i)=h_n^\top V_{\theta^*}\Delta_{n}-\tfrac12h_n^\top V_{\theta^*}h_n+o_{P_0}(1)
$$

for every bounded random sequence $h_n$. Let the prior have a Lebesgue density continuous and positive at $\theta^*$, and suppose the posterior concentrates at rate $n^{-1/2}$: $\Pi(\|\theta-\theta^*\|>M_n/\sqrt n\mid X_1,\dots,X_n)\to0$ in $P_0$-probability for every $M_n\to\infty$. Then

$$
\Bigl\|\Pi(\cdot\mid X_1,\dots,X_n)-N\bigl(\theta^*+n^{-1/2}\Delta_{n},\ (nV_{\theta^*})^{-1}\bigr)\Bigr\|_{TV}\to0\quad\text{in }P_0\text{-probability}.
$$

The limiting covariance $V_{\theta^*}^{-1}$ generally differs from the sandwich covariance $V_{\theta^*}^{-1}\,\mathrm{Cov}_{P_0}(\dot\ell_{\theta^*})\,V_{\theta^*}^{-1}$ of the maximum likelihood estimator, when this estimator exists and has the regular score expansion with finite second moments, so credible sets need not be asymptotically valid confidence sets under misspecification.

## Expansion

Define the Kullback–Leibler projection $\theta^*$ and stochastic local asymptotic normality around it, and give sufficient conditions, for example the following three together: $\theta\mapsto\log p_\theta(x)$ is differentiable at $\theta^*$ for $P_0$-almost every $x$; on one neighbourhood of $\theta^*$, the same for all $x$, it is Lipschitz with a constant $m(x)$ such that $P_0m^2<\infty$; and $P_0\log(p_{\theta^*+t}/p_{\theta^*})=-\tfrac12t^\top V_{\theta^*}t+o(\|t\|^2)$ as $t\to0$, with $V_{\theta^*}$ positive definite. Prove a lemma that converts $\sqrt n$-concentration plus the expansion into total-variation closeness of the posterior of the local parameter to a normal law, by the argument of the well-specified theorem. Give separate conditions for $\sqrt n$-concentration under misspecification, via tests built for the misspecified model.

## Depends on

- [Bernstein-von Mises theorem for regular parametric models](bernstein-von-mises-theorem.md)

## Proof depends on

- [Bernstein-von Mises theorem for regular parametric models](bernstein-von-mises-theorem.md)

## Sources

- B. J. K. Kleijn and A. W. van der Vaart, *The Bernstein–Von-Mises theorem under misspecification*, Electronic Journal of Statistics 6 (2012), 354–381, Theorem 2.1, <https://doi.org/10.1214/12-EJS675>.
