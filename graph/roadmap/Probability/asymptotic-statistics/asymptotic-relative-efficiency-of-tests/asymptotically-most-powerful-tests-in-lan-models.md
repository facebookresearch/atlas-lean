# Asymptotically most powerful tests in LAN models

In a locally asymptotically normal model, no sequence of asymptotic level $\alpha$ tests of a one-sided hypothesis about a smooth real functional with nonzero gradient, under the regularity below, can have local power above that of a normal shift test, and Wald tests based on efficient estimators attain this envelope.

**Theorem (asymptotically most powerful one-sided tests).** Let the experiments $(P_{n,\vartheta} : \vartheta \in \Theta)$, $\Theta \subseteq \mathbb{R}^k$ open, be locally asymptotically normal at $\theta_0$ with central sequence $\Delta_n$ and nonsingular Fisher information $I_{\theta_0}$:

$$
\log\frac{dP_{n, \theta_0 + h/\sqrt n}}{dP_{n,\theta_0}} = h^\top \Delta_n - \tfrac12 h^\top I_{\theta_0} h + o_{P_{n,\theta_0}}(1), \qquad \Delta_n \rightsquigarrow N_k(0, I_{\theta_0}).
$$

Let $\psi : \Theta \to \mathbb{R}$ be differentiable at $\theta_0$ with $\psi(\theta_0) = 0$ and gradient $\dot\psi_{\theta_0} \ne 0$, and consider testing $H_0 : \psi(\vartheta) \le 0$ against $H_1 : \psi(\vartheta) > 0$. Fix $0 < \alpha < 1$ and let $\phi_n$ be tests with $\limsup_n \mathbb{E}_{\theta_0 + h/\sqrt n}\phi_n \le \alpha$ for every $h$ in the tangent half-space $\{h : \dot\psi_{\theta_0}^\top h \le 0\}$ (the size condition is imposed along local sequences in this half-space; such points need not satisfy the nonlinear null $\psi \le 0$ at finite $n$). Then for every $h$ with $\dot\psi_{\theta_0}^\top h > 0$,

$$
\limsup_{n \to \infty} \mathbb{E}_{\theta_0 + h/\sqrt n}\,\phi_n \ \le\ 1 - \Phi\Bigl( z_\alpha - \frac{\dot\psi_{\theta_0}^\top h}{\sqrt{\dot\psi_{\theta_0}^\top I_{\theta_0}^{-1}\dot\psi_{\theta_0}}} \Bigr),
$$

where $z_\alpha = \Phi^{-1}(1 - \alpha)$. The bound is attained by the tests rejecting when $\sqrt n\,\psi(\hat\theta_n) / \sqrt{\dot\psi_{\hat\theta_n}^\top I_{\hat\theta_n}^{-1}\dot\psi_{\hat\theta_n}} > z_\alpha$ for any asymptotically efficient (regular, best) estimator $\hat\theta_n$ when $\vartheta \mapsto \dot\psi_\vartheta$ and $\vartheta \mapsto I_\vartheta$ are continuous at $\theta_0$.

## Expansion

The node needs: the limit Gaussian shift experiment $N_k(h, I_{\theta_0}^{-1})$ and the asymptotic representation theorem, by which limits of the power functions of $\phi_n$ are power functions of a test in the limit experiment; in the limit experiment, with $d = \dot\psi_{\theta_0}$, the least favourable null point $h_0 = h - I_{\theta_0}^{-1}d\,(d^\top h)/(d^\top I_{\theta_0}^{-1}d)$ on the boundary $\{d^\top h = 0\}$, after which the Neyman–Pearson lemma for $N(h_0, I^{-1})$ versus $N(h, I^{-1})$ gives exactly the displayed envelope with shift $d^\top h/\sqrt{d^\top I^{-1}d}$; and, for attainment, the joint asymptotic normality of the efficient estimator with the log-likelihood ratio, which by Le Cam's third lemma gives the stated local power.

## Depends on

- [Gaussian shift and white noise limit experiments](../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-efficiency-and-adaptive-estimation/local-asymptotic-efficiency-and-equivalence/gaussian-shift-limit-experiment.md)

## Proof depends on

- [Gaussian shift and white noise limit experiments](../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-efficiency-and-adaptive-estimation/local-asymptotic-efficiency-and-equivalence/gaussian-shift-limit-experiment.md)
- [Le Cam's asymptotic representation theorem](../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-efficiency-and-adaptive-estimation/weak-convergence-of-experiments/asymptotic-representation-theorem.md)
- [Le Cam's third lemma (general law shift under contiguity)](../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-efficiency-and-adaptive-estimation/qmd-lan-and-le-cam-lemmas/le-cam-third-lemma-general.md)
- [Neyman–Pearson lemma](../../hypothesis-testing/neyman-pearson-dominated-two-simple.md)

## Sources

- A. W. van der Vaart, "Asymptotic Statistics", *Cambridge University Press*, 1998, Section 15.2, <https://doi.org/10.1017/cbo9780511802256>.
