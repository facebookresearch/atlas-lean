# Posterior contraction for sparse Bayesian linear regression

In high-dimensional linear regression, a complexity prior on the model size with Laplace slabs gives posteriors that contract at Lasso-type rates and put little mass on models much larger than the true one under compatibility conditions.

**Theorem (Castillo–Schmidt-Hieber–van der Vaart).** Let $Y=X\beta^0+\varepsilon$ with $X\in\mathbb{R}^{n\times p}$, $\varepsilon\sim N_n(0,I_n)$, $\|X\|=\max_j\|X_{\cdot j}\|_2$, $\bar\lambda=2\|X\|\sqrt{\log p}$. Let the prior choose a model size $s$ with probability $\pi_p(s)$, where for constants $A_1,\dots,A_4>0$, $A_1p^{-A_3}\pi_p(s-1)\le\pi_p(s)\le A_2p^{-A_4}\pi_p(s-1)$ for $s=1,\dots,p$, then a uniformly random support of size $s$, then i.i.d. Laplace slabs $\tfrac\lambda2e^{-\lambda|\beta_i|}$ on it, with $X\ne0$ (so $\|X\|>0$) and $\|X\|/p\le\lambda\le2\bar\lambda$, so $\lambda>0$. For $S\subseteq\{1,\dots,p\}$ and $s\ge1$ define the compatibility numbers

$$
\phi(S)=\inf\Bigl\{\frac{\|X\beta\|_2|S|^{1/2}}{\|X\|\,\|\beta_S\|_1}:\|\beta_{S^c}\|_1\le7\|\beta_S\|_1,\ \beta_S\ne0\Bigr\},\qquad \bar\phi(s)=\inf\Bigl\{\frac{\|X\beta\|_2|S_\beta|^{1/2}}{\|X\|\,\|\beta\|_1}:0<|S_\beta|\le s\Bigr\},
$$

and $\psi(S)=\bar\phi\bigl((2+\tfrac3{A_4}+\tfrac{33}{\phi(S)^2}\tfrac\lambda{\bar\lambda})|S|\bigr)$ if $\phi(S)>0$, and $\psi(S)=0$ if $\phi(S)=0$. Let $S_0$ be the support of $\beta^0$ with $s_0=|S_0|\ge1$, and use the convention that the events below are empty when $\phi(S_0)=0$ or $\psi(S_0)=0$. Then, as $n,p\to\infty$, for every $M>2$,

$$
\sup_{\beta^0}E_{\beta^0}\Pi\Bigl(\beta:|S_\beta|>s_0+\frac M{A_4}\Bigl(1+\frac{16}{\phi(S_0)^2}\frac\lambda{\bar\lambda}\Bigr)s_0\ \Big|\ Y\Bigr)\to0,
$$

and for sufficiently large $M$,

$$
\sup_{\beta^0}E_{\beta^0}\Pi\Bigl(\beta:\|X(\beta-\beta^0)\|_2>\frac M{\psi(S_0)}\frac{\sqrt{s_0\log p}}{\phi(S_0)}\ \Big|\ Y\Bigr)\to0,\qquad \sup_{\beta^0}E_{\beta^0}\Pi\Bigl(\beta:\|\beta-\beta^0\|_1>\frac M{\psi(S_0)^2}\frac{s_0\sqrt{\log p}}{\|X\|\phi(S_0)^2}\ \Big|\ Y\Bigr)\to0 .
$$

The rates are informative for truths whose compatibility numbers $\phi(S_0)$ and $\psi(S_0)$ are bounded away from zero. The source also gives $\ell_2$ and $\ell_\infty$ rates and model-selection results under additional mutual-coherence, no-superset and beta-min conditions, which are not stated here.

## Expansion

Define the compatibility numbers and the uniform compatibility of sparse vectors. For truths with $\phi(S_0)$ bounded away from zero, prove that the posterior concentrates on models of size $O(s_0)$ by comparing the prior weights of larger models, which decay like $p^{-A_4}$ per added coordinate, with the gain in marginal likelihood from adding columns, controlled through the Laplace slab and $\lambda\le2\bar\lambda$. Prove prediction-loss contraction by lower-bounding the marginal likelihood using prior mass near $\beta^0$ on the true model and by bounding the posterior of each small model with a likelihood-ratio argument. Deduce the $\ell_1$ rate from the prediction rate through compatibility numbers of models of size $O(s_0)$.

## Depends on

- [Castillo-van der Vaart posterior contraction for sparse sequences](sparse-prior-posterior-contraction.md)

## Proof depends on

- [Castillo-van der Vaart posterior contraction for sparse sequences](sparse-prior-posterior-contraction.md)

## Sources

- I. Castillo, J. Schmidt-Hieber and A. W. van der Vaart, *Bayesian linear regression with sparse priors*, Annals of Statistics 43(5) (2015), 1986–2018, Sections 2–3, <https://doi.org/10.1214/15-AOS1334>.
