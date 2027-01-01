# Murphy–van der Vaart profile likelihood theorem

In semiparametric models, if the profile log-likelihood has a quadratic expansion around an interior true parameter, any consistent maximizer is asymptotically efficient and the profile likelihood ratio statistic is asymptotically chi-square.

**Theorem (Murphy–van der Vaart).** Let $X_1, \dots, X_n$ be i.i.d. from $P_{\theta, \eta}$ with Euclidean parameter $\theta \in \Theta \subseteq \mathbb{R}^k$ and nuisance parameter $\eta$ in an arbitrary set, and let $\mathrm{pl}_n(\theta) = \sup_\eta \sum_{i=1}^n \log p_{\theta,\eta}(X_i)$. Let $(\theta_0, \eta_0)$ be the true value with $\theta_0$ an interior point of $\Theta$, and let $\tilde\ell_0$ be the efficient score and $\tilde I_0 = P_0 \tilde\ell_0 \tilde\ell_0^\top$ the efficient information, assumed nonsingular. Suppose that for every random sequence $\tilde\theta_n \to \theta_0$ in probability,

$$
\mathrm{pl}_n(\tilde\theta_n) = \mathrm{pl}_n(\theta_0) + (\tilde\theta_n - \theta_0)^\top \sum_{i=1}^n \tilde\ell_0(X_i) - \tfrac{n}{2} (\tilde\theta_n - \theta_0)^\top \tilde I_0 (\tilde\theta_n - \theta_0) + o_P\bigl(\sqrt{n}\|\tilde\theta_n - \theta_0\| + 1\bigr)^2 .
$$

Then any consistent maximizer $\hat\theta_n$ of $\mathrm{pl}_n$ satisfies $\sqrt{n}(\hat\theta_n - \theta_0) = \tilde I_0^{-1} n^{-1/2} \sum_{i} \tilde\ell_0(X_i) + o_P(1)$, hence is asymptotically efficient with limit $N_k(0, \tilde I_0^{-1})$, and

$$
2\bigl(\mathrm{pl}_n(\hat\theta_n) - \mathrm{pl}_n(\theta_0)\bigr) \rightsquigarrow \chi^2_k .
$$

## Expansion

The theorem above is the deterministic consequence of the quadratic expansion: since $\theta_0$ is interior, maximizing the right-hand side over $\tilde\theta_n$ in a neighbourhood of $\theta_0$ gives the linear representation, and plugging it back in gives the chi-square limit. (For a boundary point such as $\theta_0 = 0$ in $\Theta = [0, \infty)$ the maximizer is $\max(0, \cdot)$ and the limit is a chi-bar-square mixture, so interiority is essential.) The substantive part of Murphy and van der Vaart's work, to be stated as a separate node, gives sufficient conditions for the expansion: approximately least favourable submodels $t \mapsto \eta_t(\theta, \eta)$, a no-bias condition on the profile maximizer of the nuisance, and Donsker conditions on the scores along these submodels.

## Depends on

- [Semiparametric convolution and efficiency bound theorem](../../../Economics/econometric-theory/semiparametric-efficiency-bounds/semiparametric-efficiency-bound-theorem.md)

## Proof depends on

- [Semiparametric convolution and efficiency bound theorem](../../../Economics/econometric-theory/semiparametric-efficiency-bounds/semiparametric-efficiency-bound-theorem.md)

## Sources

- S. A. Murphy and A. W. van der Vaart, "On profile likelihood", *Journal of the American Statistical Association*, 2000, Theorems 1 and 2, <https://doi.org/10.1080/01621459.2000.10474219>.
