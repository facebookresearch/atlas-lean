# Second moments of the Dirichlet distribution

Let
$\alpha = (\alpha_0, \dots, \alpha_n) \in \mathbb R^{n+1}$ have positive entries, with sum
$\alpha_\Sigma = \sum_{l=0}^{n} \alpha_l$. For all $i$ and $j$, a random vector $\theta$ with the
Dirichlet distribution $\mathrm{Dir}(\alpha)$ has

$$\mathbb E[\theta_i\theta_j]
  = \frac{\alpha_i(\alpha_j + [j = i])}{\alpha_\Sigma(\alpha_\Sigma + 1)},$$

where $[j = i]$ is $1$ if $j = i$ and $0$ otherwise.

Formally the left side is the integral of $\max(\theta_i, 0)\max(\theta_j, 0)$ with respect to
$\mathrm{Dir}(\alpha)$, which is the mean of $\theta_i\theta_j$ as $\theta_i > 0$ and $\theta_j > 0$
almost surely.

## Sources

- derived here from the Dirichlet integral. L. Cecconi, A. Gandolfi and C. C. A. Sastri, "A new estimator for the number of species in a population", arXiv:0804.1030v1 (2008), Appendix 1, Lemmas 7.1–7.2, state the case $\alpha_i = m_i + \lambda$ with natural numbers $m_i$ and $\lambda \ge 1$.
