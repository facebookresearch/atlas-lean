# Likelihood-ratio statistic for a composite negative binomial null

For a design $X$, offset
$o$, counts $y$, a joint estimate $\hat p$, a null coefficient $\beta_0$ and a restricted shape
estimate $\tilde\theta$, the composite likelihood-ratio statistic is
$2(\ell(\hat p) - \ell(\beta_0, \tilde\theta))$, with $\ell$ the joint negative binomial
log-likelihood. Compare `nbRegCompositeLRStat`.
