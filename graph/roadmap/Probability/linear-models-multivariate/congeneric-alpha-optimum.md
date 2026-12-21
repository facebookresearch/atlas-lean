# Alpha-optimal and reliability-optimal scalings differ for heterogeneous loadings

At least three standardized measurements share a unit-variance factor with loadings
$0\lt u_i<1$, not all equal, and uncorrelated private errors of variance $1-u_i^2$. Alpha divides the
summed item variance by the composite variance, subtracts from one and multiplies
by $N/(N-1)$. There is a unique $k>0$ with $\sum_i u_i^2/(k+u_i^2)=1$. The optimal
alpha among all nonzero signed scalings is $Nk/((N-1)(1+k))$. Its directions are
proportional to $u_i/(k+u_i^2)$, whereas true-score reliability is maximized by
$u_i/(1-u_i^2)$. No nonzero weight vector can maximize both criteria.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 arXiv edition, Exercise 1.17, p. 37, asks about centered moments and squared differences of independent copies. The optimal rescaling for coefficient alpha in a one-factor measurement model with unequal loadings and its comparison with optimal true-score reliability is proved here.
