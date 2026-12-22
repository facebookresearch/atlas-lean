# One independent branch per gap for a staircase of residual lifetime variances

Use $n+1$ equally spaced lifetime sites, with spacing $H>0$ and $H^2>4n$. Starting
at the last site, specify the conditional residual variances to be $0,1,\ldots,n$
as each earlier site is added. There is exactly one continuation vector for each
choice of below-half or above-half continuation in each of the $n$ gaps. These exhaust
all interior fits: a continuation of exactly one half overshoots the required variance.
The vector is padded by zeros after its final gap.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 arXiv edition, Definition 8.1, p. 207, fixes a positive finite reference law. Exponential ambiguity of conditional residual variances on a separated lifetime grid is proved here.
