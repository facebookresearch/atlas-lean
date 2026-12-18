# Measuring truncated spectral degree at a single noise level

For a sign oracle on $n$ uniform bits and an integer $k>0$, set $r=1-1/k$. Let $D$ be
the mean of $\min(|S|,k)/k$ under the squared Fourier coefficients. Then the noise
deficit $1-\operatorname{Stab}_r(f)$ lies between $(1-r^k)D$ and $D$. The deficit equals
twice the probability that two oracle answers differ when the second input flips each
bit independently with probability $1/(2k)$. The lower multiplier is attained on parities
of size $k$ when those exist; singletons attain the upper multiplier.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Theorem 2.49, p. 56, gives the spectral noise formula. Exercise 2.43(b), p. 64, asks for bounds on average tail weight using flip rate $1/k$ for $k\ge2$; Proposition 3.3, p. 70, gives a concentration estimate. The comparison at $1/(2k)$ with the stated sharp multipliers is proved here.
