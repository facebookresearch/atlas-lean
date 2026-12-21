# First repeat and completion

Suppose $k_n/\sqrt n\to x$ and $t_n/n-\log n\to c$.
Then $\mathrm{joint}(n,k_n,t_n,0)\to e^{-x^2/2}\,G(c)$, where $G$ is the standard Gumbel CDF
(`gumbelCDF 0 1`).

## Sources

- derived here as the case $m=0$; the Gumbel CDF is the existing library function.
