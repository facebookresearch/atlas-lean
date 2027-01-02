# Covariance under a common permutation

Fix real rows $x,z,y$ of length $n\ge 2$. The rows $z$ and $y$ each sum to zero; $x$ need not. Choose $\pi$ uniformly from all $n!$ permutations of the positions and set $b_u=\frac1n\sum_i u_i y_{\pi(i)}$ for $u=x,z$. With covariance taken over this one random permutation,

$$\operatorname{cov}_\pi(b_x,b_z)=\frac{1}{n-1}\left(\frac1n\sum_i y_i^2\right)\left(\frac1n\sum_i x_i z_i\right).$$

This includes coincident rows and rows of zero variance.

## Sources

- J. L. Larson and A. B. Owen, *Moment based gene set tests*, BMC Bioinformatics 16:132 (2015), Corollary 1 (not read; unverified).
