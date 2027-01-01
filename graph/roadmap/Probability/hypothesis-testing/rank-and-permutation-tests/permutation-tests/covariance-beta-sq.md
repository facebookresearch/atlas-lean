# Covariance of squared statistics under a common permutation

Let $x,z,y$ be fixed real rows of length $n\ge 4$, each with sum zero. For one uniform permutation $\pi$ of the $n$ positions, set $b_u=\frac1n\sum_i u_i y_{\pi(i)}$ for $u=x,z$. Write $m_{uv}=\frac1n\sum_i u_i v_i$, $\mu_2=m_{yy}$ and $\mu_4=\frac1n\sum_i y_i^4$. Put

$$p=\frac{m_{xx}m_{zz}+2m_{xz}^2}{n^2},\qquad d=\frac{1}{n^3}\left(\frac1n\sum_i x_i^2z_i^2\right).$$

With $A$ and $B$ as in the [mixed fourth moment](../../../../Biology/bioinformatics/networks-gene-sets-and-microbial-communities/moment-approximations-of-permutation-gene-set-tests/permutation-moments-of-gene-level-covariance-statistics.md),

$$\operatorname{cov}_\pi(b_x^2,b_z^2)=\begin{pmatrix}\mu_2^2 & \mu_4\end{pmatrix} A^\top B\begin{pmatrix}p\\d\end{pmatrix}-\frac{\mu_2^2 m_{xx}m_{zz}}{(n-1)^2}.$$

Neither distinct rows nor positive variances are required.

## Sources

- J. L. Larson and A. B. Owen, *Moment based gene set tests*, BMC Bioinformatics 16:132 (2015), Corollary 2 (not read; unverified).
