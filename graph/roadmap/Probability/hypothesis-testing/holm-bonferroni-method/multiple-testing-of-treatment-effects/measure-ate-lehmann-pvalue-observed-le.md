# Power of an average-treatment-effect Lehmann test in terms of the effect

For endpoints with
potential outcomes $Y_{0j}, Y_{1j}$, observed outcomes $Y_j$ equal to $Y_{1j}$ on $T$ and to
$Y_{0j}$ off $T$, and scales $\kappa_j$, let $\theta_j = \exp(\kappa_j\Delta_j)$, where $\Delta_j$
is the inverse-probability-weighted contrast of this $Y_j$, and $p_j = \max(U_{c(j)}, 0)^{\theta_j}$
the ATE Lehmann p-values. If $T$ is a measurable event, $X$ is a measurable covariate with finitely
many values (singletons measurable), endpoint $j$ is strongly ignorable given $X$ with measurable
integrable potential outcomes, and $U_{c(j)}$ is uniform on $[0, 1]$, then
$P(p_j \le t) = t^{\exp(-\kappa_j\mathbb{E}[Y_{1j} - Y_{0j}])}$ for $t \in [0, 1]$.
