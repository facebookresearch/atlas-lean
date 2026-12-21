# Integrating Pearson contraction along mixtures gives KL contraction

Consider strictly positive laws $P,Q$ on one finite alphabet and $P',Q'$ on another. Write
$R_t=(1-t)P+tQ$ and $R'_t=(1-t)P'+tQ'$. Relative entropy $D(P\Vert Q)$ in nats is the
integral over $0\le t\le1$ of $t\sum_i(P_i-Q_i)^2/R_t(i)$. Equivalently the integrand for
$t>0$ is $\chi^2(P\Vert R_t)/t$, where Pearson divergence is $\sum_i(P_i-R_i)^2/R_i$.
If every mixture on the second path has Pearson divergence at most $c$ times the corresponding
first-path divergence from its starting law, then $D(P'\Vert Q')\le cD(P\Vert Q)$. The same
formulas hold for positive weights of equal total within each pair, and for real $c$.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §33.2, proof of Theorem 33.6(b), p. 632, uses integration along mixtures to transfer Pearson contraction to KL contraction. This formalization derives the weighted unit-interval identity by differentiation and proves the comparison for two paths of positive weights, with equal totals within each pair. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
