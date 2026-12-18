# Exact risk and equality cases for shrinkage of a bounded sample mean

Take $n>0$ independent observations from the same law on $[0,1]$. Write $m$
for the population mean and $r=\sqrt n$. The estimator $(r\bar X+1/2)/(1+r)$
has squared risk $(1/4-\mathbb E[X(1-X)])/(1+r)^2$. Its risk is at most
$1/(4(1+r)^2)$, with equality exactly when $X$ belongs to $\{0,1\}$ almost surely.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Exercise VI.11(b), p. 666, asks for the minimax mean-estimation risk and points to VI.7(e), (VI.13), p. 663, for the shrinkage upper bound. The exact law-dependent risk and its equality case are proved here, not a lower bound over all estimators. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
