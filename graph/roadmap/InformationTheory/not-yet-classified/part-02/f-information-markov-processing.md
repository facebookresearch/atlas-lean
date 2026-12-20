# Processing f-information along a Markov chain

On finite alphabets, draw $U$ from $p$,
then $X$ from the row $V(\cdot\mid U)$ and $Y$ from $W(\cdot\mid X)$. For a convex function
$f$ on the nonnegative reals with $f(1)=0$, define the information between $U$ and an observation
as the $f$-divergence of their joint law from the product of their marginals. Equivalently,
weight $f$ of each conditional-to-marginal likelihood ratio by the product law. Terms with
zero product mass are zero. The information from $Y$ is at most that from $X$; no positivity
of the channel rows or marginals is required.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §7.8, (7.46) and Theorem 7.16, p. 134, for data processing of f-information. Definition 7.1, p. 115, takes f(0) to be its right limit. The finite-sum inequality here is proved for any real endpoint value consistent with convexity on the closed half-line. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
