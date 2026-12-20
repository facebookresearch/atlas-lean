# One transmitted bit for estimating coordinate correlations

Alice sees a uniform word of $n>0$ signs. Bob's word is its coordinatewise product with an
independent noise mask drawn from a finite uniform seed. If Alice sends the sign $f(x)$,
the mean of her message times Bob's $i$th sign equals the mean noise sign at $i$ times
$\hat f(\{i\})$. Noise coordinates need not be independent of one another. The coefficients
are the response slopes: for every sign encoder at least one slope is no larger than
$M=\mathbb E|\sum_i x_i|/n$, and majority, breaking ties positively, gives slope $M$ at
every coordinate. An average over an empty noise seed type means zero.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Exercise 5.7, pp. 134–135, asks for the transmitted-sign correlation and a majority comparison with independent coordinate pairs. Theorem 2.33, p. 51, concerns the sum of singleton coefficients. The formulation for arbitrary finite mask laws and the stated one-bit guarantee are proved here.
