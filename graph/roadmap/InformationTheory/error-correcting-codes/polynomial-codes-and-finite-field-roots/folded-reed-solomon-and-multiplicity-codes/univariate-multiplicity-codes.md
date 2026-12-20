# Univariate multiplicity codes

Let $p$ be a prime, $\alpha_1, \dots, \alpha_n \in \mathbb{F}_p$ and $k, s \in \mathbb{N}$. The *univariate multiplicity code* encoder of order $s$ is the $\mathbb{F}_p$-linear map sending each $f \in \mathbb{F}_p[x]$ with $\deg f < k$ to

$$
\Big( \big(f(\alpha_i), f'(\alpha_i), \dots, f^{(s-1)}(\alpha_i)\big) \Big)_{i=1}^{n} \in (\mathbb{F}_p^{s})^{n},
$$

where $f^{(j)}$ is the $j$-fold ordinary derivative and $f^{(0)} = f$; the code is its range. A zero length or order gives empty words or blocks.

## Remarks

Kopparty, Saraf and Yekhanin, and Kopparty (Definition 2.4), define the order-$s$ multiplicity code over any finite field $\mathbb F_q$ with Hasse derivatives: a polynomial of degree at most $d$ is sent to its Hasse derivatives of order less than $s$ at every point of $\mathbb F_q^m$, and the univariate code is the case $m = 1$. Over $\mathbb F_p$ the $j$-fold ordinary derivative is $j!$ times the $j$-th Hasse derivative, so for $s \le p$ the code above with the $n = p$ points of $\mathbb F_p$ and $k = d + 1$ is theirs up to scaling the $j$-th entry of each block by $j!$; no distinctness or size condition is needed to define the encoder. For distinct points with $k \le p$, $k \le sn$ and $n, s > 0$, the code has [rate](rate-encode.md) $R = k/(sn)$, and its [relative distance](le-relative-hamming-dist-encode.md) is at least $1 - R$, since a nonzero polynomial of degree $< k$ has at most $(k-1)/s$ [roots of multiplicity](../../list-decoding-bounds/list-decoding/has-root-mult.md) at least $s$. For $s = 1$ it is the [Reed–Solomon code](../reed-solomon-codes/code.md).

## Sources

- Swastik Kopparty, Shubhangi Saraf, Sergey Yekhanin, "High-rate codes with sublinear-time decoding", Electronic Colloquium on Computational Complexity, Report TR10-148 (2010), Definition 8, https://eccc.weizmann.ac.il/report/2010/148/.
- Swastik Kopparty, Shubhangi Saraf, Sergey Yekhanin, "High-rate codes with sublinear-time decoding", Journal of the ACM 61(5) (2014), the journal version of the report above.
- Swastik Kopparty, "List-decoding multiplicity codes", Theory of Computing 11 (2015), Definition 2.4, p. 157.
