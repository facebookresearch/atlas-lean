# A Frobenius norm bound when one summand has few positive eigenvalues

Let $P$ be a positive semidefinite Hermitian $n\times n$ matrix with the eigenvalues $p_1,\dots,p_n$, and let $Q$ be a Hermitian $n\times n$ matrix with at most $b$ strictly positive eigenvalues, both counted with multiplicity. For $c>0$ and real $x$ put $h_c(x)=x^2-(\max\{x-c,0\})^2$, which is $x^2$ for $x\le c$ and $2cx-c^2$ for $x\ge c$. Then

$$
\sum_{i=1}^nh_c(p_i)+2c\operatorname{tr}Q-c^2b\le\|P+Q\|_F^2,
$$

where $\|A\|_F^2=\sum_{i,k}|A_{ik}|^2$ is the squared Frobenius norm.

## Depends on

- [Spectral theorem for Hermitian matrices](../../eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-hermitian-matrices.md), for the eigenvalues listed with multiplicity

## Proof depends on

- [Hoffman–Wielandt inequality for Hermitian matrices](hoffman-wielandt-inequality/hoffman-wielandt-hermitian.md)
- [Spectral theorem for Hermitian matrices](../../eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-hermitian-matrices.md), for $\operatorname{tr}P=\sum_ip_i$

## Expansion

A good expansion compares $Q$ with $cI-P$ by the Hoffman–Wielandt inequality and uses only the positive eigenvalues of $cI-P$ after the $b$ largest ones.

## Sources

- A. J. Hoffman and H. W. Wielandt, "The variation of the spectrum of a normal matrix", *Duke Mathematical Journal* 20 (1953), 37–39, doi:[10.1215/S0012-7094-53-02004-3](https://doi.org/10.1215/S0012-7094-53-02004-3), for the eigenvalue inequality only.

The statement and its proof are derived here.
