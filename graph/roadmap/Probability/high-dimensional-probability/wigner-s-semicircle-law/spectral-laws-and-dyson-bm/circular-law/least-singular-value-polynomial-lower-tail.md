# Polynomial lower-tail bound for the least singular value

For a centered unit-variance i.i.d. matrix, any prescribed inverse-polynomial bound on the chance of a very small least singular value can be reached by taking the threshold to be a sufficiently small inverse power of the dimension. The bound permits deterministic shifts of polynomial operator norm.

Let $X_n=(X_{ij})_{1\le i,j\le n}$ be the unnormalized upper-left block of an infinite array of independent, identically distributed complex random variables with $\mathbb E[X_{11}]=0$ and $\mathbb E[|X_{11}|^2]=1$. For every $a,d>0$ there is $b>0$ such that for all sufficiently large $n$ and every deterministic complex $n\times n$ matrix $M_n$ with $\|M_n\|_{\mathrm{op}}\le n^d$,

$$
\Pr\bigl(s_n(X_n+M_n)\le n^{-b}\bigr)\le n^{-a},
$$

where $s_n$ is the least singular value.

## Depends on

- [Smallest singular value of a matrix](../../../singularity-of-random-bernoulli-matrices/min.md)

## Sources

- C. Bordenave and D. Chafaï, *Around the circular law*, Probab. Surv. 9 (2012), 1–89, [DOI](https://doi.org/10.1214/11-PS183), Lemma 4.12 and the discussion in §4.4.
