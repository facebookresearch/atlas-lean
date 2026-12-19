# Denominator matrices follow a recurrence independent of coefficients

**Lemma (Cao–Li, Proposition 2.9).** Fix a reference seed at a vertex $t_0$ of the labeled mutation tree of a rank-$n$ skew-symmetrizable cluster algebra. For each vertex $t$, let $B_t=(b^t_{ij})$ be its exchange matrix and let $D_t$ have columns $D_{t,1},\ldots,D_{t,n}$, where $D_{t,j}$ is the denominator vector of the variable in position $j$ at $t$, computed in the reference cluster at $t_0$. Each denominator coordinate is the negative of the least exponent of the corresponding reference variable. Initially $D_{t_0}=-I_n$, where $I_n$ is the identity matrix. Under mutation from $t$ to $t'$ in direction $k$, all columns other than $k$ are unchanged, and

$$
D_{t',k}=-D_{t,k}+\max\left\{\sum_{\ell:b^t_{\ell k}>0} b^t_{\ell k}D_{t,\ell},\;\sum_{\ell:b^t_{\ell k}<0}(-b^t_{\ell k})D_{t,\ell}\right\},
$$

where the maximum is coordinatewise. Thus two patterns with the same exchange matrix at $t_0$ have the same denominator matrices at corresponding labeled vertices, even if their coefficient systems differ.

## Depends on

- [Iterated seed mutation](../mutate-seq.md), for the labeled mutation steps and their exchange matrices.
- [Laurent polynomials in the initial cluster](../laurent-subalgebra.md), for the reference Laurent expansions.

## Sources

- P. Cao and F. Li, [*The enough $g$-pairs property and denominator vectors of cluster algebras*](https://doi.org/10.1007/s00208-020-02033-1), *Mathematische Annalen* **377** (2020), nos. 3–4, 1547–1572. [arXiv:1803.05281v2](https://arxiv.org/pdf/1803.05281v2), §2.2, pp. 5–6, especially Proposition 2.9 and the observation immediately following it, p. 6.
