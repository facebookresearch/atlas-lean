# Lower bound for intermediate shifted singular values

Above the very bottom of the shifted singular-value list, singular values have a lower bound proportional to their rank measured from the bottom, divided by the matrix size.

Let $(X_{ij})_{i,j\ge 1}$ be an infinite array of independent, identically distributed complex random variables with $\mathbb E[X_{11}]=0$ and $\mathbb E[|X_{11}|^2]=1$. Put $A_n=n^{-1/2}(X_{ij})_{1\le i,j\le n}$, fix $z\in\mathbb C$, and order the singular values of $A_n-zI_n$ as $s_1\ge\cdots\ge s_n$. There are constants $c>0$ and $\gamma\in(0,1)$ such that almost surely, for all sufficiently large $n$ and all integers $i$ with $n^{1-\gamma}\le i\le n-1$,

$$
s_{n-i}(A_n-zI_n)\ge c\frac{i}{n}.
$$

## Depends on

- [Singular values of a linear map](../../../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-values/singular-values.md)

## Proof depends on

- [Cauchy interlacing](../../../../../../Analysis/operator-theory/eigenvalue-inequalities/cauchy-interlacing-theorem/cauchy-interlacing.md)

## Sources

- C. Bordenave and D. Chafaï, *Around the circular law*, Probab. Surv. 9 (2012), 1–89, [DOI](https://doi.org/10.1214/11-PS183), Lemma 4.11 specialized to the shift $-zI_n$, its use in §4.2, and its proof in §4.3.
