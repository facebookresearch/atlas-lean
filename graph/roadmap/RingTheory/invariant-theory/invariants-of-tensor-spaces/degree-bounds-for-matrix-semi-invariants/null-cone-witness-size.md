# Block size needed to detect the matrix null cone

Let $K$ be an infinite field and let $n\ge 2$ and $m\ge 1$ be integers. Write $V=\operatorname{Mat}_n(K)^m$ and let $\mathcal N(n,m)$ be the null cone of the left–right action. For a positive integer $d$, a tuple $X=(X_1,\ldots,X_m)\in V$, and $T=(T_1,\ldots,T_m)\in\operatorname{Mat}_d(K)^m$, form the $nd\times nd$ block matrix whose $(j,k)$ block is $\sum_{i=1}^m (X_i)_{jk}T_i$ for $1\le j,k\le n$. Define $\delta(n,m)$ as the infimum of all positive integers $s$ such that for every $X\in V\setminus\mathcal N(n,m)$ there are an integer $1\le d\le s$ and a tuple $T$ for which this block matrix has nonzero determinant. Take the infimum in the ordered set of positive integers with $\infty$ adjoined above them, so that $\delta(n,m)=\infty$ if there is no such $s$.

## Depends on

- [Null cone of the matrix left–right action](matrix-semi-invariant-null-cone.md)

## Proof depends on

None.

## Sources

- Harm Derksen and Visu Makam, "Polynomial degree bounds for matrix semi-invariants", Advances in Mathematics 310 (2017), 44–63, doi:10.1016/j.aim.2017.01.018; arXiv:1512.03393v1, §1.1, p. 2, and Definition 1.7, p. 3.
