# Attainment by truncating a singular value decomposition

Let $T:E\to F$ be a linear map
between finite-dimensional real or complex inner product spaces. Suppose its positive singular
values in nonincreasing order are $s_0,\ldots,s_{m-1}$, and orthonormal families
$(e_i)$ and $(f_i)$ give the expansion $Tx=\sum_i s_i\langle e_i,x\rangle f_i$, with the inner
product linear in its second argument. For $0\leq k\lt m$, retain just the terms with $i\lt k$ to
obtain $S$. Then $S$ has rank $k$ and $\|T-S\|=s_k$ in operator norm.

## Sources

- S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024, §7F, 7.92, p. 284 (https://linear.axler.net/LADR4e.pdf), for the truncation with $1\leq k<m$ on nonzero finite-dimensional spaces. The case $k=0$ is derived here.
