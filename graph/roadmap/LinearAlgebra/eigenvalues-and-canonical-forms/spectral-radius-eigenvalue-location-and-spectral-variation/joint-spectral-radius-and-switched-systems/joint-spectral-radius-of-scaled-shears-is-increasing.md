# The joint spectral radius of a scaled pair of shears is strictly increasing

Let

$$
U=\begin{pmatrix}1&1\\0&1\end{pmatrix},\qquad L=\begin{pmatrix}1&0\\1&1\end{pmatrix}.
$$

Write $\rho(U,\beta L)$ for the [joint spectral radius](joint-spectral-radius-of-a-finite-matrix-family.md) of the pair $\{U,\beta L\}$.

1. For all real numbers $0 < \alpha < \beta$, $\rho(U, \alpha L) < \rho(U, \beta L)$.
2. For every real $\beta > 0$, $\rho(U, \beta L) > 1$ and $\rho(U, \beta L)^2 \ge \beta (3 + \sqrt 5)/2$.

## Expansion

A good expansion states:

- the bound of a product of $k$ factors from $\{U, \alpha L\}$, $j$ of them equal to $\alpha L$, by $(2\alpha)^j \bigl((k+1)/(j+1)\bigr)^{j+1}$ in the
  norm $\|\cdot\|_\infty$;
- the comparison of the products with many factors $\alpha L$ with the corresponding products from $\{U, \beta L\}$;
- the spectral radii of the products $U^m \cdot \beta L$ for $m \ge 1$, which give part 2.

## Depends on

- [Joint spectral radius of a finite matrix family](joint-spectral-radius-of-a-finite-matrix-family.md)

## Proof depends on

- [Finiteness property of a matrix family](finiteness-property-of-a-matrix-family.md), for the inequality $\rho(P)^{1/k} \le \rho(\Sigma)$ for a product $P$ of $k$ matrices of $\Sigma$

## Sources

- The definition of the joint spectral radius is that of the linked page; the result is derived here.
