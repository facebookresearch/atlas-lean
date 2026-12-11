# Integration of controlled spatial rough paths

On a fixed oriented interval of the spatial circle, write $\delta X(x,y)=X(y)-X(x)$ for a continuous $\mathbb R^n$-valued path $X$. Give it an area $\mathbb X$ whose entries satisfy

$$
\mathbb X^{ij}(x,z)-\mathbb X^{ij}(x,y)-\mathbb X^{ij}(y,z)=\delta X^i(x,y)\,\delta X^j(y,z).
$$

Let $Y$ be a continuous $\mathbb R^n$-valued integrand and $Y'$ its chosen matrix-valued derivative process, with $R(x,y)=\delta Y(x,y)-Y'(x)\delta X(x,y)$. For a two-point increment $F$, write $\|F\|_a=\sup_{x\ne y}|F(x,y)|/|y-x|^a$, and for a one-point function use the same notation for its increment. Assume

$$
\|X\|_\alpha+\|\mathbb X\|_\beta+\|Y'\|_{\bar\alpha}+\|R\|_{\bar\beta}<\infty,
\qquad \alpha+\bar\beta>1,\quad \bar\alpha+\beta>1,
$$

where all four exponents are positive. Use the matrix convention $Y'_{ji}(x)$ for the coefficient of $\delta X^i$ in $\delta Y^j$, so $\operatorname{tr}(Y'\mathbb X)=\sum_{i,j}Y'_{ji}\mathbb X^{ij}$. Then the compensated Riemann sums

$$
\sum_{[u,v]\in\mathcal P}\left(\langle Y(u),\delta X(u,v)\rangle+\operatorname{tr}(Y'(u)\mathbb X(u,v))\right)
$$

converge as the mesh of the partition $\mathcal P$ tends to zero. With $\eta=\min(\alpha+\bar\beta,\bar\alpha+\beta)$ and the integral defined by this limit, one has

$$
\left|\int_x^y\langle Y(z)-Y(x),dX(z)\rangle-\operatorname{tr}(Y'(x)\mathbb X(x,y))\right|
\le C|y-x|^\eta\left(\|X\|_\alpha\|R\|_{\bar\beta}+\|\mathbb X\|_\beta\|Y'\|_{\bar\alpha}\right),
$$

for a constant depending only on the exponents and dimensions. The derivative and the area are part of the data; no geometric symmetry condition is required in this theorem.

## Depends on

None.

## Proof depends on

None.

## Expansion

State the sewing estimate for three-point defects with exponent greater than one and apply it to the compensated sums. Keep the bilinear contraction and the two exponent sums; the continuity statement on geometric rough paths in Proposition 3.2 is separate.

## Sources

- M. Hairer, *Solving the KPZ equation*, Ann. of Math. (2) 178 (2013), 559–664, [journal version](https://doi.org/10.4007/annals.2013.178.2.4), §3, (45)–(50), Theorem 3.1, pp. 586–588, citing Gubinelli, Proposition 1.
