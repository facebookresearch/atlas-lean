# Algebraic representations of the general linear group

Let $k$ be an algebraically closed field of characteristic zero, let $V$ and $W$ be finite-dimensional $k$-vector spaces with chosen bases $b_V$ of $V$ (of size $n$) and $b_W$ of $W$ (of size $m$), and let $k[g_{ij},\det(g)^{-1}]$ be the localization of the polynomial ring in the $n^2$ variables $g_{ij}$ at the determinant of the matrix $(g_{ij})$. A representation $\rho$ of $\mathrm{GL}(V)$ on $W$ is **algebraic** if there are elements $c_{ij}$ ($1 \le i,j \le m$) of $k[g_{ij},\det(g)^{-1}]$ such that for every $g \in \mathrm{GL}(V)$ and all $i, j$, evaluating $c_{ij}$ at the entries of the matrix of $g$ in $b_V$ gives the $(i,j)$ entry of the matrix of $\rho(g)$ in $b_W$.

## Sources

- P. Etingof et al., [*Introduction to Representation Theory*](https://math.mit.edu/~etingof/reprbook.pdf), authors’ book copy, §5.23, Definition 5.23.1, p. 133 (the terms rational and polynomial there refer to this same localized coordinate ring).
