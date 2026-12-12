# Centered Neumann difference operator on an interval

Let $N\ge 2$ be an integer, let $h=1/N$, and write $v_i$ for a grid function's value at $ih$ for $0\le i\le N$. The centered second-difference operator with homogeneous Neumann conditions uses the reflected exterior values $v_{-1}=v_1$ and $v_{N+1}=v_{N-1}$. Its rows are

$$
(D_h v)_i=\begin{cases}
2(v_1-v_0)/h^2, & i=0,\\
(v_{i+1}-2v_i+v_{i-1})/h^2, & 1\le i<N,\\
2(v_{N-1}-v_N)/h^2, & i=N.
\end{cases}
$$

Thus the homogeneous Neumann condition at each end is imposed by reflecting the exterior grid value across that endpoint before taking the centered second difference.

## Sources

- R. J. LeVeque, [*Finite Difference Methods for Ordinary and Partial Differential Equations*](https://doi.org/10.1137/1.9780898717839), SIAM (2007), §2.12, equations (2.55)–(2.56), and §2.13, equation (2.58): the two-endpoint stencil with both specified slopes set to zero and the endpoint equations normalized as second differences.
- H. P. Langtangen and S. Linge, [*Finite Difference Computing with PDEs*](https://doi.org/10.1007/978-3-319-55456-3), Springer (2017), §2.6, [equations (2.35)–(2.40)](https://hplgit.github.io/fdm-book/doc/pub/book/html/._fdm-book007.html): the same interior second difference and mirrored exterior values in the spatial discretization of the wave equation on $[0,L]$.
