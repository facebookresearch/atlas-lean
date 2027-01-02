# Heilmann-Lieb theorem: real roots of the matching polynomial

For every finite simple graph $G$ and every integer $\Delta\ge 2$ bounding the degree of each vertex, the matching polynomial $\mu_G$ is real-rooted and all of its roots lie in $[-2\sqrt{\Delta - 1},\ 2\sqrt{\Delta - 1}]$.

## Proof sketch

The polynomial $\mu_G$ is the product of the matching polynomials $\mu_C$ of the connected components $C$ of $G$. By Godsil's path-tree construction, each $\mu_C$ divides the characteristic polynomial of the path tree $T(C, v)$ for $v \in C$, a tree of maximum degree at most $\Delta$, and for trees the matching polynomial equals the characteristic polynomial, hence is real-rooted. The spectral radius of a tree of maximum degree at most $\Delta$ is at most $2\sqrt{\Delta - 1}$, as it is a finite subtree of the infinite $(\Delta)$-regular tree whose spectral radius is $2\sqrt{\Delta-1}$.

## Sources

- Ole J. Heilmann, Elliott H. Lieb, "Theory of monomer-dimer systems", Communications in Mathematical Physics 25 (1972).
- Chris D. Godsil, Ivan Gutman, "On the matching polynomial of a graph", Algebraic Methods in Graph Theory, Colloquia Mathematica Societatis Janos Bolyai 25 (1981).
