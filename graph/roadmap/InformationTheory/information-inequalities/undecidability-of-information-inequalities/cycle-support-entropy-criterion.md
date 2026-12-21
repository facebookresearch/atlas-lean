# An entropy criterion for bipartite supports that are unions of cycles

Let $X_1,X_2$ have a joint law, with each variable uniform on its own nonempty finite support. The support of a variable or tuple consists of its values of positive probability. Form a simple undirected bipartite graph whose parts are disjoint copies of the supports of $X_1$ and $X_2$, with an edge between $x_1$ and $x_2$ exactly when $\mathbb P(X_1=x_1,X_2=x_2)>0$. Write $H$ for Shannon entropy in bits. The joint law extends to a variable $U$ with two values of probability $1/2$ each and

$$
\begin{gathered}
H(X_i,U)=H(X_i)+H(U)\qquad (i\in\{1,2\}),\\
H(X_1,X_2,U)=H(X_1,U)=H(X_2,U)=H(X_1,X_2)
\end{gathered}
$$

if and only if the supports of $X_1$ and $X_2$ have the same size, $(X_1,X_2)$ is uniform on its joint support, and every vertex of the bipartite graph has degree two. An extension leaves the given law of $(X_1,X_2)$ unchanged.

## Depends on

- [Shannon entropy](../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md)

## Proof depends on

None.

## Sources

- C. T. Li, "The undecidability of conditional affine information inequalities and conditional independence implication with a binary constraint", IEEE Transactions on Information Theory 68 (2022), 7685–7701, doi:10.1109/TIT.2022.3190800; arXiv:2104.05634v4, Section IV-A, the cycle predicate and its edge-coloring proof, p. 5.
